import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s40766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248985325) (lf 7969876220142187741192) (lf 57349)) (node (lf 1269787) (lf 783715955963707422) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 8855337958876459368472) (lf 516157) (lf 516157)) (node (lf 12691760790363645214744) (lf 900815588086579246) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 40133852274697) (lf 3473693) (lf 108861718052886) (lf 40133852274697)) (node (lf 127005338443943) (lf 864791188510081078) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115624304824) (lf 7379517370382741323804) (lf 106115624304824) (lf 106115624304824)) (node (lf 12987084341976450695256) (lf 131953610063926) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 17043571204103) (lf 3293511) (lf 134154915053656) (lf 17043571204103)) (node (lf 1433647) (lf 6715317483540607893520) (lf 1433647) (lf 1433647)) (node (lf 5973286921) (lf 100066161770526) (lf 5973286921) (lf 5973286921)) (node (lf 16040927463) (lf 10403020812) (lf 16040927463) (lf 16040927463))) (node (node (lf 1237015) (lf 3277175) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 954842291477512208) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 6715398563727063498796) (lf 14430134419) (lf 14430134419)) (node (lf 16040943791) (lf 972867689868099620) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1597575) (lf 8657838145) (lf 134149814779916) (lf 1597575)) (node (lf 990878240020267148) (lf 95668787241006) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 6346391615862070296604) (lf 1466539) (lf 1466539)) (node (lf 1008925627771322520) (lf 123156980039726) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 92919001325701) (lf 3211559) (lf 107763145932836) (lf 92919001325701)) (node (lf 128105521160359) (lf 1080971125838446656) (lf 128105521160359) (lf 128105521160359)) (node (lf 55531042086981) (lf 963856087936237596) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 131954281152576) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140957193) (lf 3473749) (lf 8560172045895129923620) (lf 1140957193)) (node (lf 1071961176664260774) (lf 783718703803252752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8560262138234951729288) (lf 117658348077086) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621357445551784008) (lf 91269867290638) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 100615582834823) (lf 92369916657680) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508531) (lf 7822122132363240767512) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470319253) (lf 98967589650476) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419363565) (lf 1153012774474874918) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 15972810766) (lf 4630814725)) (node (lf 417827) (lf 864785697394393132) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 864783497901375516) (lf 12685058205) (lf 12685058205)) (node (lf 999920077649821850) (lf 1008905279020564532) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 5033287691) (lf 3277107) (lf 13153894448) (lf 5033287691)) (node (lf 90068884478223274941366282) (lf 1335372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027664485213765386246) (lf 819747501761806366) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 15033172044) (lf 7315726437) (lf 7315726437))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 972885277557686320) (lf 7748434236364146507923)) (node (lf 11216124835161333678096) (lf 8855211853688846254096) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5167947789) (lf 95668786528302) (lf 5167947789) (lf 5167947789)) (node (lf 7449960491) (lf 891797948303196180) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253401) (lf 734172511369134104) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 11275534360) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 8855337969871575646252) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 1062957274601717828) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4764803079) (lf 3326223) (lf 101165002326036) (lf 4764803079)) (node (lf 99517145063557) (lf 1008901984982138926) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 7084333436405832597532) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 105565330604086) (lf 794719) (lf 794719))) (node (node (lf 80999653353768227677749252) (lf 3375425) (lf 108864805060676) (lf 80999653353768227677749252)) (node (lf 90671650296583557193433100) (lf 16107044931) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964805) (lf 783713201681711134) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 738675560167014408) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136283283) (lf 3309933) (lf 8560262128882793775160) (lf 117110136283283)) (node (lf 31339638579237) (lf 7084369458605781860368) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510190609) (lf 12886278208) (lf 6510190609) (lf 6510190609)) (node (lf 132507057823917) (lf 12349300792) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84122774184073) (lf 734173611149213724) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405154423445291032) (lf 810731500911099928) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 8191327264458147414166) (lf 7084360467899201519662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 630578717843881992) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 548871) (lf 140753864851644) (lf 9395355660) (lf 548871)) (node (lf 1302683) (lf 900809546275553310) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 1008889885857775640) (lf 516147) (lf 516147)) (node (lf 119311441764505) (lf 963865983540887598) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9740205143286557491204) (lf 3408159) (lf 130851950936086) (lf 9740205143286557491204)) (node (lf 100617059360903) (lf 1008906378532118582) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922744) (lf 8264961085922410414108) (lf 140750441922744) (lf 140750441922744)) (node (lf 123709958095064) (lf 954868679756578880) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 81604190059559036492267526) (lf 3293515) (lf 130857453863016) (lf 81604190059559036492267526)) (node (lf 61026184060943) (lf 7822122127965194256400) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 105563719991326) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 828747552983023628) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025301) (lf 116557896908816) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369477) (lf 7822203208151649861676) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211053) (lf 1098968479434702884) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 1335443) (lf 17248821441) (lf 9445561705045130936332) (lf 1335443)) (node (lf 1302559) (lf 109962438402120) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 7084261378811794538524) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 8264961099116549947444) (lf 680011) (lf 680011))) (node (node (lf 110511187435657) (lf 3195179) (lf 135250937036836) (lf 110511187435657)) (node (lf 128104447385737) (lf 109964249628744) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681079912863791333380) (lf 7896161312436369653788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 8855392028460266979400) (lf 1876163) (lf 1876163))) (node (node (lf 9731932296) (lf 3424599) (lf 1153012772662280230) (lf 9731932296)) (node (lf 1071961176664260774) (lf 963862688898400272) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7181279307) (lf 783720904437121068) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388489) (lf 108862053597198) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 118208171532435) (lf 864770297789153296) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633258007) (lf 85772107743256) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771093) (lf 7896026213243641315372) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153054011731837160) (lf 127553751547952) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 1153012772662198286) (lf 13221568645)) (node (lf 1466531) (lf 94568939356204) (lf 1466531) (lf 1466531)) (node (lf 1548445) (lf 1080956280015552540) (lf 1548445) (lf 1548445)) (node (lf 6510321693) (lf 116560312827956) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624500363) (lf 3506485) (lf 15838576688) (lf 13624500363)) (node (lf 11745452171) (lf 1008922871206674499) (lf 11745452171) (lf 11745452171)) (node (lf 14430052551) (lf 1008898686111711262) (lf 14430052551) (lf 14430052551)) (node (lf 7852630117) (lf 8855446078252865290324) (lf 7852630117) (lf 7852630117))) (node (node (lf 29139004497941) (lf 3539297) (lf 1108004263508508720) (lf 29139004497941)) (node (lf 3557187603) (lf 7379481334988652527632) (lf 3557187603) (lf 3557187603)) (node (lf 16040681671) (lf 954862088324022324) (lf 16040681671) (lf 16040681671)) (node (lf 1071986469458493610) (lf 10403102742) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 31337759301641) (lf 810737553325326360) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 7084324427007554584600) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 1008900880974053420) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1108019665060905138) (lf 1153029267149291588) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 127553281785876) (lf 2617434119)) (node (lf 6641602578041397330052) (lf 819754099167117364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 8264925057125391384604) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 109963377180726) (lf 778271) (lf 778271))) (node (node (lf 95118293049483) (lf 3506497) (lf 134153572876356) (lf 95118293049483)) (node (lf 90673421238057828838834188) (lf 6346364587667236257808) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028807) (lf 95668115193886) (lf 7047028807) (lf 7047028807)) (node (lf 15369543845) (lf 882790748243132424) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190661) (lf 3260783) (lf 9002902928456405270596) (lf 99516071190661)) (node (lf 31339638464533) (lf 100065222246416) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583899665) (lf 13423149128) (lf 7583899665) (lf 7583899665)) (node (lf 1957999) (lf 14496784472) (lf 1957999) (lf 1957999))) (node (node (lf 119307280507017) (lf 810737553593761820) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 98966247473176) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 7379517380278345973806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 6789077433839769534472) (lf 7986896983) (lf 7986896983))))) (node (node (node (node (lf 1106053) (lf 8658018415) (lf 90169349013516) (lf 1106053)) (node (lf 10478020865789331144716) (lf 1008895937332641822) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11584834534455200006170) (lf 8855392002071987912728) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709622493385) (lf 7896161322331974303790) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 92918464454791) (lf 3522847) (lf 7231952421693516349462) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 900825483422752832) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 7896071240443822080028) (lf 614467) (lf 614467)) (node (lf 140752589652184) (lf 7896161332227578953792) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1187857) (lf 3178833) (lf 135255903092846) (lf 1187857)) (node (lf 34637770711055) (lf 756691608480759824) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 963857187447865374) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 1044920335097200652) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 131951059927056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 95669054717996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8657969263) (lf 882796796832153638) (lf 8657969263) (lf 8657969263)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1107967979624251406) (lf 1409359877)) (node (lf 10551960982613777399822) (lf 131952670957680) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 7895918118056491204636) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 8265006135112823734324) (lf 1810635) (lf 1810635))) (node (node (lf 7379382255801213173892) (lf 3457325) (lf 107763280150566) (lf 7379382255801213173892)) (node (lf 1044928033423917192) (lf 13422362691) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 117111478853765) (lf 8265105201110486532124) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 131954818023496) (lf 1892547) (lf 1892547))) (node (node (lf 1187976) (lf 3277145) (lf 9445561719338782097446) (lf 1187976)) (node (lf 35737416622097) (lf 6420241635954756255760) (lf 35737416622097) (lf 35737416622097)) (node (lf 1663115) (lf 900814494748966956) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461640) (lf 134150821412878) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118209782210711) (lf 954852740864573456) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104703966975552176150) (lf 8264852997332330070040) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8117540287063797563540) (lf 864785691555921964) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753663525096) (lf 135247849455643) (lf 140753663525096) (lf 140753663525096)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 1153022668266995726) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 11543085091) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592287) (lf 6715389547731715719196) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 8855446060660679245876) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740957888523) (lf 3211577) (lf 17180917808) (lf 24740957888523)) (node (lf 1417261) (lf 14362001443) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 7084324430306089467934) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 123159664394326) (lf 7852564517) (lf 7852564517))) (node (node (lf 46731190509573) (lf 3539301) (lf 1153052355081388080) (lf 46731190509573)) (node (lf 12282405043) (lf 8264925050528321617936) (lf 12282405043) (lf 12282405043)) (node (lf 15973564614) (lf 900819992307105846) (lf 15973564614) (lf 15973564614)) (node (lf 59930162339885) (lf 882790749182656534) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 48929945329673) (lf 89620398833688) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 94568200896536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 8855392013067104190508) (lf 122610110881991) (lf 122610110881991)) (node (lf 1675403390463148084) (lf 1098987171132375110) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 10134560903) (lf 3326231) (lf 7305793440084505690132) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 98961147322420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862534705) (lf 7379508363183486566428) (lf 70922862534705) (lf 70922862534705)) (node (lf 1827031) (lf 7896161326730020814902) (lf 1827031) (lf 1827031))) (node (node (lf 95118293049477) (lf 3195205) (lf 127556637229126) (lf 95118293049477)) (node (lf 130304812884133) (lf 7379382255796850196496) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 8264952079822667284510) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1062934733338279944) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136348821) (lf 3482023) (lf 8781623064364780814404) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 8265006115321614434320) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 1376332) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 16509747227) (lf 7449960495) (lf 7449960495))) (node (node (lf 119309428007061) (lf 107212853313564) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703145) (lf 8855256894083166552088) (lf 106115288703145) (lf 106115288703145)) (node (lf 48934106603545) (lf 8264961095818015064110) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798700558169410289718) (lf 108860778528776) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1597573) (lf 1720439936224313406) (lf 107761535320076) (lf 1597573)) (node (lf 85837127663780156267462668) (lf 10940039198) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 117657945423896) (lf 1548443) (lf 1548443)) (node (lf 1008925627905638600) (lf 8265105211006091182126) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 110512261111943) (lf 3260709) (lf 8560181045397803286550) (lf 110512261111943)) (node (lf 101716168335525) (lf 963875879145463872) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663171) (lf 900805692481929244) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 8855401031261475225664) (lf 942183) (lf 942183))) (node (node (lf 26939175854089) (lf 3293523) (lf 140753998184566) (lf 26939175854089)) (node (lf 91277957943850287122169870) (lf 7379409277394614468624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906121) (lf 8265096195010743402526) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621357445551800420) (lf 1107970729880502284) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 118207768879251) (lf 3506559) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 6641530511643681980440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 7822230229749414133804) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722695729) (lf 1062940781927301158) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 13153894414) (lf 2483134469)) (node (lf 122058542669978) (lf 783720904101576748) (lf 122058542669978) (lf 122058542669978)) (node (lf 12953559213) (lf 774711505353801756) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 8855337974269622157364) (lf 1826971) (lf 1826971))) (node (node (lf 7379454317793767399556) (lf 3506479) (lf 130853024677926) (lf 7379454317793767399556)) (node (lf 1400875) (lf 123156241842252) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 123155772080156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 14227767372) (lf 1925283) (lf 1925283))) (node (node (lf 5570224147) (lf 3490139) (lf 8707908129171172032550) (lf 5570224147)) (node (lf 62126769446957) (lf 7379472327789397770256) (lf 62126769446957) (lf 62126769446957)) (node (lf 5167996941) (lf 1080958479844114476) (lf 5167996941) (lf 5167996941)) (node (lf 1080992019110232232) (lf 738675560972320788) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7896026205551489900690) (lf 9663963152) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669491) (lf 92369177903128) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834291348) (lf 8855301941074556616748) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986896979) (lf 972878684984377400) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1105927) (lf 3244301) (lf 1071975465952673806) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 819750800632234030) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516151) (lf 7895981168451274506268) (lf 516151) (lf 516151)) (node (lf 14832803997) (lf 7822284278442500816950) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217707533) (lf 3473723) (lf 127555697705016) (lf 42334217707533)) (node (lf 26941055082509) (lf 15033720928) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503777927) (lf 8855211861385427648542) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 85221278072840) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516071190675) (lf 3309929) (lf 8781532985775163473976) (lf 99516071190675)) (node (lf 16308953267) (lf 810727102864588816) (lf 16308953267) (lf 16308953267)) (node (lf 6510190665) (lf 1008906383364194358) (lf 6510190665) (lf 6510190665)) (node (lf 16175177963) (lf 1098963531296833558) (lf 16175177963) (lf 16175177963))) (node (node (lf 10330573011789929414664) (lf 1080953530968047640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558581) (lf 8855220865286147522584) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 117659287601196) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662549) (lf 1153040262265569368) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13355901063) (lf 3490073) (lf 90170020102166) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 1080962877555081268) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806492703664705601584) (lf 8264952078723155656732) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 8657838175) (lf 8855401025763917086774) (lf 8657838175) (lf 8657838175))) (node (node (lf 774704907479523466) (lf 3342661) (lf 140750776959046) (lf 774704907479523466)) (node (lf 1062944631225090188) (lf 756690508969115664) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333745221) (lf 7822239229252087496734) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 85221546508300) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957885309074) (lf 3162487) (lf 9003056051943247773766) (lf 7822230220957885309074)) (node (lf 101716973740197) (lf 7822320286348798918672) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 14362673238) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 90170355744804) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 972878684850667668) (lf 10940022812) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495992472) (lf 8265006119719660945432) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287332425) (lf 7896071250339426730030) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805928259766) (lf 140746616209416) (lf 135805928259766) (lf 135805928259766)))))) (node (node (node (node (node (lf 90117) (lf 17248985309) (lf 8560172030501967134728) (lf 90117)) (node (lf 237595) (lf 810737553727979550) (lf 237595) (lf 237595)) (node (lf 499763) (lf 109961363914776) (lf 499763) (lf 499763)) (node (lf 12691792317210438467608) (lf 8855337970971087274030) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 9739988966106397196292) (lf 3490077) (lf 118757322850326) (lf 9739988966106397196292)) (node (lf 100616656707719) (lf 900819991971561526) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231151800) (lf 819740899189112860) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490649) (lf 900825483691229248) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 25840603766799) (lf 3342663) (lf 135254426697816) (lf 25840603766799)) (node (lf 61026184060971) (lf 7084252365015470014480) (lf 61026184060971) (lf 61026184060971)) (node (lf 7047028745) (lf 864777994974527518) (lf 7047028745) (lf 7047028745)) (node (lf 16577798375) (lf 738675560435449868) (lf 16577798375) (lf 16577798375))) (node (node (lf 17044108140563) (lf 3309943) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702322573461) (lf 1008885487811264528) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 7084333445201925619756) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 1044925283906158628) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1204363) (lf 70926084087873) (lf 135249326424076) (lf 1204363)) (node (lf 990895282651873428) (lf 98967322124340) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466523) (lf 6420178592157042720796) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 131953073193006) (lf 778333) (lf 778333))) (node (node (lf 110511187370117) (lf 3227943) (lf 118758262374436) (lf 110511187370117)) (node (lf 128104447402121) (lf 12886237248) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412128261) (lf 1008892084881031196) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 954873077803089992) (lf 1892581) (lf 1892581))) (node (node (lf 3288473613) (lf 3539285) (lf 8560181053094384680996) (lf 3288473613)) (node (lf 130853629149350) (lf 864783497096069136) (lf 130853629149350) (lf 130853629149350)) (node (lf 1044953874296258696) (lf 8855446048566051340318) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404873) (lf 10402267150) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118207768879239) (lf 774708755769425936) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 7895909108658213191704) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237781) (lf 7084369473998944649260) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419363561) (lf 107762541953072) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 16509747214) (lf 9463472261)) (node (lf 1351843) (lf 864785690951942188) (lf 1351843) (lf 1351843)) (node (lf 1548469) (lf 954855490448949276) (lf 1548469) (lf 1548469)) (node (lf 1810525) (lf 1080962874132234292) (lf 1810525) (lf 1810525))) (node (node (lf 5033517067) (lf 3375413) (lf 13288128560) (lf 5033517067)) (node (lf 11745468587) (lf 622659) (lf 11745468587) (lf 11745468587)) (node (lf 12027736542807803314182) (lf 864783498035593246) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 16107044940) (lf 7852597349) (lf 7852597349))) (node (node (lf 1220629) (lf 3440993) (lf 1062957271447273520) (lf 1220629)) (node (lf 11216124835161333661712) (lf 94567664025616) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7315496973) (lf 1008901985317683246) (lf 7315496973) (lf 7315496973)) (node (lf 16040960235) (lf 972862741596012564) (lf 16040960235) (lf 16040960235))) (node (node (lf 13745439023113) (lf 711652308504789016) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 6420241640352802766872) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 109962706092076) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 1071964473856475204) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1543626759) (lf 3457297) (lf 107762072190996) (lf 1543626759)) (node (lf 125906229469349) (lf 1080959579020197934) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 783712102170083356) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 900819986133090358) (lf 6510338079) (lf 6510338079))) (node (node (lf 81000834017446539126980612) (lf 3408193) (lf 118760409858116) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 5756068777307456864272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 7822203200455068467230) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 747682759421771784) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321931657349) (lf 3162479) (lf 9076770962947600744504) (lf 86321931657349)) (node (lf 31339638579221) (lf 819734302119346192) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583932433) (lf 109962437689416) (lf 7583932433) (lf 7583932433)) (node (lf 16175177901) (lf 13153894427) (lf 16175177901) (lf 16175177901))) (node (node (lf 101715094462613) (lf 92369916755996) (lf 101715094462613) (lf 101715094462613)) (node (lf 1405158271937314840) (lf 7896017195049270280216) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 9076798002144061571222) (lf 8264952088618760306734) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443416757) (lf 7969624018563054534664) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 155659) (lf 140753864720572) (lf 76969035284492) (lf 155659)) (node (lf 1269907) (lf 900806791725080606) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 1080947480969445400) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 1008901980485681198) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 9740205143287027277830) (lf 3440927) (lf 134150485868566) (lf 9740205143287027277830)) (node (lf 127005875364007) (lf 12215148598) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441906360) (lf 100066027552796) (lf 140750441906360) (lf 140750441906360)) (node (lf 1153045214564942040) (lf 963875879145537600) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9961448974183116652550) (lf 3375437) (lf 135255500439656) (lf 9961448974183116652550)) (node (lf 25841409253391) (lf 8264843985735028801552) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 900806791993557022) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 882790748511567884) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650327059) (lf 3219847) (lf 30238650327059) (lf 30238650327059)) (node (lf 103915996881045) (lf 8855401004873196158992) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 7895990184446622285868) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946225) (lf 1107975678689460260) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 7158066364012550996100) (lf 141303419248833) (lf 7969876222341210996748) (lf 7158066364012550996100)) (node (lf 34636696838159) (lf 11275624524) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575925) (lf 7379409283991684235292) (lf 4362575925) (lf 4362575925)) (node (lf 12765570287955020955674) (lf 100067638165556) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 110512261177481) (lf 3244331) (lf 140748495257636) (lf 110512261177481)) (node (lf 128105521160329) (lf 1080973874818842696) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115941660810297348) (lf 8265096193911231774748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 116561655005256) (lf 1876131) (lf 1876131))) (node (node (lf 9731932296) (lf 3490135) (lf 7231952430489609371686) (lf 9731932296)) (node (lf 35737416622125) (lf 1008898685172187152) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167996939) (lf 810742502201393196) (lf 5167996939) (lf 5167996939)) (node (lf 132506789388457) (lf 118757658394638) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118209782145171) (lf 900809545336029200) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424633159703) (lf 6346391613663047041048) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 8264961094718503436332) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990184) (lf 129752774836272) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 107756703318030) (lf 10000375941)) (node (lf 1351717) (lf 107213927055404) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 11275567132) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 8265105214304626065460) (lf 6241820749) (lf 6241820749))) (node (node (lf 909820593553113227) (lf 3359031) (lf 15972810800) (lf 909820593553113227)) (node (lf 15772016811) (lf 1080980466318344259) (lf 15772016811) (lf 15772016811)) (node (lf 15503794375) (lf 11275583518) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 123159530176596) (lf 7315693637) (lf 7315693637))) (node (node (lf 46731190542357) (lf 3162467) (lf 1153040260453302320) (lf 46731190542357)) (node (lf 7717953587) (lf 783705505100316688) (lf 7717953587) (lf 7717953587)) (node (lf 16040845511) (lf 1008905283852566580) (lf 16040845511) (lf 16040845511)) (node (lf 1941613) (lf 738675561106538518) (lf 1941613) (lf 1941613))) (node (node (lf 48929945346057) (lf 819744752580083736) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 7895981166252251250712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1080958476085723180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 972886381565771846) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764917767) (lf 3293461) (lf 135249863294996) (lf 4764917767)) (node (lf 8412526040113757855906) (lf 864790095440904244) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 8855220867485170778140) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 954863182198439990) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720901) (lf 3522881) (lf 135253084520516) (lf 86321394720901)) (node (lf 90673421238059478307602444) (lf 6420151563962208682000) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4899528713) (lf 6715425577628246376478) (lf 4899528713) (lf 4899528713)) (node (lf 1892455) (lf 891797947497889800) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3285391) (lf 9445624786226239815748) (lf 117110136316053)) (node (lf 64325255864357) (lf 7379562399781945344016) (lf 64325255864357) (lf 64325255864357)) (node (lf 7584096273) (lf 116559507521612) (lf 7584096273) (lf 7584096273)) (node (lf 7584211051) (lf 15570526312) (lf 7584211051) (lf 7584211051))) (node (node (lf 119309428007063) (lf 819744752848519196) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719529) (lf 819738700165857304) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 819750794793762862) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 9127198728) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1138821) (lf 1720445434319454270) (lf 91268860657676) (lf 1138821)) (node (lf 10478164980977407000588) (lf 1008893184392585246) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564861) (lf 116558433779736) (lf 1564861) (lf 1564861)) (node (lf 123709622493337) (lf 8265096203806836424750) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 110510650499207) (lf 3178789) (lf 7969822184643240591382) (lf 110510650499207)) (node (lf 8486285992611741450374) (lf 105564055633984) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 8265006121918684200988) (lf 680003) (lf 680003)) (node (lf 843877) (lf 8265096213702441074752) (lf 843877) (lf 843877))) (node (node (lf 9346855575561) (lf 3211601) (lf 140753461313646) (lf 9346855575561)) (node (lf 61026049777679) (lf 6346391609265000529936) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 1008893184392658974) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 1062934733606715404) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546408279781031942) (lf 3408255) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759972) (lf 5829873772398985314328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 6715425585324827770924) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084202545) (lf 891803996086911014) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 11140382734) (lf 2483101701)) (node (lf 104464276209814) (lf 1376419) (lf 104464276209814) (lf 104464276209814)) (node (lf 4094074909) (lf 8264852999531353325596) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 8855301945472603127860) (lf 1810587) (lf 1810587))) (node (node (lf 7379454313395251101828) (lf 3359023) (lf 108862791794726) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 13423370312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1026937276696404162) (lf 8855401011470265925660) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892515) (lf 963886874261880908) (lf 1892515) (lf 1892515))) (node (node (lf 9731932296) (lf 3359067) (lf 7969876236634862157862) (lf 9731932296)) (node (lf 62126769446959) (lf 6641602564839673528336) (lf 62126769446959) (lf 62126769446959)) (node (lf 15772246155) (lf 94569274900524) (lf 15772246155) (lf 15772246155)) (node (lf 1080992019110461608) (lf 135250333057038) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 118209782145159) (lf 1008895936393117712) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730989123407757334) (lf 86871619387416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 7822284272944942678060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1990771) (lf 135250333057072) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 891820483057057806) (lf 13221666949)) (node (lf 10773348927599370608674) (lf 11544059948) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 532543) (lf 7084324429206577840156) (lf 532543) (lf 532543)) (node (lf 1843421) (lf 123157382692916) (lf 1843421) (lf 1843421))) (node (node (lf 42333143932939) (lf 3277113) (lf 107764488110136) (lf 42333143932939)) (node (lf 26941055131685) (lf 14362632278) (lf 26941055131685) (lf 26941055131685)) (node (lf 127007083520135) (lf 774706002426953758) (lf 127007083520135) (lf 127007083520135)) (node (lf 6778560549) (lf 131955757547606) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801187861) (lf 3178857) (lf 7969876246530466807864) (lf 46732801187861)) (node (lf 12148170899) (lf 8855220860888101011472) (lf 12148170899) (lf 12148170899)) (node (lf 15973728458) (lf 100066833039414) (lf 15973728458) (lf 15973728458)) (node (lf 13429734148749317144620) (lf 891797948437413910) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 48932092846101) (lf 83567984533528) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 7084333434206809341976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 116559775957036) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724904574675183108148) (lf 1107994370387132486) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 8560172037099036901396) (lf 11208302727)) (node (lf 1368103) (lf 954862082686615587) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 810733699934355484) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 8265096208204882935862) (lf 14967038111) (lf 14967038111))) (node (node (lf 6346382602072256233604) (lf 3227973) (lf 129755660517446) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 7822104113566684741648) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973286981) (lf 8855247890182446678046) (lf 5973286981) (lf 5973286981)) (node (lf 7047274535) (lf 1071941932593037320) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283269) (lf 3178869) (lf 9445705851019532632132) (lf 117110136283269)) (node (lf 93091568025198314593337364) (lf 8855301925681393827856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 1080980470076670036) (lf 5839167571) (lf 5839167571)) (node (lf 7449927727) (lf 16510050422) (lf 7449927727) (lf 7449927727))) (node (node (lf 119309428007049) (lf 954848888547205148) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703129) (lf 100065759117336) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348809) (lf 100067235512366) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 118756383326216) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1138823) (lf 2105473) (lf 108861046964236) (lf 1138823)) (node (lf 103914386137229) (lf 10603749406) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564851) (lf 123155503644696) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638552) (lf 8855401021365870575662) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 84122371432581) (lf 3309861) (lf 9076770944255903072278) (lf 84122371432581)) (node (lf 92919941079177) (lf 1008911880586788928) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 7896107269240841109532) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 117660629778496) (lf 843843) (lf 843843))) (node (node (lf 1140973577) (lf 3375445) (lf 7231952429390097743908) (lf 1140973577)) (node (lf 131403384971431) (lf 711647911062257680) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874296258756) (lf 116558836432926) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282160193960349040712) (lf 85222217662478) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87421443301511) (lf 3539327) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 6715317487938654404632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 7896017206044386557996) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194609) (lf 1071947981182058534) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 13288128526) (lf 4630618117)) (node (lf 303139) (lf 878297596391964716) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 783718704608559132) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 109963242962996) (lf 1728715) (lf 1728715))) (node (node (lf 1138699) (lf 3178801) (lf 135251071254566) (lf 1138699)) (node (lf 3154485291) (lf 123151745384515) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276495052932) (lf 131951865233436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 1080981565829988428) (lf 1990851) (lf 1990851))) (node (node (lf 10134659219) (lf 3539291) (lf 9445804913718660546598) (lf 10134659219)) (node (lf 62125695672337) (lf 774698305845559312) (lf 62125695672337) (lf 62125695672337)) (node (lf 42336231399437) (lf 11544100908) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992018976014504) (lf 747682760227078164) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7896026202252887867526) (lf 10939924496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 963862689435271192) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 105564659515436) (lf 1761367) (lf 1761367)) (node (lf 7986896947) (lf 891820488761327684) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 1153040260453302286) (lf 1006706695)) (node (lf 99517413531813) (lf 864786796906020910) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 8264916049926136627228) (lf 4228243487) (lf 4228243487)) (node (lf 1810589) (lf 7896071254737473241142) (lf 1810589) (lf 1810589))) (node (node (lf 24740957888517) (lf 3506491) (lf 129754720993336) (lf 24740957888517)) (node (lf 59926672416805) (lf 15033172035) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486466154191170060422) (lf 94568603549726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 698139315229851656) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108257235091) (lf 3342697) (lf 9445615772429915291704) (lf 117108257235091)) (node (lf 16308920467) (lf 7822230214356251344912) (lf 16308920467) (lf 16308920467)) (node (lf 7583932489) (lf 12215189558) (lf 7583932489) (lf 7583932489)) (node (lf 132507057873069) (lf 11007123492) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10330573028832560988180) (lf 10200834072) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772813337) (lf 95667712540696) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976533143) (lf 8855446056262632734764) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662517) (lf 1062977065811017832) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13356032135) (lf 3375389) (lf 10066722838) (lf 13356032135)) (node (lf 88859811120685952352403462) (lf 12080930868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806492703664705568816) (lf 8855247889082935050268) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6510321753) (lf 117659958689846) (lf 6510321753) (lf 6510321753))) (node (node (lf 774704907278172292) (lf 3162439) (lf 127557845188696) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 6346382602065745772560) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933166948361) (lf 7896026205547059920926) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 698139315498287116) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230218758660702340) (lf 3211639) (lf 9445840970003470270552) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 7896107262643771342864) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 1080987067146436704) (lf 16309199059) (lf 16309199059)) (node (lf 16175194343) (lf 828752501791981604) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969822186296669536392) (lf 10469531676) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 833265998702641304) (lf 8855301930079440338968) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287332377) (lf 8265006131814288850990) (lf 53332287332377) (lf 53332287332377)) (node (lf 135805928128694) (lf 972852292208689160) (lf 135805928128694) (lf 135805928128694)))))) (node (node (node (node (node (lf 548869) (lf 17248919741) (lf 7969885227341442498568) (lf 548869)) (node (lf 253979) (lf 864780749256523806) (lf 253979) (lf 253979)) (node (lf 499755) (lf 954846689524023320) (lf 499755) (lf 499755)) (node (lf 123709622509781) (lf 109962840309806) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 79791760533807327459983364) (lf 3522845) (lf 127553416003606) (lf 79791760533807327459983364)) (node (lf 127005875314855) (lf 954863182198366262) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231151800) (lf 7822239228152575868956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474265) (lf 7822320312737077985344) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 25840603750411) (lf 3195211) (lf 140751984918616) (lf 25840603750411)) (node (lf 26941189316623) (lf 7379400270195359711248) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745161) (lf 8265006123018195828766) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 747682759690207244) (lf 15638257863) (lf 15638257863))) (node (node (lf 30238650343447) (lf 3342711) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 1080943082922934288) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 7379481350381815316524) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 1062939682415673380) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 1335435) (lf 17248952545) (lf 140746884644876) (lf 1335435)) (node (lf 990895282651873420) (lf 100066833752118) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1400987) (lf 6641539521041959993372) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 7822239241346715402292) (lf 761939) (lf 761939))) (node (node (lf 110512261111941) (lf 3309863) (lf 129753378816036) (lf 110512261111941)) (node (lf 101716168319113) (lf 12885450816) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115943860034904130) (lf 1080949679992700956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 1080973869248512072) (lf 1925349) (lf 1925349))) (node (node (lf 3288473609) (lf 3359063) (lf 882796790993518630) (lf 3288473609)) (node (lf 130854635823274) (lf 900812294115098640) (lf 130854635823274) (lf 130854635823274)) (node (lf 1044953874296242312) (lf 123155906297886) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789404841) (lf 101165472088078) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 118209782161559) (lf 783715955024183312) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508519) (lf 8264843990133075312664) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 819749695282135084) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347177) (lf 108862053597232) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 17180917774) (lf 10000343173)) (node (lf 1368227) (lf 900814494413422636) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 963862689703706652) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 12080218164) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476770955) (lf 3391797) (lf 14496235568) (lf 11476770955)) (node (lf 11611234443) (lf 1597516) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 900812295054622750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 8855401042256591503444) (lf 7047258181) (lf 7047258181))) (node (node (lf 29139004465171) (lf 3490145) (lf 1071964470836232240) (lf 29139004465171)) (node (lf 1466419) (lf 6715398548333900709904) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 11678318638) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 1044920335634071572) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759301653) (lf 774708756306296856) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642742935) (lf 6641602569237720039448) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 954857684640301100) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 1098986071620747332) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2617368583) (lf 3178773) (lf 108861583835156) (lf 2617368583)) (node (lf 99517413499013) (lf 11677319203) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 7822203199355556839452) (lf 12953575583) (lf 12953575583)) (node (lf 778327) (lf 7822320307239519846454) (lf 778327) (lf 778327))) (node (node (lf 86321394720907) (lf 3440961) (lf 127556503011396) (lf 86321394720907)) (node (lf 90673421184014633310388236) (lf 5829855753602429288464) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 8264925058224903012382) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 85221278351368) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339658901) (lf 3211631) (lf 9445705844422462865464) (lf 99516339658901)) (node (lf 29140480991253) (lf 7822239221555506102288) (lf 29140480991253) (lf 29140480991253)) (node (lf 7584096329) (lf 963880282695057480) (lf 7584096329) (lf 7584096329)) (node (lf 15906676909) (lf 13154607172) (lf 15906676909) (lf 15906676909))) (node (node (lf 119307280507029) (lf 774708756574732316) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719541) (lf 8264952076524132401176) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 98967723868206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 9126920200) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 548883) (lf 140753327849660) (lf 81373255860236) (lf 548883)) (node (lf 1269899) (lf 86866519416862) (lf 1269899) (lf 1269899)) (node (lf 516123) (lf 10201169944) (lf 516123) (lf 516123)) (node (lf 123709622509721) (lf 1080959575597350958) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9740205143287027277828) (lf 3473695) (lf 135249997512726) (lf 9740205143287027277828)) (node (lf 127005875298439) (lf 12214362166) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 864776895462899740) (lf 565315) (lf 565315)) (node (lf 140752589668572) (lf 1008911876090331200) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9961448981879765196810) (lf 3391821) (lf 140753058660456) (lf 9961448981879765196810)) (node (lf 61026049810471) (lf 8855139796094808195088) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906183) (lf 109961766567966) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 891797947766325260) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836371475) (lf 3416479) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702859460757) (lf 117657408552976) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972254741) (lf 8264925065921484406828) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211049) (lf 1153011674963247140) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1089541) (lf 141303352131776) (lf 8707836057283482812428) (lf 1089541)) (node (lf 52228882882575) (lf 13087604812) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362575917) (lf 711654508132024348) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 864790089602433076) (lf 1827037) (lf 1827037))) (node (node (lf 110512261243017) (lf 3375405) (lf 11140464678) (lf 110512261243017)) (node (lf 828755251310133384) (lf 13422362659) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 97926681115943859833552900) (lf 8855392004271011168284) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 117661166649416) (lf 1925351) (lf 1925351))) (node (node (lf 9731932296) (lf 3539287) (lf 7305739406784581795878) (lf 9731932296)) (node (lf 26941189365777) (lf 1080956279210246160) (lf 26941189365777) (lf 26941189365777)) (node (lf 12175328511995280900106) (lf 819749701456150572) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 128108474212521) (lf 127553751547918) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 100615985488007) (lf 79169937760272) (lf 100615985488007) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 711652309108768792) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 8855256905078282829868) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753663541484) (lf 130852286480432) (lf 140753663541484) (lf 140753663541484)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 118753161773070) (lf 11074117765)) (node (lf 29140078338053) (lf 1008900885470511148) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592311) (lf 6420241642551826022428) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 8855401024664405458996) (lf 6241820701) (lf 6241820701))) (node (node (lf 1155085) (lf 3424567) (lf 16375513136) (lf 1155085)) (node (lf 15771984011) (lf 14228414548) (lf 15771984011) (lf 15771984011)) (node (lf 13490512007) (lf 6420241643651337650206) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 131955623329876) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801155093) (lf 3228003) (lf 1062977062656868400) (lf 46732801155093)) (node (lf 7717969971) (lf 7822203192758487072784) (lf 7717969971) (lf 7717969971)) (node (lf 130856783528134) (lf 1080962877890625588) (lf 130856783528134) (lf 130856783528134)) (node (lf 59930564993069) (lf 747682760361295894) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 48932092846103) (lf 864780748853870616) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925158) (lf 8264916047727113371672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 11543347244) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1675403390463279188) (lf 1044943975603830854) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 4765048839) (lf 3162391) (lf 140747421515796) (lf 4765048839)) (node (lf 8412490009117514285188) (lf 98961147199523) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 864796144030826654) (lf 95667980976156) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843423) (lf 1008906378532192310) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743109) (lf 3547567) (lf 140750642741316) (lf 95117487743109)) (node (lf 130303739125925) (lf 6641512492847125954576) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745223) (lf 7084360459103108497438) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 972862740790706184) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626117) (lf 3309935) (lf 8560262135479863541828) (lf 99516339626117)) (node (lf 64325255864341) (lf 864770298393133072) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513271052548505616) (lf 123156577386572) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 7584211047) (lf 15838961772) (lf 7584211047) (lf 7584211047))) (node (node (lf 101715094446217) (lf 864780749122306076) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 7896026202248525037592) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348821) (lf 7822239238048180518958) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 101164197019656) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1204357) (lf 1720445434319323198) (lf 9395634188) (lf 1204357)) (node (lf 10478164998020038606868) (lf 1080953531370700830) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548467) (lf 8265105198911463276568) (lf 1548467) (lf 1548467)) (node (lf 119311307448473) (lf 8855392014166615818286) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 92919001325703) (lf 3195173) (lf 7305793441184017317910) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 954868685058244672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 8855301932278463594524) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 8855392024062220468288) (lf 876645) (lf 876645))) (node (node (lf 26939175854093) (lf 3244369) (lf 135256305746036) (lf 26939175854093)) (node (lf 91276186993368266130636814) (lf 6420178585559972954128) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502109321) (lf 1080950779504328734) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 1071941932861472780) (lf 1908841) (lf 1908841))) (node (node (lf 87421443301523) (lf 3441023) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 6346382606463792283672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 7084360466799689891884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584210993) (lf 972868789379727398) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 393230) (lf 4630585349)) (node (lf 122056462254230) (lf 1597608) (lf 122056462254230) (lf 122056462254230)) (node (lf 4094009373) (lf 8855148809891132719132) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 105565196386356) (lf 1827027) (lf 1827027))) (node (node (lf 7379454317793297612932) (lf 3408175) (lf 118758396592166) (lf 7379454317793297612932)) (node (lf 1044936279962468488) (lf 116553870311459) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 954873085387358340) (lf 117658213859356) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990891) (lf 1008922871206674508) (lf 1990891) (lf 1990891))) (node (node (lf 1543675923) (lf 3391835) (lf 9076689888258703278118) (lf 1543675923)) (node (lf 62125695688721) (lf 6715389541134645952528) (lf 62125695688721) (lf 62125695688721)) (node (lf 5167996997) (lf 963864889532268588) (lf 5167996997) (lf 5167996997)) (node (lf 8855486620552901755048) (lf 698140415546802196) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 6715326495144419672198) (lf 1080953530431176720) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730988573316399126) (lf 810740302104395800) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9002984002601856041108) (lf 7896071249239915102252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913395) (lf 882806692436803640) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 1044942872669356046) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 11543273516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 7379472334386467536924) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 131953475846196) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957921293) (lf 3359035) (lf 108863999754296) (lf 24740957921293)) (node (lf 26941055131661) (lf 14362001475) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503909063) (lf 7822194193255813709854) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076773038304034852) (lf 131956428636256) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 83418980840614172431630340) (lf 3211625) (lf 8560172056890246201400) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 95667175669776) (lf 16308936883) (lf 16308936883)) (node (lf 15973728454) (lf 954863187835650102) (lf 15973728454) (lf 15973728454)) (node (lf 13429734148749316948012) (lf 972862741730230294) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 48932092846089) (lf 954846689523949592) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 783709903146827800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 8265105209906579554348) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724904574675183108148) (lf 1044953871208480856) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 8560181044298291658772) (lf 13355786375)) (node (lf 10846928735012479320070) (lf 954862082686738484) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 96718788228421268288241712) (lf 7822230220953321111580) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1826975) (lf 116560447045686) (lf 1826975) (lf 1826975))) (node (node (lf 702640716170477700) (lf 3260741) (lf 134153707094086) (lf 702640716170477700)) (node (lf 846771849111306380) (lf 83572547584016) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7047028805) (lf 98966650126366) (lf 7047028805) (lf 7047028805)) (node (lf 7986864231) (lf 1098963530357309448) (lf 7986864231) (lf 7986864231))) (node (node (lf 6641530511650192507012) (lf 3277173) (lf 9003056050843736145988) (lf 6641530511650192507012)) (node (lf 93091568025196665124454420) (lf 105562780467216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7718215763) (lf 14228455508) (lf 7718215763) (lf 7718215763)) (node (lf 13503521126143666995246) (lf 17181139072) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 828746454143238280) (lf 1008895937198424092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973658265) (lf 864774696439644184) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287348761) (lf 864786791067549742) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805189939383) (lf 127552476479496) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1204359) (lf 8657969249) (lf 118756651761676) (lf 1204359)) (node (lf 121506572181645) (lf 94569275613228) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564843) (lf 131951596797976) (lf 1564843) (lf 1564843)) (node (lf 977398781112287384) (lf 117659421818926) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 92918464454789) (lf 3326245) (lf 9445840933719586553878) (lf 92918464454789)) (node (lf 128104447402149) (lf 1008911876090257472) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 109961632350236) (lf 1613893) (lf 1613893)) (node (lf 876611) (lf 8855446067257749012544) (lf 876611) (lf 876611))) (node (node (lf 3288473615) (lf 3391829) (lf 7305739405685070168100) (lf 3288473615)) (node (lf 131404458746023) (lf 86871082516496) (lf 131404458746023) (lf 131404458746023)) (node (lf 972888033719779464) (lf 8265105202209998159902) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1621353597059760200) (lf 1269774) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615985504407) (lf 684626312694005776) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 7084252369413516525592) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 8264952087519248678956) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584161841) (lf 1098969578946330662) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 14496235534) (lf 2483200005)) (node (lf 319523) (lf 810742494416699427) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 810740302372831260) (lf 1581245) (lf 1581245)) (node (lf 1728667) (lf 954862082686812212) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 3211569) (lf 140748629475366) (lf 1006739467)) (node (lf 3020251147) (lf 131952334995532) (lf 3020251147) (lf 3020251147)) (node (lf 1630279) (lf 774711505488019486) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 14362001484) (lf 1990819) (lf 1990819))) (node (node (lf 12013707411) (lf 3318163) (lf 882806686598234160) (lf 12013707411)) (node (lf 62126769446929) (lf 7822194185559232315408) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241755205) (lf 864786797241565230) (lf 6241755205) (lf 6241755205)) (node (lf 7449976939) (lf 85222083657748) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900678) (lf 9664225296) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505339063) (lf 1008898685709058072) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254355) (lf 7822320301741961707564) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577896691) (lf 972885282054144068) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1543577607) (lf 3211535) (lf 1153052355081388046) (lf 1543577607)) (node (lf 95119098552453) (lf 900815593925050414) (lf 95119098552453) (lf 95119098552453)) (node (lf 516143) (lf 8855211860285916020764) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 8265006136212335362102) (lf 1826911) (lf 1826911))) (node (node (lf 42333143932933) (lf 3522875) (lf 135252279214136) (lf 42333143932933)) (node (lf 59926672416781) (lf 15033983072) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 7084333437505344225310) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 698140414741495816) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626131) (lf 3195245) (lf 9002902921859335503928) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 8855247882485865283600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5167980561) (lf 105564391178304) (lf 5167980561) (lf 5167980561)) (node (lf 15906726061) (lf 11141341222) (lf 15906726061) (lf 15906726061))) (node (node (lf 10330573028832560988168) (lf 10939990040) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558553) (lf 6715425574329711493144) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 123156845821996) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706483601589) (lf 1099009161364930670) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 891803995751907463) (lf 3391773) (lf 101165136543766) (lf 891803995751907463)) (node (lf 100617059377319) (lf 12080144436) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806492703664571351088) (lf 98966515908636) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 8657838173) (lf 8855446061760190873654) (lf 8657838173) (lf 8657838173))) (node (node (lf 774704907479523460) (lf 3211591) (lf 129756868477016) (lf 774704907479523460)) (node (lf 8707709974640019669132) (lf 6420169578360718196752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 8264961087021922041886) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 698140415009931276) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957683957892) (lf 3228023) (lf 8781713156148537688168) (lf 7822230220957683957892)) (node (lf 134702591025331) (lf 8855337954478412857360) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 15033761888) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 882795697320525860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 972878684850667656) (lf 92369916772382) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495894168) (lf 105563317338136) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 48933972287513) (lf 8855301942174068244526) (lf 48933972287513) (lf 48933972287513)) (node (lf 1112522164304265398) (lf 7969822176946659196936) (lf 1112522164304265398) (lf 1112522164304265398)))))) (node (node (node (node (node (lf 90119) (lf 140753864851676) (lf 8560262102494514708488) (lf 90119)) (node (lf 1286299) (lf 864777994370547742) (lf 1286299) (lf 1286299)) (node (lf 499739) (lf 963853888912982040) (lf 499739) (lf 499739)) (node (lf 119311441764553) (lf 954858784151928878) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 9740205138888510980100) (lf 3359007) (lf 129752439291926) (lf 9740205138888510980100)) (node (lf 127004935774343) (lf 1008906383028650038) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441922748) (lf 7896026204447548293148) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564942040) (lf 109964048269376) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 25840603750407) (lf 3244363) (lf 129757942218856) (lf 25840603750407)) (node (lf 61026184060967) (lf 702640711807500304) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125765) (lf 8855301933377975222302) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 85221546786828) (lf 15638257831) (lf 15638257831))) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025317) (lf 9664299024) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 783720898263105580) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1071946881670430756) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1597579) (lf 17248952513) (lf 972854491231944716) (lf 1597579)) (node (lf 8117414155484147122316) (lf 105564391891008) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295240175770) (lf 6715326497336932417564) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761931) (lf 7896026217641687826484) (lf 761931) (lf 761931))) (node (node (lf 92919001391241) (lf 3326247) (lf 134151425392676) (lf 92919001391241)) (node (lf 128105521160357) (lf 13087801408) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926090784102505085681668) (lf 10469605404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 13422395464) (lf 1990885) (lf 1990885))) (node (node (lf 10035244958226898321416) (lf 3408215) (lf 972868784883105830) (lf 10035244958226898321416)) (node (lf 130854635823270) (lf 92368641032208) (lf 130854635823270) (lf 130854635823270)) (node (lf 1663051) (lf 131951999451166) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 107762541953038) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 100615985488019) (lf 864780748316999696) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508503) (lf 8855139800492854706200) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307415701) (lf 7822239236948668891180) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837160) (lf 118757658394672) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 11074084997) (lf 3490055) (lf 972868784883023886) (lf 11074084997)) (node (lf 1400995) (lf 900814488306475052) (lf 1400995) (lf 1400995)) (node (lf 1548461) (lf 1008898685977493532) (lf 1548461) (lf 1548461)) (node (lf 6510321741) (lf 8265096207105371308084) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624254603) (lf 3424565) (lf 15570108464) (lf 13624254603)) (node (lf 15772000427) (lf 963886874261880899) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504384708614) (lf 954855490583167006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 117661971955796) (lf 7047258149) (lf 7047258149))) (node (node (lf 46731190509587) (lf 3514795) (lf 1071975465952673840) (lf 46731190509587)) (node (lf 3691421747) (lf 7084333429808762830864) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939107644646129676) (lf 900818892795478068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943819) (lf 1071941933398343700) (lf 16040943819) (lf 16040943819))) (node (node (lf 48929945346069) (lf 783715955561054232) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322647) (lf 6715389545532692463640) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151174) (lf 963864884029259820) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16309182643) (lf 1107993270875504708) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4764852231) (lf 3195157) (lf 118757188632596) (lf 4764852231)) (node (lf 125906229502117) (lf 11678277678) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 7895990175650529263644) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 8265042165009354391606) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743115) (lf 3473729) (lf 129755526299716) (lf 95117487743115)) (node (lf 90673421238059478307651596) (lf 756688309945827344) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286983) (lf 8855220868584682405918) (lf 5973286983) (lf 5973286983)) (node (lf 16443547813) (lf 828747552714588168) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525703317) (lf 3244399) (lf 7969885260326791331908) (lf 117108525703317)) (node (lf 64324987412501) (lf 8264961079325340647440) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510157841) (lf 1008916278968844360) (lf 6510157841) (lf 6510157841)) (node (lf 1080994218402152620) (lf 13288824902) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 101715094462601) (lf 783715955829489692) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974313) (lf 8855247886883911794712) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061472918) (lf 7084369475098456277038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 74770012028936) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 134156258083004) (lf 7231790286609372577804) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 954849988058832926) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 8265096191712208519192) (lf 417835) (lf 417835)) (node (lf 119311441666201) (lf 11677564974) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 84122371432583) (lf 3490079) (lf 140747555733526) (lf 84122371432583)) (node (lf 6715398561535624495238) (lf 900825489529700416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 7822284264148849655836) (lf 581699) (lf 581699)) (node (lf 140752589668568) (lf 12885524544) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 9961448981879765196806) (lf 3457357) (lf 135255768875116) (lf 9961448981879765196806)) (node (lf 61026049810447) (lf 85771570872336) (lf 61026049810447) (lf 61026049810447)) (node (lf 119310502125705) (lf 954849988058906654) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 972862741059141644) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322458773) (lf 123154966773776) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 8855220876281263800364) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913457) (lf 91269867372582) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 872488965) (lf 3162371) (lf 9932275726) (lf 872488965)) (node (lf 10551960982613777399830) (lf 123156577935456) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 7822131141761518780444) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 7896071253637961613364) (lf 1810643) (lf 1810643))) (node (node (lf 6198790635083801870468) (lf 3391789) (lf 101166210285606) (lf 6198790635083801870468)) (node (lf 1044936279962468516) (lf 13423108168) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125908377215173) (lf 116558702215196) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 123158724870216) (lf 1990887) (lf 1990887))) (node (node (lf 1187980) (lf 3178841) (lf 7969822193439333613606) (lf 1187980)) (node (lf 62125695688749) (lf 11275468816) (lf 62125695688749) (lf 62125695688749)) (node (lf 1925323) (lf 864785697729937452) (lf 1925323) (lf 1925323)) (node (lf 132506789159081) (lf 130852286480398) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118208171532423) (lf 107212048007184) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 7895918115857467949080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 100067101294636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753663541480) (lf 134150821412912) (lf 140753663541480) (lf 140753663541480)))) (node (node (node (lf 13221601413) (lf 3260681) (lf 140746078683150) (lf 13221601413)) (node (lf 55528894341157) (lf 1080958479508570156) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 6641602571436743295004) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 117659824472116) (lf 6241755165) (lf 6241755165))) (node (node (lf 15944059559947) (lf 3178809) (lf 16509747248) (lf 15944059559947)) (node (lf 8633859947400709554314) (lf 14227767363) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023060679) (lf 6641602572536254922782) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 8855446079352376918102) (lf 7852564549) (lf 7852564549))) (node (node (lf 29139004465157) (lf 3309923) (lf 1071984262045827120) (lf 29139004465157)) (node (lf 92487031301390908245950482) (lf 7895990169053459496976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14899822790) (lf 12080971828) (lf 14899822790) (lf 14899822790)) (node (lf 62129722466349) (lf 85222217875478) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759285257) (lf 900809545872900120) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 8855211858086892765208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 7896161321232462676012) (lf 119311441748167) (lf 119311441748167)) (node (lf 1675403390463279156) (lf 1062958374113345606) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 79187223900077411688054791) (lf 3277079) (lf 7305739396888977145876) (lf 79187223900077411688054791)) (node (lf 8412526037914533249156) (lf 98966985867316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 6715425576528734748700) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 12214435894) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293082253) (lf 3178821) (lf 118760544075846) (lf 95118293082253)) (node (lf 130303739125901) (lf 7084234350616960499728) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166964745) (lf 810734799445983262) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 1044920334828765192) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108525670533) (lf 3342703) (lf 8707836088069808390212) (lf 117108525670533)) (node (lf 64324987297813) (lf 7822284257551779889168) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513271053890682896) (lf 131952670539852) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 7584210991) (lf 15973179502) (lf 7584210991) (lf 7584210991))) (node (node (lf 119307280490633) (lf 89620667269148) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107875993) (lf 8264961083723387158552) (lf 101717107875993) (lf 101717107875993)) (node (lf 48934106603593) (lf 7896026214343152943150) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 107761266884616) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1335429) (lf 1720445433782452286) (lf 101164465455116) (lf 1335429)) (node (lf 10478164998020038606860) (lf 1080950779504255006) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548459) (lf 8855401009271242670104) (lf 1548459) (lf 1548459)) (node (lf 123709622395033) (lf 116559910174766) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110511187370119) (lf 3227941) (lf 8560172038198548529174) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 954868679756505152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 105563585773596) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 116561118134336) (lf 942181) (lf 942181))) (node (node (lf 1140973581) (lf 3195219) (lf 140753863966836) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 7084261372214724771856) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595131529) (lf 10603823134) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 1098963530625744908) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615582834835) (lf 3473791) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 6420169582758764707864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 810742496027377708) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584194665) (lf 1044926383417786406) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 12348489742) (lf 1409392645)) (node (lf 999903581552459926) (lf 783720896249823267) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559221) (lf 86871887822876) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 900818886621462580) (lf 1827019) (lf 1827019))) (node (node (lf 7379454317793767399558) (lf 3457327) (lf 127554489745446) (lf 7379454317793767399558)) (node (lf 1044936279962452104) (lf 116553870311491) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1026930679425286276) (lf 8855446047466539712540) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925315) (lf 1080980466318344268) (lf 1925315) (lf 1925315))) (node (node (lf 3422740499) (lf 3440987) (lf 8781623047872106397734) (lf 3422740499)) (node (lf 35737416605713) (lf 7084324422609508073488) (lf 35737416605713) (lf 35737416605713)) (node (lf 7315497035) (lf 1008900885806055468) (lf 7315497035) (lf 7315497035)) (node (lf 1049465172316979368) (lf 10403086356) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7895918115861830975622) (lf 1080971122617221136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957927) (lf 900812294651969560) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 8265006130714777223212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 891813891691561016) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 7231862348606289805445) (lf 3195149) (lf 1044943972181000206) (lf 7231862348606289805445)) (node (lf 10773348927598900822020) (lf 810743601377476654) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 774704902915325980) (lf 4228309023) (lf 4228309023)) (node (lf 1810645) (lf 864791189114060854) (lf 1810645) (lf 1810645))) (node (node (lf 42333143965709) (lf 3391803) (lf 118759604551736) (lf 42333143965709)) (node (lf 33538393350181) (lf 15033172003) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430036103) (lf 8264916051025648255006) (lf 14430036103) (lf 14430036103)) (node (lf 15906709733) (lf 698134917183275016) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321931657363) (lf 3228009) (lf 8707746009480191049784) (lf 86321931657363)) (node (lf 12282388627) (lf 7084360451406527102992) (lf 12282388627) (lf 12282388627)) (node (lf 130856783528134) (lf 963870387090407478) (lf 130856783528134) (lf 130856783528134)) (node (lf 13429734148748914294828) (lf 1044920335768289302) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 10330428896601853558792) (lf 963853888912646168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515577) (lf 7895990173451506008088) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 8855401020266358947884) (lf 135804250415255) (lf 135804250415255)) (node (lf 1675403389523623988) (lf 1071975468972752984) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 8707836061681529323540) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 1008905283517022260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11806492703664705601592) (lf 7896017197248293535772) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843297) (lf 8265105215404137693238) (lf 1843297) (lf 1843297))) (node (node (lf 774698310208405636) (lf 3293509) (lf 135253218738246) (lf 774698310208405636)) (node (lf 1062952877763674276) (lf 5829873768000938803216) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 4899512329) (lf 819741998700740638) (lf 4899512329) (lf 4899512329)) (node (lf 7449927751) (lf 1107970729612066824) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822122132367603810436) (lf 3309941) (lf 9445705852119044259910) (lf 7822122132367603810436)) (node (lf 93091568025198314593222676) (lf 900799095412162576) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102158438002440724053245970) (lf 1080981569588297814) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194347) (lf 747687708499165220) (lf 16175194347) (lf 16175194347))) (node (node (lf 972861642219094152) (lf 1080953531236483100) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288604825) (lf 7896071238244798824472) (lf 106115288604825) (lf 106115288604825)) (node (lf 48934106505241) (lf 7822284274044454305838) (lf 48934106505241) (lf 48934106505241)) (node (lf 135805928259798) (lf 135249057988616) (lf 135805928259798) (lf 135805928259798))))) (node (node (node (node (lf 1335431) (lf 8657969217) (lf 129751768203276) (lf 1335431)) (node (lf 846763051944411276) (lf 107213927809068) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 756691609286066204) (lf 1564827) (lf 1564827)) (node (lf 1008925627905540248) (lf 8855446057362144362542) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110510650499205) (lf 3162407) (lf 11006246948) (lf 110510650499205)) (node (lf 101716168335497) (lf 1080969474624847936) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734412161093) (lf 954848888547278876) (lf 46734412161093) (lf 46734412161093)) (node (lf 942147) (lf 123158187999296) (lf 942147) (lf 942147))) (node (node (lf 26939175837705) (lf 3424597) (lf 7305793448880598712356) (lf 26939175837705)) (node (lf 104465350082726) (lf 774711504548495376) (lf 104465350082726) (lf 104465350082726)) (node (lf 1044945627757707400) (lf 8855401012569777553438) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1621357445551800392) (lf 90170355646478) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 118208171548823) (lf 734173610343907344) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772796967) (lf 702645109854011416) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 8855247897879028072492) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 1107976778201088038) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 15570108430) (lf 4630683653)) (node (lf 352291) (lf 810742501865848876) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 819747501627588636) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 963869282075770932) (lf 1663131) (lf 1663131))) (node (node (lf 2885804043) (lf 3244337) (lf 12348489776) (lf 2885804043)) (node (lf 7181017131) (lf 131954482479180) (lf 7181017131) (lf 7181017131)) (node (lf 12027736550504451858498) (lf 810740302507048990) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8929278100447367282850) (lf 1080987063388209228) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161207443) (lf 3375457) (lf 972878680487821360) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 8264916043329066860560) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7315497029) (lf 900815594260594734) (lf 7315497029) (lf 7315497029)) (node (lf 7449960523) (lf 882790749048438804) (lf 7449960523) (lf 7449960523))) (node (node (lf 7896026205551422750854) (lf 13087408144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 1080956279747117080) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 8265042159511796252716) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 1044942876092203076) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2617319431) (lf 3244303) (lf 9932505108) (lf 2617319431)) (node (lf 125905692598437) (lf 95668450983982) (lf 125905692598437) (lf 125905692598437)) (node (lf 516127) (lf 94568469331996) (lf 516127) (lf 516127)) (node (lf 6510338135) (lf 8855301946572114755638) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217805837) (lf 3350935) (lf 140749837434936) (lf 42334217805837)) (node (lf 59926403915789) (lf 16107462768) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528773) (lf 7379481342685233922078) (lf 4899528773) (lf 4899528773)) (node (lf 16443613413) (lf 10402988040) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670547) (lf 3244397) (lf 9076689898154307928120) (lf 117108525670547)) (node (lf 1482805) (lf 98965710602256) (lf 1482805) (lf 1482805)) (node (lf 7584096333) (lf 1008911880922333248) (lf 7584096333) (lf 7584096333)) (node (lf 16175177957) (lf 1269808) (lf 16175177957) (lf 16175177957))) (node (node (lf 10330573028832560971784) (lf 10201096216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542169) (lf 7379508360984463310872) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061571270) (lf 131952938975276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547861) (lf 76974940848136) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1122313) (lf 3440925) (lf 107762206408726) (lf 1122313)) (node (lf 96218610196615) (lf 864791194952532022) (lf 96218610196615) (lf 96218610196615)) (node (lf 141300197744825) (lf 7084369465202851627036) (lf 141300197744825) (lf 141300197744825)) (node (lf 8657838169) (lf 123157516910646) (lf 8657838169) (lf 8657838169))) (node (node (lf 17043571204107) (lf 3227975) (lf 130856380121176) (lf 17043571204107)) (node (lf 1062952877763625100) (lf 6641530507245635469328) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7047159881) (lf 8855256897381701435422) (lf 7047159881) (lf 7047159881)) (node (lf 6912794663) (lf 9395462156) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 109960827043856) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 16107503728) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 891802896575283236) (lf 16175194287) (lf 16175194287))) (node (node (lf 972878684850651272) (lf 774708756708950046) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845361676440) (lf 7896107267041817853976) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332287234073) (lf 105564793733166) (lf 53332287234073) (lf 53332287234073)) (node (lf 135805122822326) (lf 7305793433487435923464) (lf 135805122822326) (lf 135805122822326)))))))
set_option maxRecDepth 524288 in
private def p40766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5297fc48d006a12aa97ec0cd02654bce24a92f2a5f71bfc92945db8bb6190297cc87d1111497e165842691e3497c47852f7843605f2979c05325e54bd611e86ff04f14876383921ca5e7144c25c52f1860a09da977c90125ce09da976c9590e394bae8f688fc8bcf179c45352e98b520e240bd52e7927a2292972c70923ba4b8e35a8784a5c31c7496fd24312a54b761838276a5b71234367858b0955179e46f8903098517962f286350bcd4b6630492d78af2178a96ac7bd0dca1afa969c58d09554b4631084c90c35493e37285a5249d46b624a91aca59f0eac4374851927a2142966c1e9259701c405a43d38e1e01d426d43d187a2106c1e952c98db21cda91ac23b246921be11e886ea58f228c42fc97f10bd4b162ea84daa587005400881b4a58300440db52bf847a09dc932808890df1bcc0348278873725ac4374397873610541cb52bd840a198422f8815233608ba95dc6710992177a95cc6510cd61a228f5c07b23d54ade0cf86730bc54ad6336868c837b010c057801b01ed06e60de801d03714ace228866324514ac609d8174a55f19443088688a55b194c412868c916325c445852ab8de21c72954c2bb06314a9e37482708b3f167c32052a58e861e121dec3bd0772109a951c7690a990a5e234846b052d4a8623383caa53f1af4015529d827606da94dc6a30d4a1e1294cc0d91945256e46f895aa52f0e0c0ba48318de601b438e883112a54a5609d817aa52705c41ca47ff8ce219023fdc7fb0d5e1ffa943c15f250d4a46122928f8e220a5a348c62d0c621532347c6910c5a1a3a46ec99b082223b446e528d875e4a2e4ca88cd930e2332944c4950dca12ec32c85ad08f94a1e32c847ca50b0bdc17f82c501e94a0e23591f6844b081c11252818cde1a2293fc20d040e03d293ec57b0f910dee1bd8174a4f7091c162802aa4a701849295279874a09e293bc463090120c641888fb098549d600f86bea4e71bfc261c48f098549c631c854ea4df123c03684c4a4db22644bac96b12e949ae1a88426a4d3106421282f4a4cf091438686bea4cb46a44245263853e1c340398292a4c3021c44ac89524bf262c425525d92ae22fe4bf88bea4b71c6c13b9259a352254a92bc989117549569218910a4a7123c261808711f62624424525185860c7a48fc987123d493e24a8515009212e2926c7010e65492e2278474a49325043405247885e11da254c48d0951403e01c8041201d12fe24784bea48b224c921c98911f5095611d8254a48301c4058523f80ea153a91ec7010e6148ee24686c509ea12a242cc859112d48e63368688a46f1efc320523586d21b1c01e8256a4671b1427c871c919f0f8444f8989119d48c6091811d201148be3f1880a81fb04ec0bb40f981f2004c07e51af88d246ba914d2290d0148b61028457030a08ba915c7df0fb21afa914c479244f25144a388e8846f082411b52258b96122e420888a82ff202c40687bd0dbe1afa0bcc179002a05fa244c243008e1b9c1c382a504dd02e62458413091102de05c8011016d20d602984b49067003c41a8832a447263c49f522183be250c43bc98710ed487e36d84b2a43b09141df82a10529486e363825490d716a430d483d907a21aa90cc5d309b5485e1ac8426a42b0d441e648d1a40e2342909c98912a548468c58ca701b2317a469c96b11a5483e24a824300aa00aa906c6e10965482e905871c90cf262c43349639312258a797cf2f0c81482e9038954a4131ba402a84b691ef24f447b5207931622528ffc13d084d2276028838f02f520fe41f889c81970834065493192d624c2443d1ff110d48163b48324a407091414b5201827606d28c7c655231d47fe4c8893ea3fb05bc0af802aa3f7097417a51f985860c92111c659044547de33a8238a3eb09143898296a3e710ec24351f191e621664bf8858a3df10f424351e7840e479a47ac8f510d325ac434495f92fe257a8f6c98b11e147ae3898294924b264449251e990fa2502457c98d115d24ae4a3892a9083210449451e1840e47828f3c43b0449479647b893d1135478632d91e0a3c723c44c58954a3c3112411251df85860c8239dc7030e611ce639c86a30e75477638487f8a3b710e424051d987ee12028ebc3f3232d47561ea91d388420ca28e8c2470492109a8e7c2c305f546d622691b4a39b238c43ec98d10f9472e1fc90bea393096c21f82f4a38f238c462c98d1189471624c849b0c81470e2b985caa3830cf423c51bf86a246f6161843f084d46ee220816508f946e61128221088205ea8dbc44f089a37a28dac347075d46ce1f781fca36305ac0ff51af8412067411b51ad8dca12e28d5c8932353262444f51a7a32211ea8d2c103206923ae4cd8475108b2114475494b9062252c35048b792e222da459c991116508e61048238a34715e42d951a1840a0cf422884790462467e470919d9322221a8cdc999111f251c447498f9322263a8ccc3f1232f10dc2405195887e0bda8c9c4792323263c4c888e0a31f1114112518d889e10bc101832b08f2035447482171087210c441518ba316373406b8b42a317035406f8b86a3131ad435284490cb611f4111880f02ca1f92111c20702ce088a23ec207044511ee23e840108f5461e1018649085e08528c2c2050cc611441175183815a07fa8c0c3dd089a11ea8bfc52f0a99) (q (ReplayFast.packedGroup 6 0x447e890912309ea447a9c7c6db096d4d76032935ca71b1bcc13b538b8d8a1c6a9bdc70b09b54956378879d098649542b7535180ca0c14963c277258e043a91dc5412475448627484df22414c761c685aea5df019c8dc51b5a36a49ca974c6e1096d4b9e31a863b0a9d4b56298802aa57f03940155297905602e292dc66f0471486e32a8220a427042c9638276a37349cc37f8305236b240c1db8276932348e43369384931b194495a498b836e06ec4c4c46923ed261e38984da93031c1426d48ef838e23ba09fd1c5027d25fe285931c92e3017c95f496b840e46e24a8c6f324b5253e3609350929b08249bd45ab8e1216aa4a3c6f725dd251603692e6927b07c4974493b80b64d7249cc05f25e124de24a92d486f704f41bd4935827a4a5a499c23b2435085610182148463081411842538476094a12cc23b04b1094611d825084af08ec12b42178406085a10cc2030431084610182108427080c10944a5891a1292253c48d094d12b624684ac92330f648da422f840a08ba13dc23d04f509d611e827484ef08f413b44c7891e131a476c4f9242522464768890910b23b444248db928e236a037c94700dd237e4a3894490f3251c43c486191be2182429c8df10a5235e49e88d6915724f4455483b927a20ea480c93d1201243e4b8890e90c725c443148c7930e231a46cc98d11b1211e4c68846921b2634486490593222412465c99111950d3e4b5834e922f25ac4c0452d92fe14b2160c97f058124564bf89148aef262c2bb48c19316230241cc98b1071215e4c58856905f262441746d592a21b52350c94f0d4124264a686a08c5724ec3154907926e18aa482c9330c55236e49c862a91b324d43154577922e15da46bc9190aed14b6483852c9183241429648ab921214b2208c8db082122a646c8410908f235c208434f91820d3a160c8ab058120e645482c080df211c037400f9072003a41bc837001d20be417800e907720ec0075327840e4c9a988c06726214ae630292b8a5eb01b497a43d3892e0f4a14bc245052d4a9e12192a6a4c70914931527380da49ca807c03d201d20d624a8834a3b7118c8ed520d892a483290fc495243d463e103918e8283082c0a042cf848e0b3a149c24505250a461228290843f081c10f4221840e0882113c207044d09c6121827084df090c137426b848609aa136c24304d90a3e122828e896b125425a44bb892a12ea26dc49709b50d76124835c8b0b126c2c24269848609a211ac209046908ce1048232896f125425b44b3892a12ca2eec70f0bb9487603b921ca3eb01ec8fa5209892a48229c4c421083a0f329c3c19500554dfe27c937e85ff1a543ba42f985f2105c17f53858c62154a98ec049092e1b9425b52d38efe1eaa18dc62b08220c6c49c5213807e4b4a8dfc50f092e174c1e948fb8c5a18c42a742798de209e490992aa914f1b8498e489f88ce46fa441c88308220c6e4a388da852b0a7c039824524c61c3418d831d052913161af817a876f237c4534279847a123c44f88fb04f213141ce85bb03750a5614a83b7084d4e0e38487f6a4b708f4183878f24b54e0692c871aa6ff00fc91991e325a54c2e3f88871a61621c29bed2590e394dee122829704654de631d85e8a6ef19c42f15375848a0f043888290a603091498053738b22250448ec98d12394b4e24686c525a54dc68e68472a6c3123c9b0413fa46e190409f85848b574b8c3fb459f8b56167a9b7c23d062609da255c48d09554db6361871ca6d708f413c53698886109a977c23d26220c4c97753678226021a947c077048a0f2494753658de2130a8f5c24523d54d8e01881d101114d862e084c4a5bb08f496e535f8b8e24a63158929130e24da8f5c3bf23d54d7637992f0a6b7031c32053598d8a1bb43c7871aa6af047c04353018e224c029aac2ef084d256e429895b0e354d4e4ad8852a6a31e6438d534f826a071c0c8534783da4d1a9a6d26501054b1603c92c48b3b167432045dd892e01e42ee84da8017002c085534b8bf2304a4aec98b12b915462a886370aa9216e4c4885a92cf25fc4b35257a4ae0cfa9a2c6ff00da08f41839344a64708f4991534983de4d1e02280b4a68b1cf413b93438eea4d0645388df12dd4bce36d92f2a67f02ec08552f38b4e4bca46ac99111aa1042981c70526054bc611e92f0a67b19b4343533b8f7a1fda973c5c125cd4ce646f8870a66f1b5c3a1879f0ecd4cd61b6858f02a94cce34984c2a663214c46f89030983123c26052e7891e4b9a997c44307214b9e37f92e707464bd2497c1ef008a02c2300c8fb131224bc300532d848a47aa2dcc1e1016916d62da862f0b7112e624a84b8a5cf4b9c262532b89864ca6085885f11fd4c9e32c8220a64b18ec31b85dea64709dc1a09257a4ae227a2f3c6ff00da179a990c417063d4c1638382a30a2e4c12477c03f0b1a04d4255819111de21b64c4886ca63f0e9c3f8531d892a013c25b531b871216a43f2408d847a023298cc38902f14b1638284970a1a4b1298bc5810bc54c5635886b300554b9e9738900a627125c36b804f0a1212da981c6db2605486624b87030a1a4862988c6f709854c3e3299238a61b1f04213530b91be2612984c245052925e64c48978a60f1c1428493058db61cda93cc02301f5023637e92788117022c000808ca607142439853018782) (ReplayFast.packedGroup 6 0xe42a97c76f102d54b6073802aaa57096c156552986a20e52a93c5350b21549637084b8aa471f9c0c083d0aa430a0c1e5528ba5162052a8fc16b0b65463e32a918f08fa012c074815700555476466888aaa23194ca88551b8e1a0a42a86c4452a1954664c78816aa2f0d5ca8ac57d0281544e4428922aa232094a7b550f904a1a3aa86c655298d542e077821f05f60bd40b186e304dd542612d95052a0f200417b550584b60e4aa81c43929a5540607791e0a9ff135435f54fd8c1a48e2a7dc16b072953e63099238a9eb1954a7a54f78ec62032a7ac82b256953ce33791aea9e322dc18b54d58fde0d1ca6a54ef887a534aa76c46b24b553ae22f881529d3466c11854e7a46e1f92a72c7ef1da5538e0a48214a9c30e64a6fc42105ed537620e82f6a9b705c423e54d99d6217f476654d791b62662a6ac8dd1031534e2318486a9a319549d954cf8fde2052a66c34711a9532633594c8843310c432580df02a60862a65c3f701715326302868a925724ac4cc54c781de0892a62c87d10e9530e2d994c18b5e014c97454bf88c20f948cb54bd83021f9c1e754bb84fa0c7aa5cc655044952de23083ed090952d63699436a967078494e54b18dba52be023826ca95b4e7428881a501694e76288939ca95751341b583e0a953016c08c8082a94f073ca1a889501155296020944d23ca4b6aa51c04b02fa081c10e8640a9430494045549f8fca4da61a89368a93b2144045549b827a0d72a4cc033023e4984a3854978242022aa4ac6f300be4e349b5834708aa0c6445b88a8a9271bcc363879d0e354eee2c793baa9231bcc38e548f80964bdc0be91d1257d523635a87e4a917062c41943118d8e00cc379805b1096212490391a91266095c49d938d26d60d1c218830b0622235445682e6a91300c427d940ea90f0134136548586d20942a31c6e928c5520e368836f0106520644a8256a8ab0144a2a44c58da61312a3fc673047151f63e0835c87c711c41f152f780964bdaa3dc6e900aa502aa3cc077077e4c221c5c051071609a422292b0a8ef0144373838f04dd4d7e32f857326bd51d649385c6a8e7013c25a53b98a0e4ee2a38c6c7286d51be37480550975506e428941aa8db1bc427880330ba31b1c2e8546b859e109aa34c6b50d4a1f929b3c02f00b64d9aa33c29923d551962ea8507130d518e02a84b892b700bc37681210f1a17464ad80868b9f17442e78640a803500412b52ed90a24bb2a30c1d50115517e2d38834a8bb1b4ca07545b80aa50328d6c0532359503614e940ca8b31b6ca2052dd8df24b72a2bc56d122a2132a2ac2a70dba514e1c2826ea89b0daca2654518db21cc2a27c6d30951513636882569a8f0da46a353918da64e42468c351079d0f8646883e0a80350040aa544b8db6144c39b54498df2017c08d8313010e499413b54478e0a143439b54458e0e1cdaa21c0772819510628484b6a87f1c4c149543d80e602d2a1dc79d09d21c6aa1cc1e924811c5e38b84a8a86f00e416c8254a86b00fca19c36904ad4b3628c804705524b32a18c06907464daa483c91f120d50be373826ea85b0dbc6a75403a8062552a15c35108ce0f3a92ec33f24ba1c7aa14c62d0bc5509e36e8511284b1c1439b542382d6468aa10c1990281507e154804700e65032a0ed20712aa1c6aa0dc9590e3d1ffe2bc87fea83315e49bb54178c6a1a22a0ac0410da6503c1b4941391f220fc12b540f8b1a12aa2edc4f9281d17662ec85daa823019418286f326454ea638093a8a81f1b4c12a91e50955503638386dd28174c24149826f113e09b2a04c6e904dd2c665bd8af1030e2c62a03c8dd10255016374826c8c034d842e08600a41748d4363920aa807481c12b540190d222626abc3d707a20e8c6ab44c5808212ac12b8587098944863799120a7ff19dc41653fd8dfe01b418391b4894f00fc25353fb971a2e3c9fcc5ed17114fde3869202a247448c91d45a38b061f140a0459d8b4616729b0c06b26c14fd61f68480a7e7109c17793f18e8a4f4a9f7c46109054cce01d854126654fb634088d912814cce2b68913122247b49219332a7d7019c988830926514fa61a88390a7cf1c4414953e58bea2e329f1c2cb0d7d4f861928421059200ac0a093df8c6a18ec2a9410fa3c61c7a086c10f000e04329eec6390c7e153a975d2eb26214f6e1848774a7b316b425d53d7897a15429eac79d0e3d4f4e06282cea7a348ec2a093a08e2f478c38b53cf88ca121a8f8c6cb017a00ec16e80e323e212a29e6cc1d0bea3b4a9e5c46523ed4f2638086d70f3e1cca9d0d3a10ad9129e2c684a6a78f157c5c853c58ca6201a9e1c87d230d4f0620b8224a77f1b0c38b5121a6ba1e748904721a6ba1e748d48720a5c31bc426186c525c14ef60b08140a47700ec91d53bb8d9e12aa9dcc5a70971331642e810a976f2edc6b2818719894e8e9d1810aa76f1dfc2a85213860a484a9dac7030e6d4ece21d847ca763119411953af88d208ca9d6c35302814eae3bf8738a7531e8c39853a7854601cc05953a58e064cea9d1c85f106d4e8648a88f28e43254c38fc7210d261c7a9cfc66f046946b62d691aca73b01d44c0539b80924e3a9cccf7f0c81475623391d4a72f10841ea53958cea08d29c9c6a3096d4e462a084a8a6674ccc25452598dae1e7c39a5123a3c64e2a890d2592715))) (q (ReplayFast.packedGroup 6 0x82408f9497010e07040e5806107821c76aac817907123d621e0cf4123d63cd20bed6031dae3b9c0be86eb0dde1bcc77b8ee307824c04901829906023b64770811505b21e7492e417d80761b1410582070e3a4dfc4aa8edb23da481c25592db296a161c77a8ee1071201440be56038d8a082c10396070e3a4dfc4aa895923da481c42896031dae3b6c01d94b509564b6c77085871dea01441c7817cac0f581cb04c95527a9581e37986f1041608348f6920711da1e7438f895910a2580c76b8eeb1dc63b6ca5a82451dc20144b02c4970055580e0ea94a0ac031d0c93355ff892a125c29055fd841608242ea81b6abf71b143638fa300aa3de294fc20b041a1aec94f55f780c257ce0ea8088a62b082c10693149ad716346b555ed8dae57ae3cf8730abd3229448084c6947728ec7af55e78246150459d4a3b94763db2af2c05d0386020a772c0bd022a038a51dc419084a0bec51d95e91dbe3b940248f6505ba579a772ced70092011c77295e4a7434e8425455e99e02047c16e807f0832109417d854302662ceaaf3c5451b995796af48dcca3e312a44788086a37315148f84fcfa40e22f27d5c3bf25853e661df81b49f0b198c4434f2fa6a6021a789c309022a0cfa778c7070525155e24b85569dcb3b94af28f129dcb0b6416e8f849497292c18483051f35292e31f86390c6618f479083071e5d28ee20c842505f628ec7d58f0714963de416f95ec94973c1c7d58419084a0bec1058207041a090c9078fcf00563e8c24b85450d9600ec7d28a4b13e203544d78ef1155212a405588f91dca214caf54ef189c613947d482a91dc928ee20c842505f6082c20f820d2bce3bc418f95f30486483c7e7802b092e28ec7828ef91e163c3403291b909c6139478882a91dad28ee16e8f99147557ce20f8419084a0becaf3831f1de2082c10695f705ba57cc51d802b092a3e667cc85452bf33e441828f26abef3c1477c8f03060a0b6c51d55f39de20b7420c842505f63bc4af38a1d0d5618fc31c854f1f3257ccaf455f5892e153a7e7c20b041a3f3aaf6c5431f313f6e055872f0a3d3f3e13682430d5200aa7e0c45108ed3e66105820d1492292c0154ef18832109417d95e7041608347898f991fb600ac12186ab1f0a0b6450e95ed1f8257cc7e786ff1e26090c7c282d9143a081c4f280390d56292425b80d709ba268c92980ab1de157ce25b95ef8a16142415855ed8832109417d82431f0a3c4c16c854114913f6e20c842505f6579c78984951f823f6caf68f849fb73e6424b8fcf0dfe12547e0803b0d5209b4af78fdb05523bc408f84e524a557be7cc84971f9e01b437f84951f82138c36295ef1202130aaf7c6ff12b250eaaf3c20b041a09140158495092e1aa4af38f131f823f3c01d95ef1f0a09b414d829d1de23f6c08f84fd2be31bc492955ef892a3f04af6c2d90a82292aaf5c061010d579eaf3849505b6292caf4c5430a7e3c2aaf3c6a9092e1254af382dd0a86292aaf3c20b040e3c2c7868f030d9609b414c829b053a3c2476b8f11006a13f403087990de21c6c4aa895923da214425580890b0e07040e781771df528ee105820d147628e401555e585b63c0a917c657088648baaf1c71300f651ea135c38704d5578606f8216abbf09f41f782b4abbb17e45bf55db969a17e45a455d989924eda3a3c7470c81575e1238245063d575632494e2aba747840259576aba306a40d7802aab9f1984101864911b157362f285e90af21882ae5c38f2b2957261648324ab8f1d7c3ac86beab8b1f6c3f086beab8711a433981b1046d570635786a30fc956fe8f0865b089211f402584bb25121d7c40755bd8c9256aaaddc469033a08caadcc673033e08d2adbc673033e08daadac469035a08caad9c6492b5656c68f48680ab5f18ec31b85e2910f08c4175c8870d010b96175840505c956163049584a547263c9519564a6f319c49bc8556ab5b15e433884c90c0e4aec2f092bd8fce060495e55ab886a035410b55a988ca20b2ad3c6af0d621acc3f292870055569613e8322ab47135c2a855a1819a04baacfc091026156762e7854eab37112440555998ae617c42ca55498cb65522abbc65b2aed5636216832b2b19565e0538132ab2b1b9c13855938cb646eaac8c27f055918a61f7828305590c9e31485350b250c8e193841d0645558e2209562ab1f1dfc192558d85760b9a3e1c5850f860f42ac5c27d07a1562691b8584ab0f38ec1ec8e68ab0b059c2d8558384fa56069c48320aaff206c95a557d834607f2abdc655237555e64ca8814aaef112423e55418ca65502abac711052155ce2c08140aae3118c8ec556f887a2032ab6c32f05761d3c06f82e6aad7194c95a5569a65a1542ab3c76f2acb117c3348816aac7059410f55618dc609b2aafc46323ad557636f948da91a1d9a971c6af25c5556e32a9238aab30efc03b9200aaaf194c41492b4aaab223c45c55538caa4ad2a64c6512991554621d8484aa9f209c05c554d8dce1b8c407554b85760cbc173554988922032aa3c449044555163bf8552aa8719ac3465541904a4ad2a9fc531019554f613987e707a154ee14492a08eb71d843ad86beaa73026c099553788a620529fac46127e954d649585caaa670fac240550b888a03bc10f815702c6023c053927b2a1554462239510aa5b03b4a96553184b6) (q (ReplayFast.packedGroup 6 0x125c1a14a4581a63b5c08f870514761b5c24b820b0c6618f41068a450e861e7c6a08243241e00ac774805106861d9c2a08edb0a1a097477685b11ad5350651d811f148a1e7c3a186d7084a1064523c2f50ecd29160698ee31dae047c7af84250416106420f820d06423bcc1838795148a483c28482f51dc20b646c24a459dae3ba42a08d411c021cbc70640d39ebe049408f8a3b0dae125c212820b083208340698f0500be291c7758f19010e21248d492dd148a3c52775ca4701a63c1402f8f5f024a082c106920f1dde3bac78a808724ca4b72523c0d31e0a3d7c092811f0416083427b85011e163c3c9078eef25e64b147758f151df63bf40e1873481a7034c24b811f0e0a291a777c11f1dde28ea523c4dd0c7e18e41a185528e6b017c9a692dc868728ec36b84250416106410687430f3e1d9c39a82f504ba090c01540d39ebe049408f8a3b0dae125c212820b083208340698343148b1d0c3cf876705ea090c015825d27910d0e0178705092e082c1068343048600ac0288a4500be021c4258849109a47b48d4891525ba3f0c7a385412776129c7ee8fd70a1a51443c3856c948b0d0c106820b092e090c0158051005e3e6c7c88f3b0f2a1504a2b808b2bca07447a692c51f290d0e01783431f223ddca5a91e527210d0e017805f010e212c424920723524b747c394b51f85034e7af8125023e1c1424b8a3b084a082c20c820d241e142417a8eef01a6017c02e8f9b1eee3d343ca82d90bba37047cf87a510223e82069c20d0416483c01786d7010e213445f891501a63e6c7bb879505b215bc1a18dc10f4a20847d040d3805e021c4268915109246a44259207041a082c9078207047a4b747c382d904a2291c5228c550056014c7a38731028a1e1c41980d30ad93bbe3cf9302823f05f47af8425041610641068f111dde3e5c08f8f431f7e483c17a8f8305620b640968b1e9e87017c08f802f0a8213dc043884b109247b48d484a90d2624e47964f2f82522c82794c20b040e01441c281f102e93c6601780351e153c0e3838f0296a72d4c78b8b37065e2dca78bc32b06662d025a9cb3116a60ce45a34f138dee494a781c2a10e65216642c80e29dd700cc0178f029db30144ae5471d817a4caa0beca3b0e3a1d0c0be84dd1ebe10941058419084618f41068b8b092a1b8490782f51db23b5c77082d909d213fc0918eeb1dda1c2c9bd812d0ba6268c35f84b30fb21f2276cc50302f91c760be820b041a1c749078b8b8a0613d4774471d82fa3d7c2818ed71de63b843c782d928e2225c45f8f131db105f67a18f5f1dbe05f451d8201024a3ca4787879d1e5e3c5c25e8f030d8e00cc78c884b109a21448f6891512b21c6c37686ef1e2a1c742e9937b0a0e3c2c2b7856d025a12ac322853526be2e2a794cf5f1dbe3ca47a5879d26fd3d2e106820b1e5228ec37182431dbe3d7c0928f43092e00ac7a587430ece09743ce94969e9708341058f29241e3d7c7a1817d0e2a1e747a58fbd0a4a15047524f4b9ebe3b7c0928f290f3a08341058243092e00ac028920f04963d0c51d820727a23cfc7e193eb0dda1c6c3618fc52632212c8f68f4b27aa51b4a4bc133165951b6371826104ba1d9c35a86ad0fca185430484daa7ab2efc6058ba704ba037c5e74f4b8382070c7a55319805e525caf281c123d757f47a84f299ebe3b7c092817d26323ca47ad93d528d93d0e7af8edf02fa28ec3c3812523d600bc7a1937f2be23ca631f86390c6618f49cc949900b63ca2b01cfbb1f323df29bfc02f024a1c54105820d241e147c9bf95f11f754dfe121820b040e083491d8541224623e45548d6319321bc4429802b04c2525c0288e3702923d027a1cedf14763d7c0be91eb0e2a082c10386330c7a083424b937f28da3e04121920f00563ef42928051247615042d88f4311f23264751814b10a6525aa36d49900b63caa9bfca3b1ebe3b7c0be937f23d54fae017895512b247b442894972bca07047a5d5fd1e954dfe3c3812528364dfa7a5c20b041a3d2c907923b1ea14dfe017949726ce021c0e0805d26fd4f56a3894991136016c02e8851292e07049bfd5fd1e3547ae09287871e1e3cbc78b8f0300663c6442889590f0e1c7a78cd4a1010e070402e8f189e2f3cbc24b820b041a090c371920f00563c2c01680511df63c5ca5095e503823c66afe8efc9e2f212c42891ed12b24eec9ac938b1e2e3c5437786f30e863c6478287bd24cd3cbe105820d1e1a47ac3788061241e3c2c01a8f2f27154c6601795f0a3d73c0c7868f9980c251b27acc0871e6b01847b34ef58c7e18e42a648ed817a04549f543c180ce4caa0becf5f041608340be83c11dae3ba490788ed1dc10f067b28f5f0416081c106920f07823c0c363803327aa25544ac920710a2095ca50835f0382072c0e88efd1df63b9e02992b0878323b408f820d0416483c1e0802f04160824a4b8087038207540e5805f1ef63d2c7cc8f7691db51c490396088e3b3c647c5949900b63cca0becf5f02fa0f06428895927a905f60be9603078247b4b0443c1806a1b1424e88ed09564b6c2c38f611dce047ca4b808703820f0402f82071f3a4c6479d43c19dce047c0438061292e072c0e0820b041a09141e082990e3a3d0402b96048e3b081c104871c9dcf081c77d8f17071205e40e081e30112017477e43c1840e) (ReplayFast.packedGroup 6 0x3cd447e93651ecd3cbe026804b009e081c10480f902223cbc42580870116018402f805d03823eec7a08f7f1f263d4c36294a71f563eda797cf6d240e3cbc79f96031efa1e1c36382570ece0dbc36f8fc49e5f481c8f68f6d0d8a12ac2c395f11e823dfc9dd82571fa20d7c0a686df01161f943b388510f7a1e1c4ac8fd30dde4e2a796cf6d040e08347d280610de23cb47888087109621448f6920712b23cbc07d804f009657ec7d18f3d0e364eec3c38faf10023f32797cf6d05a20bcc4998f789e23081c1068f109e5b0184103820d02223cb401680f49e5b0444103820d01ea04443788207009a3de407c82d1126649142614f2985a203ea78fc207041a3c1c78f4f11805a00cc7bc8f0785e603ea6f5c6ff127104269ee80a500fe01ec08482b1025a37aa49bcf971f364d647c8410980fe029403d8f2f056a01e402c883f126e3c1c08485031e5904262818f111eae3e5c76b802f017a14040848fd510923ca4af28f449e0f01e403d80591e0e3c447ab8f2d1f2e3b5c7c14f078c7e18e42a9801f1eda1d0c37180210e161afc03c807b00b21e747838f211e363be4379802f010e212442891a912b24b3c38d8f330d861ef47984f0780f63c1c42491a926ba3d72783d3671e0124de20f80a5084a01ec18f8079003e3db47c78f231f523c1c7a786f3005e140ca2493671f5a212c42488510e861c2c8f691a912b248ec9678fa31f6624dc7d786c30e361e1c3c24f2f814a20fc03f8f2f24aa3ea2797c0a500f620fc03f8f2f1dae495628184cd025a2c92797c41f014a109403d831f107e01fc7974fdd809a3f72516c6d71459002e0058190a47f012c095523d834a07e2909c1e1015d3f7637182f304d93f3e00880430149038e105820d01c53f3620c86330ece1b7c4054fbf8416083435b86b900550c6e4789362845b08ac116831a9f431b441b794009f0700bc9b380bd021221227aac30503920e8ca54926504e93d2e2128419040e083407a80f9009a0bda7a1c04b01e53c56105820d048a01ec0154a1f8da601049308254847b082c1068a1e821308f442d91a904ee09d4084869b031620ba2e8c5030de61742787c30516953c3633482309e170b7c6994efb8d821c6a77bcb8f1de720845ba4eefa33e11da776c07b287d3bae471847291cf22c44734ee9a3162c3a771c5f7030e3d52770c4e924a93b7631f8639247d37ae41f8b2e96670c145904ae9a8e2291e7e7833e929f4d4c4a74a3b860e495c96e494589de251241fcf5f1e02045478e471d80821b4c51d94b481c71aa4355802a81a7019490940a581a6038c1228edd1ebe10941058419040e108c1068f0102461c74151829f05360bd441f84970056011404e80a501420e4459c8deb09ea291c79f8afb15d205245994deb9f7e3e0c16c95e6907f20fc7df8f831f9a150401d82d90da6095426f8a3ba3ca12a241fc63f0c7218cc31e879d1bd628ec91d912311f21bc441f9471273128ee7dd8f7d0de251c4363941c8e3b034c07182451dba28ec770871d1bd713a427a8fba8e3b3b8451d80e3023e1c3414983011ebe3c0409180d3048a3b746f58fbb1e4e1bc4033871c9bd7083410580e3048a37ac0158f5f1e02048c2a0812f135d37ae7af8a3b0f3a038c06982451dba3c0409184250832011c17a93d11bd53b867af8a3b01c6034c1228edd023e1c341498f01024610941058419041a125c015804705ea3b846f5923b11f220fca388f5a9bd7011c1038a471bd634c2770c79d09ea1dfc5238d38947728ec07180d3048a3b7408f93c91ebe3c04212820b083208347df854127ba125c015804705ea3e0c16c8dcc9c0357d40154d6b88de0ffa523cd6b1e15001e2a08006945b1e9439940e38832109451682f501a63d7c51d8e01148e292c99b8d4105b23b5ca38889b11ee038c91d95f881c7048c37080491dba268c07180ab096d3b5e79683051f2d35067bb83051e3d291e700841f084a0c7c20c8a2d05ea081c5238a3913ce037c52f4a479ebe3804091841f084a0c7c6a08419145a0bd40698a3b0416083476e8ed7148e00ac7708ee305b23df427a8f829dc72cc404e8d289dc318fc31c8eda9dbb082c1068495009200aa76bcf5f1c02048c20f8425063e350420c8a2d05ea034c1058207041a291c76b802a9db74cdc2a94ed79bd62ce404e8d3e9c0310946a08419145a0bd40698f5f147618fc1058639041a3c347828ef9092e154c76b802b00923c2c700933722423c4276bc41f084a0c7c7af8f051df20474182812f13493806785933709ea3c4259ccb77160a037c59c4deb814a027c57c8b2701be2c7a6b5c2d91ef9350631f84bd24e128b6106820b0486034c023802b148e3d7c780820d0416090c023802b241e3d94091854109be26bc55480ab1459291e24b8f66943f090c023802a81c7082c1068a1d143e00aa069c0d327b9001e26f803b0ada4ccc489800710ae038a522c6d70f3e48f20bec7070e65034e0be8f6b01a628ec21284190dae047c3a1879f27920a74523434385424f2217fc50109ee3ef208fc63f0c72154a069cf5f084a082c20f820d023e034c76b8ee3024629141a183211de60c1c37c87951a82483c770803905b20cfc45e88bb240e258c17f82549a833b8c76b841f08463ba427985411dda48649628ef707aa3b741d58dea8687291426e811f0e0a)))) (q (q (ReplayFast.packedGroup 6 0x3d72211cfcf0c7e082c31c820d0156380420f82452bae28847ae8f1d060a3d7a11ec4250c72107c31e820900ea024c03980710122023c18f85e11a7e2edc21140999f9e026493f80a4813308f47e781090c7218f403a80730132025c03885e111a649fc41f48d3883e109418f820916422b9c5888b29030e108e4a38f4e847b042431c863d047a029441f807500e2178421188d31f523e947a78fa711f217045bd48d3821208f4052883f083e01cc212831f11a6108c03a86390c7a01c42f082091dae23e44a38b25012a2c624a3cf4d060a3c6a47cc4e909fe3f2a469c0750c7218f403885e104122d245908b4f162a02547718aea884708f40528f6d148a01d477a43438da60d0a11ecfcf24fd080636980410401042608493dd00ea143c24b8fcf1e2a0834105802b047a02947b688a7262a136c2ea91bf0846107c1ea88d30c7e18e42a98a451ed5234e7e787150e423d9410488d3014e13d45048a83139e06147a448d389ea28a2390c0b1016607cc15742ff80da0bfa1a1c041068509d6036894684034eec1b794128213008476f405980821b4c12a40219eda042401084dd148a3bd401084dd1eda042438286d72bd6047a010d3dd092e080478a8f11083e125c1008f15084a0c7c7af8125041a082c02c802b04864a7c01081091eda4c4c390879f04ea3c9c7c88f7d060a00cc52e8087099221248d4938325e21bf47e342758402125c78a81091eda090c4698035010e21248d487051ebe1b5c103820d01f60b443988a1f0992350413b82750dfa0e743fe8f8a91a7081c10688d31eed016601081091eda4c4c24b82011e2a3d7c103820d00b223e4783872091f31c1436b879f099a1cc2390c1250e42081c1068f871f86234e7948a1e8e43081c10687951e5228ec7bb8a1f1f2100867b681090c7e18e49ee802124d23b6a010c2011ebe029441f805900423db408486d700fe109420f8f1500f2510418f812d1e32021c4258a4b0e423c1477e8ef91eaa3c22390c423083e0f2c10487211f223d34790848d0a8202f44d68b1b29162d8a390c8f90e423d444698f1a94973db415393c9023d23e67da8f2511a715047874721883e108c1eb83a31eaa0f2c793854116c51a1e14e8fdc8ba3008493a43438952479412a42019ebe08049ee42ff8dfe46d2100c011014a013c0848f6d084a107c382820104e60bfc90c92c50a1a57b4190834309ee3d921a1c423083e09cc1ea8a4b1ee63d241d58de885ff017c382804d0096013c0168017002200647b686d705fe0d0c2e88f39024a021c50f884905a246a496e93371e8d174602782ff00be01340168f6d0d0e212c42491ed23524b7409285d129123e047eb8a1f05a24cda2e8c04d1eda1a4c36982771f0e0c042e84687824a021a2e8c74307c71e7c3c2434385fe017c7b68f3f1efa3ef42e8812526c61cd4a4188491f863f148d487430d7e1ef47e386fd12723c9a100c1251eda042400880a5009a08047ae8721009e00b447c834315fe0744045884b109e47b490388d307c63ed4a2e8f7a87c70044052804f0096013431e86330b6200b47b683e31efa16349dd8f891002106431c841f0c66120c3438f8d08e219fc74943e39eda0da449b944d1f8a20041f18fc895ff3ef47c08fb912771b4ca5349378da650d2499c93315da052c57f493382a6053457143439eda109420f82a106860c9477648f9802202940258f368e431c1431f86390a1a57b42a9420189ee0802377c2a1288d080600880a50096013c79f8f910ba2049410045d183a217447de420180220294026804f1efa012c79f810909ba00b417f89810b761c1490c92c51f8e3d4402e95e5026a520c4248fc510da4b240c882a1074e3ed2084c07f1eda042410084dd114e2e2c7b545d18382070c8f543c984860134015420184023daa188c119010d080679681090e4224ec1008f5f0f3a013c188804d0096125c7b683c91efa3cfc79386c700b6021c4258851240e256412b871b06de1bbc3768fc51f8e17447e143c98f3a0c44026804b092e01fc7b68207079204c407c82d111f2212c428920712b224cc9ac938b1e721bbc9dd893691f3021c02d8f1c8793082447c91ed10a62554043808b2716016c02e81c10dde3c6c79983c9258524de7c38f8b1f1217463a187bd0dbe499a100c2010623049408d8f228403042449d804b00221c847968201010e022c02f805d03823cec7a695fd03a23e52100c10912760134025804f002e1c8479680cd10a2256478f831100be0802188c85112b2212c8f684971eda3e3c7c889371e761e743a1870b27764e2c7ce86ef0dbe3e7c3de86be84031b1c425920704ae24cc218885112b221248d48201292617449c6878d05760c44a4a4f1f9efa3de47bb86c50f3a1bcc38d493b9e5a125c78a87210212081c10680fb24fe0b44088893b1266226c42880871e23017c7ae493ba4fe04447b6820d040e03ec17984971e2a3de47bb805f010e21248d4893b1e3d1c86796849702123db4103820d005a00cc7888f1501f60bcc7bb87211e3d3cb6084807f1eda3bd43a18f2d1e5e00b401a80330062081c10680fb05e63df479c86e1114e12ec2d385229e5f3cbc0928f3110963d62798c1251eda18fc10386390c6618f4106920701f60b4417989332be24e62797cf6d0e863cbc02682d11e62481c4998f5a9e63) (q (ReplayFast.packedGroup 6 0x52ce22683dd08ed52c61fe90dea8872ef41ee8d58a31710841cc4757ab261d5c967918aa80b1f9c78c518b99721d5c08880f9231640529f5c42f085a316a3abc75707ea35f23abc757067a501493a8d7b196e1d2c21780211d7e227c57f8e7d10f621f44719495131e114c78484771d9e3bf49c08d228eaf1d5c1eb845328391d5ea02949527d605ac2298143288611e4471887d0ead501608894051af9529e9b882108eaf32e4765864d04291d563ab86950ea9525e41690dea7d7110c6be825b0722524c9f59495903e3b529f5c45327d632e2a49c7631691507665c8ec1085e5072a45c671130d521631f8748a90705ac1cb547b8fce1da440c4f9f887e3e7c1c8546d84b60be2a32c3e92479517640795c528af0b2c92a544f9e0e5126473958ca88710bc65c5441a5422bfa8e2c04f01e5200e40191c52b8950fe8e2817ea877035480a543584c20e42a0ed37115fd504e7828ecaa81f3f3c81a53eb885e4faaa02c44304b61d8c9428b4902d20e429f5c47911c621f49f55401885e2bfa9f5ccb915fe3b029f1c1eb046d4f6616484269f673ecc4cd53d5899215429e8d32d0bc94eee0d184d10bc94ee678c939ba33608ba9cccf19297a08ba9c8c87d066e4e1a9c6c24b072d4e1e4718478a70709249225205a40a55929c0c19f1e6d4dfe16384269fa719a47e9535f83364e1a9a6c55d1d814cce1988e20a657116c11851bd84160d4c8de53198c1e07f298ac26502d20e5a7d7c10308b63eba989c8b111013ea631b8fa8a5ef167c1ca52f180ee0a4a970c15d02da00aa967c3371bb93e5e3978f96a54f39fc1ee8c1aa543473423c529f833a3cda949d19f08f13ed63978fb4a4ff11049495279a33e08c293ac331067a387a7dfc70d048a0ecc35f82c7084e0bf40258fbe982b108420b842523d52ec660a818f176149c62108417072549a60ac802a97df2fbc73b818719f949861aa87c8a4af0e4c1ca805104d921e643c88e8a4ab14bc3a4524586a600aa918c6ed1f0548967ee8398a44709fc1915219866e34da8f7c63b0a9947ae8e893e3084d4796228844d19f946d619883371b193f5e2278fd68763060413983b0a31f012c07b5123a39a11ea890d231202a045c81a4fd7889a37c27eac355084d3f4e08182309fa332ac57f8eb49f9f38840818d248ffb1a9c35187fc9f9b0d541cc4fcb9f3e0e627e4c42723a20b1c35f45578932155a1bcc43f06f13f1e777922c9f8b467c2394fc3809e12ea7dec073051d3eee19e83371bb53ee613282f886f30bdc1bc84269af710fc198833d1af6387c12d8f8e9f6f05c41134d7b867a35ea7dac27d015a0ad27d9c84508ed3ebe33382309f5b11a42134fab84b62d241c84fa9858e1d2279fc4411e7d3e9e0c78667045d3e9621f825b16920e627d1c263056d3e7e21082fc9f3b1ddc3bd86be9f37110423e4f97815a3e5612d82b69f2719c42a94f91887e099c7c7c2c305ed1de63bc877d0d7d3b7676e950a92b7140c4ad4f5589be4cca469c29b11a53bee02f8f549dc3047477046278de63bea193c627064d3e3602f95f29f1713bcafb45db8082176a7c4c6f128753e1e14e94429f0713d48914f8189ea44827bfc4e325c13df637284b29ef71174a974b7b8cbe2dea11ec6d104793c5e1988f168c5302543144f798af256127bbc0312bc93db633494ea9ecf10cca714f65887e54127acc03d29093d5e01c93909ea700fca074f5180ca4bc246bc49311ad15de2498576869f09041a742c1847e0b0241cc23f107114b6248852c9183124446048ab892222aa7a7c4351e493c663348f189e1311647844f4d8082513a135c6e704d53d2601f93ba9e8f078caac4f4580e252ca7a0c445298d3cfe32c94da9e7b014c9dc4f3b80f251923c5c46524b51bde3c586f706121cf43ba4f398876088a79bc6751df110263718408948b0e0c5224a098dca282278ac4971e293cd602a94049e67196cacd4f31855252c2797c5172735261e03d89869e5b01549534f2988be46744c78f289e571194adb4f298cd23c6411787e70302178a793c28123bd3c9632795e09e47193c9b895e09e43193c23b91cd2bc13c7e11295d301ed3c6e0b782269e33117c40a4f11888605ac3f183949e1f09f49504f098cca533a783c42d066e11ca782c64d2b553bf6334919d131e08bc1d3881495ff193c57f4ef988d608da77ac8211dc719843404edf888a463a76ec0ef2ac53b6e0c291849daf197c32486809c0348941174de9883a104c17b4d418882088a69fc667030e08ba5dbc82723dd2e2e340922310292dee2f691c2969f119ca5d4b498842105412d82f6963310fca6f839295ff035c10b4a83889a0cac15d847308220e7c18a4409809a0bcc13843b38dbe58021d8c3b308120ec2525c04b043649e497b4a45827a51f2514d1ed240e1312504c05327b1273e288939a928f010436984aa91f301c409d81e10375234e039871128f5108e0c381891a010f26105820d0791107e2e987fa847b0dbc12b410987562a2a04cd38104ed00860108edf1eda042404c8edd09ba3f3c31f820b0c7218cc10680a5114e1a2411e84971e2a00ac2a98f65083e109418f84f509e63f547d38f2b1f2a1e7c1828a610aca298a11ecf651ed213847b3409981323f3c084863f041618e4106823d084638047af8f1d083e0914aeb8a5d060a) (ReplayFast.packedGroup 6 0x40527f3cfe72c97049cb24c3f11af94a6608880f89f4b3e947995275a53237727f3c12724ea0ff23abc1270eae0fd46af4d379a6e0fc48da4fe19fc2046c7f35647a892555294cc0d52531503e39787aea4eb049c1f99618870715e42db85b30c0e229a093c383024e196c2208207181255dc8f095d302ba49d41a884692b86474421393f1018a203c16787db0d6e1ab401587f7035a0f3a93ac1272b26503c60491b524ea3a7aafdd5fb0aa157962c08640a81f4f2c1c1cc09070646d4a075555885a11e21c1c3831812209c71095e51bba0aec22e95551a4949fe3f1927eac8b1b8c1c956439116590643b81daac7f1f2c0a19598a9ff154c2a8852f29fd58ce33287ef1e1217c42b981892a69585e999948707214e66334845f233a263c9cc533387221b9c1ca4383981202e48da9633266602e4b198757024e3cccaa48c09236a110410396172aee47841c193f1084e11a493a563b8fce17a2b0bc127088202e4b1987571e661f6caa4865b1812081c088957723c2574c78f8ed907064fc400d8025004e109cae3846d1afa04441429616ac6702e474f55fb80f206eaa71c46929c53eb61a88faca36b46d4b1f8dfaaaab040cb1995551fa550760a19576a71b199c2f895fa9fa3223c20848ad87261b8c92b48a9911621dc0eb48638ed21eb2093ccb90886049c60482032c7638847e8881b2c7e507421a80d5057622b49c683452c82203c3a582e71162218c22788a8ac830aec21a82030c864634431563f86620cb46db563d88a611e2b1dc2030886049c604954f1c425794a0e843501aa0aec456938d068a117446a4fd19c42110c093922f10121d2ca0e843501aa0cb415d8fd12c734c4c173563784e60f327e7c1b12bf122b621a887b115a08447e782e0a71b10d41c983950496050c9c6541385760b829c6d49304213f3e0a1938c953b19cc11b4863868a0d4446a84551cb9049e0938cb8869b03e480a4319a92a3a7a093c7e328260d7c710941d2c320c6406a843504063b2c0938f04863338841968e9f089e3f3c4c48435254e3c8c760412788ba0aec196887b110221f442188b311aa218c45888e306320c54120812705ce0b843b9877100be1b340198257112646a49b5834d15062a744a556358a7e3d32b19ced52c631174b14c76f063158762328238ac373bb42a8550b88ca465aa09c4372a16507471087e308ba349465c8fd3111221f4a094fd1886a3c147e8561390862662af2c335065a376aa49d31305c150766048ddc9af70aec4414d379a860cb469b4c09887e302432d8d7b101e1d8c7999613105949d695390be9af730247d2843f1afa096c6bd8f8f10021d8c6048207113e584c74f8757254e57926bdcd7b2c26587493a882d266752548684d7b8fc21f8c6048d7d0ec651b407884bb1afa096c3b1878705a20d7c6bd90c9213e43043668253112e257c29f87549af74ccc6048d7b1f4b0e24abb4d7b8ec65072604ccb91f4a1d8cb09962b29263e946be843f0586096c17a961d0ec635ecb0d8c0910fa238cb1483d71daa0cf4a4a847aac53096c7b2839706a658a2a49cfa50ec6584ca49962b905a48baa49d61d1f4a1d8c93a842f1af6586c6be8c0910fa238ca498f6506a258aab14c04b02ed3e960888d7d1af6096c21f8fa52c5251b2af2d49521bd35ee6bd87632c59524e1f3962a9af735f412d843f1f1e35eaa0ec43f1afa096c17b841d2bc935ee6be961d29260f5c1f38fd72c6235eca0e5631ac3a35f4a4983e71fae0f5c3f087db0fc60444b0d825b087e51b417b9285048e0b1c00c80432b8a1c9415892670f52206c65c842f181258be8e68476a92704446be94932c5b3b542b18ec0ac574a9c7eb8472a927096c21f949328da0e44b14c04b250938062b986671c015316a6281deac431934b104c09885e30243268fd0ac4f196cabb8389101d58960cd9394981310bc7e8821515fe052c6045443a886357ab11c64d085e58860a58214ac3f1e0c984831eac3b584c74f561bac2658663ab8e9eaa770684a9d438188420e0417b5613887e35f41f896130901585e15782ad0e4e02c2b0ac5d12405584e1f8843f08361074a8480b8a9bb209c3b194dd09050de621f837905ee18cc1c3880ea6ab10fc32d8f332a920e241be9355044d584625d946f009e0bd2a97c43f04ca54ba242c4650909583e3868784ac17582c692560d887e1f843b28808ac1719a422f8351079a57e49dcc7e703024ee2b03c63701d2032ab02c77f0645580e2658550abfb1d6c92a86beabf715cc700539b88be19a49cd9564abf30d441e555f781ea0bd2afac43f02da03c410f500ba15a40d418990ca9fcf3f9c090900a9fc33f9c08b8fe0abe71c9435f430b873e0c2aaf8c4c90ce21532af5c42105e9579621f84811d3d578602180b0ab97264c784559b875642baac2c66708be3c240c7939aa80f116c8cd430b88aa0e941859406aab310fc132816d072154be02182f4aa431f9c40c550b88ca1202a82c325063e1c34813c07326113fee8138ffb02264132948c2b7055e01cc94853f780e64fdaa75c1430731466e3b78fd323365592a71c1ad2a41537e3328f7a9f230b0ca6d47618ec23e42a6dc46b2b1d470e2f891c2a69b4d3475754cf9d5e17f47654fb78cb23edaa5ad51b2969531e334922ca97b01dc9bc54bba5ce1782a5ad1f50aa1))) (q (ReplayFast.packedGroup 6 0x22d440c822f07560c5ab7fc87b1ecd5bf61a396ccadf7068414483d0a87f081ca1f56f982ce089a5f7c2230fc92ec65d88beea87f196ca1f4f798cb23de2b7bc089112a095268ec65904492ec668e8bb0adeb03c40b1821eade7011c05756f18296391ab77c2af055a02b439847c587ea098405082ac86bb1f141ae544f88ae513ab76c203040a30cab45c1972d1523ae4758f08a9ab0aeca6a56eb83025ba63f387692dcf56bc7c94f1b8cb211140788f1aadcb11748cd8d24ad97089ca3b82f4ac971164b254fd388ba3f4a655c14919554b5e33992d6acf3119cb3c548d8dbe5232454c4590cd20614454822ea91b5b2ca4656e38d6a1d9a894c31322515b869418d24ad3b5a7472956df88560dcaaf9c81f2be55b763388f2890271be437e8812a83b50741b956db89ae01f2b6cc409056d5b5eae48f1eadab0a04b4456d38cb21ffab12d62500555b460a69598ad9f0fdcaa756cd857610c442356cb8ffe14bc3b356c987b60dcab63c013004605ea9e7d5772ba605ea9dcc449279d3c3e233827d08be19a478793b9079958de444888d108e22dc1a2963706295b162238426abe70cf486854cd8e5657ca1d7c3db075d115622a94ccad8711541a38882aa3b10cc0a4951d1ecd5b0602581748f8f1f1c2c0835cad7f1d8c6048808ad433a7cb508e7eacbf117cb2f56bd86b20f32b5dc27d08ce49429c2c62d27095ae613e846723bd3ece2298fb2ad6f160c3e456b586b6109ab59c023002a03d2902c98f240915ee2bd8782aa671184a99564b8cca592aa20c42f28815ac626485229957053465556afa39a5982b56c3df2c5e3d9ab55c243048a0abab54c04301e9476623291d8ad4f062494656a588ca5a8e21c8486acfb59f447056a187b2394ab4cc18703b54a9e4c796992ac9465e95383f9232d5a7e39787b0ad130abcb4482b4ad3b3a7c1ef8c1aad3706043f3876923a95a663b48328aa971ef43fc43b19e6e0ec4b02531388c20fac2414f25aa964c4c79256978f7a57043fc569588ca2edab49c34711063c92b48c27d23a9560622f866908c609f41f596912b02223c40d89990906105420b83cd28f60c82ac0c46704fa0facb48888f13323c64ab287e70ed25602b48c3eb08be19a411781812d1f2d3c2108f0ead1b1dfcad25641ac8221fab45c3571e1d535622a876f0cca5352b44c0472b295a1e139831685c3103c1b082e0a51b11643f7928d1e115a161698410ad070f6c73f568185120c7ab3fc357084d59f68ce8f0cacf3263c9cc842124094b660d2867125b15986219864d02a60852b27c44d08ed3e9e22b8fa6ac9b21f410a540980aa5022a8ec87f118e0dc2a27c18f0cce0ebca8e822ea85f231c4454d5f8572235269bc015003a02ba604c2fb05ee2fe6026942e837b009400b80f4824f04446048127088606f41a8846717f2081c32d967897f304440de8d371812357c1f28bf92c9d34de6048d5f024e06f4a5f8bf908ce0d4408884431a6e59327a1c49b092a16ba69bd27501e634dc1068f42a4eb013402583909abf049c0de8c0927b249d41f38d5f289d582e7f9811b207949d609381bd24ea206c2338d7d04fa4a0cb055275824e4f640de8c09022203e493a966107ce357c80a56619812049c93a811101f240949ec9661202a11c474f41bd824e4a0c0de5197905a59f25e6ce7f0fa31fbc76841bd8fa2465c0de91e1181249d480a8bcd259e36dc6828c931cba3a3494cd4c725f23d3a0ded19725321f44b3181bd105a3e94b3ec31921bd06f63e891972cc64a640de81271812510cabb865b088642fc7d28389101e1e841919035053e592608d8feaa8874b3c74f41bda32e1f44604944307fa04440de8fed023640da8cbd649232d59ee2318443090d59e6213961985923c7a9ecc463176d465e09387d788c6465a3e8d3d92c311a5e3eb86970fa14f66aaf81269e874f647a142e3885a0b8ab3bc42d05cd59d60088176ace7110c456880eace303f4b29561788860064ae2839500a20e4a7a1cf432c2d15ee2bd86409fa33f44a63566f8036004407b4d379a6e03cc10684269dfb116477e887aacdb19a422f822eacd7110c3f18657101d59a622f8efc9e1b117c78656678e46132c28f5665aca6011c1c854cfa99e306ab31d2a71d3d49069619240acc3044407c9275202d597e23b919f298d59762268472a97703dc113521989923eee33894ba97f33eec6db833b1d392f365fc83371799357e90c8d5e9a3b06240c28d1cacb71da41915569aad20c8a7d9cfb3102d5966164953eacaf14bc3ff5655aa3a0eb2b29c391266609b2b28c2810645592e3f788188f071e043c186beac3f263cb0f87692ac9587e22b8205233a263c1d488d505720c92a1ac1ad034e00aa9f8cf370eae01dc18f43a988b219a478c83a9045d34de21082c901e6012ca1a4757ac3e0c92093cc09024e0f5c69b875706a20f947af84432c96196cabb91e1071203349f8564b9812049c69b944fa53259329f8c80f0e964fc4213844b1d3e3884a278ddcab7f18c47f3c5311e3d1d5e0938c091a6e1d5c8f0964c8eaf049c6048d370eae046c81a4757824e3f9cb2587572ca220b43c38c091a6e3fac14f82a50556010c856909f218e1bcc94c8f3f2aee0574adf90c109ea4e2c5148954a533302494c56519812049c69b81111f4a593e07c964da4ea) (q (ReplayFast.packedGroup 6 0x1c1458fc4432f79268659c950b13412be67f18ffa934326843bb877b0efe19d440d95891a5e196c07c8fe115f22c845918b1f164e1174b845589888608244078a33100551e67f08b2ea4ab110c24d80292b11268659c86750aa615443d586310a5e542c38286750412110cbdb880f0fc2200c39b824709921434a6d8acd1a5e3fec4d04b398cee4a2c59c83f524aa5eecb8c5255a51619d459c83f50cee110c92a87770ef64a0c10480f92bb65d1c96889bb11f65ef259cc6752c3a49543bd87a325164a0c69797bf272a2ce4a3c94632f655efe33a961d250608e49ca846928f20ff40f585251e6a5eca92ad28b01f219d411c841d24aa110c10485530aa21eacba386310e0a26ecbdec803101d5eee31095b90c315ee6011801501ed5ede2a985510a5e14c4382978d01ed5ed6a378b18af4b090cbd2518b887e462abc2c495087e51bc17b9285083a014cbc257898cb6203abc0c6150a45126ebc0865b09365e22bd9c0f905623c2abc1d78316393ede2208fb6aeef5ddc5bf53bd8afa4ef2bd8c6490c8e2c1a7d6c2091f593c8621a8f20af5f1d8cb3557ada5c211f2bd5d7172ef15ea621f8265262a0e041c857a7885e085abd2c24705ed5e8e3608752af435c5c5bc57338c8e191474449b199865ccc58849ab935617e44d846279fe643ec2818626af3f438c7f990fd09ee14fc5bb57238e96008258ad72b162a5c8aa10c5812841314ebcf8c5306623132bcfc337065a3182ba0c6470c8a2e0259cc0f92e8e40548608feb09ee2ce26b1d7411ac62c92bced209096620d437283969fc704940918fe2ae3303e4b8c974716f15c66bb980f90f4a5c64af355ddae1e2db25bcd5dd2eee2de2bcdd0c51fe643fc85a812500be0c1c37c9322af3319dc31090c51fe643bc09284eb16fd5e5e36d84b8a517110cb1343b588b20ed2897c7ef1d350ed694583b4a14710bc2168c5e8c4f43ec7f990fd216a428c36086270066500a849d09322c60eac897579588c2118c8fa57938c92191c3228c9e9f9701547e54381887e0e02bc8c4432742203c3f084ba959b2b342f68ad2af1f1d8c3d5578d802e0064bc5c4432f13571440757878cc22e2abc2c01704ca0de416395c529c14e863af84baa60f4c1c9d0803521c54e863c387a5260e43f4871853f0d964e82ac4c2072f02196cac4880eaf07117c7c25781840e196c3204a5da016297c2ac8a5caeff06041755767870a5d9a159c243048a0acaba8c2432ea15df69048396aef72d0c57b8f4f16355de65bf8559170d5dde2ff8af4aeeb03e486390151fd6140c0908b38aee703e48628ff3203a43ecb9e850316712696bb889a50656268abb8c337066228e2918d0c7202a432c91890c0aedf49d407d576d8a1e04c2bb5ccd11e9e30a2bb3d2092ecd4ef61a993bca95f1b8ca57542186a65082bb4c45108f15d9e1c385b6aecb5c748625763823a5922b8fd71f0bea17fc75653e5a7ca2bd2785c2f91a5e427c86490150a863c2a741c5611d055d864788f8c9f9310fc7e4573fa1f65cfc37690feaebf431485a90fb207a3e04871575d8d02250443e975b9d1e36ec7a78c96aeb317e42ac8eb8955f2abc2fc8accaeaf03ec0975755993a15646535753815604c2ba8c2450559576e39795db0a4a148c8fa946f07ce0adaa70c43f29c13f0e3708fc2a4d3011493480b4ae9f0d4c1cc574d808a0e62ba3d7472e97045c08d8fdeae9301d402380b2ae8f40240908fe4ae8b03e489097252bcd5926b249034ae8703e48908eed1a5e402c59042eb8cc60bac11751b98f4a1c1439b84dd0a1a431481e90fd203a46e48714c7f88a249e25b0cda316c256cc63f56f39e6a5bcc29257418ace1564593571d978217fc6b44fcb887e013c0298fca962f5c7460c85ed18252c4e5898b16ae7f43ec8718f8320395cf609181251fbd5cee210841707315ce6361895aae435c8474d573789b61abc2c2518ba50a0be417b804b23155cd62fd85ff1d55579e87e90c5203a438c16e95e6ae670cdc65e570f96960cac59d4d2fae1e34ba922d1d1248a109a85cc309060a42e2b92cd3d09925c6eaee8b889a7b19dc9fd4b1799a233741968b169a5f34f4b928d2ea26f0c241829136ae1f5c6cb8751478626451ab98c56116395cbe5d985fb1a355cb669085ed1a35576e39782b128de149258ac32b066e576a589cb15199a0cc45894b1586560cdc58a572b9d2e17e4743572997fa17ec74b572788b63e126b1c5611ac55c961968b22ae47577459e57218bda3a5a443c66308a2221ab8fcc190be6300ab8ec5f50bf63b1ab87d70f16415c6e19b83311a515c66397921eae2f159cb8ac5611d4d5c4e32f85c6ae2317d474d570f86562c7ab86d6612e174be47d3457b8af6154ab84cf4f239a5552b83c6bb0d521f92b82c0a7026154f6334919d131e22cc1178819062e0604a9e4f2581be1d3c79257038dbe1d9ab80d5c10f09595632b922b1015523621e94b697632ec46be508988be0614b2a4bb19ca602e41f583f72e064f2c76a9701040e10eca69865b1e665524a8086df291a1d9c71081b917621d0c3b79088ae030fdc1eb9705087a5c1c60d83472e02531ab83d3cb1a495c161f58e7eae0758b45c75701911221f44628cb9086605247b383730c861f2c4055655acaa531a45ac76f0cd208141a38459065e5b3415d89931112) (ReplayFast.packedGroup 6 0x2be230fc9a10e52256c30f49a18aa21ca608f89a10efe1ca41fa8eed10065ebcb928af88e532684394861f8c3e200c3bd87a1023e5ddc566979e8e53268430f811f0f421dec3948acd0a492be681e90c5166642d2566d7af2f092686394978f023d1ca624b87a30f4a1c149c28729134226ae1fa92c91ff5268624b87050e52047c21f87a52f4a200cbbb8f6912c71e8c9c287050f4a125c5908fa92f151ca608f843f0f4a5e943d193850e5251e435a978a92b7148c3eec7a30aa1187e08f843f0ec6589a133c6710bc1047e413861f0fba099c08f81ff02ca200c3bf895b23625dd458a97728c3f099c08f87dd0eee1dec3bf87a112b646c4291854b0a92187a3eec11f04ce256c0ff816512c646c43ee855092c74e140ff816923625e44292495b8f4615443828267023e07f403c84970f4a07fc0b2815902d246c4401895b09b63e4c298979d01f200ac4d595e692b713743979725260e3fca3a4c63523dd189e03c84da8aaf198c43d919d023a08c2133c2671342099c79f85570c4e1a54bbb4627ac163fcc3138acc8aaf1544264855727ca1a5607c97468aaf13743c3960b1fe640f487f805b0aae43ec37680f9203a4d9c4ad88490d2a258c9ed90c48aaf1374397930684cf1d2413388032eed099e3a482670f46155a566d0fb0a062dfa3a4c2670eee1dec3bf87a30f42047c3c3835f0a46152c2a4861f297e47d415a8acc84cf099c58b85512e4a1354264974701f211049c282250aa256fcb3782cd9f26136a133c62721f63fcc81e8503023626ec5bf903d1fe6016c87d8551092e4e14b0184cd0a4a0b344008266859b43fc2218ffb21fa5714360852f0e92256c166901d2f5a4712313c5510f4a1c142a88497270a110c81e8803218a43fc18489bb28ba2d5208fc78706be047c1f983e507e22be43d087a30efe546c4018d630a46132426696f327ca189a57cc11f07e60fc41f2846f0f0e1544996979b10065ddc26493e490075924bb181251fc9047e08f81611036110cb3587e30cae1d2c3d287a10ebe3d0c0108f3f10065304bb986350ce2547cb8f48039e7e03e4ba397b10aa2132440183f527ca5e0c87d90ff1fe6440480e805b2e71200e2a884cd2c063cfcba183232ad2119c980835124fa47aa08fc11f0f46200c47d852315f20fcc1f885232e3a5e6257cc77f0f461e842218ffb2c4e0e1c3f087db2eea5ecc69783e71fc5200e08f877f0f461e843c3835f100611bc1f983e507e2546c56697652e3a43ec81e90b5023a5042566c4c9099a5bcc58b86269007047c2a4854b0eee1dec3bf87a30f42110c30f96270fbb5dd407c97732e7a5c9230fc4c90a4a495407c95db28de3c2a08fc551023e1e9424b880104ce358c1fa97a10aaf43ec8628ff30a0604945bf4267ac063f34292411f823e1eac2219627243e5d1208fc7ab0a12099c1c4811f0c5a3e6cba2411f8f561424394872f2c06132408f85530c6214bc58f97b7159a2be48dc426784ce12be3168ffa89370b343a442678aa618c47fd41618aae5ebc30f87a30aae19dc0b0849b1f2a1ddc3bd87a10cea099c47d958884cf10fc3d097a50eee1dec24b92d1095e571421f97a516320e541338b22895f07949ca449b887e1e84bd287770ef619d41048b1f100618bc32d88fb2316125c96882671f3a0fa420f926082c3058430f8557087e1e84bd287770ef619d41048b1f100618bc32d88fb2316125c1338f9d2a3249820b0c61f0aae10fc3d097a50eee1dec3d186750412149429195ff0a92058424d84af1f3a0d543ee92f68937187c3d185570f421dec3bb85250a4615240b08675041210fcbd288032f69058621f97a50cea126c0b097849f973f2c25a54798d7e0b1cafe4b218ec610fc38285532f4a18c42978b1e8c3f15442ab87630cea08242a986310a5e3fec3b1843f0f565e9438288028aaf155c30f89a18f4259aa30fc6752c3a19d4a6d89a10aae19dcb3587e30cae1e942a985510c762c8430f816b2efa16da30fc6750c3e175411a4b218cea154c298863b0aa259ac3ac86570fc65d9ca5d80f925062c841588d2f28f1585635184daa9b719d42ab89a1298359ac3f186570f42154c31d94c1131526860b08556931718ec31885b282c319d4b3587e30cae1e842a985510c76132426681610b66141c2db416182d605844c593948aaf19dc4d096152f7619dc4d096150f4219d42a9863b0aae154440094db048a1c4c03d894d2b8e177493054dba9b619dc4d096150f4a0ad46b154db8cea58744d087a10cee585490685530a6214bc31885510f4a1e1c40094bb01f25d1cb92973ea977110c33a85572b2652eca6d83231e6e11acaeb842128ce01ec9708398a9772c841678fad07fa0ac41c28261297558563d086750aae1e94b0196152e3214943d0855125a21e842a895bb083e19d42a9863b0aae200493095c70472090c59c571990023f32b0ac6750f42580c2ab85510f4a20047e6852525a207ac9ca4fcd88864e84a37801700a63f34ae355198bba08d2a85c43504293fee221880e9fc71eac969877b0eee58527f0d519127d3e8e298854e9673106c209839296470d547ce4b21a3ea570c4c349a196722684ba88b210f461dfc3bd8777056a3e8c33a820910062c7c31788fb092e01ec933894d251e4982590cb3913425d4433a82090aa615443d586310a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c72bb2c2a90e6d5d8e32d84492a265522ba2c4470ec62022a7bc44729ed544e3b18f1e8b2b5984a898594ae87195cb9fc8272e7b1d8cab757398ec63e3ab93c827245d5c961f880b8ae3b1d9caa453ef87ca4fbab5bc4372d6d457e1d5915eae33110c1ca56f789ca3fd25a4cb491ec95bce8e68214ad6f0d441f2839495570d441f2846107952aa6554855f155526be2b589aeaceb1174599547f83021f9c2f25345830246128b8c66127c145ae154826ea2671704841500588ca51fa7ffc46324a12a9e4b788610215125655384f3092e125455384e721c12a9e7ff8497092a5bccb8c917105460aacb7b96b72e3a44ccb3a900522d611c455350058f0e45c43d187a5200a4d148b74aa7954e5bcc7ff84952e3245c415580b8ae3b137cb8c56b789be454a8d5c2db235559d6b5b967521f55adeb8c84952d6d5c6624b90eeade7125cb7990eeadef137c8a056f389ba1ac43548737092a45c2b5bc4e321c545c627484df22d9401626f91708f9f22644ba87ce898f1bec2634aa1903a20845504fff9ffe40128b3c38f05f1401624b849522ce400426f9004a2cf125c24a84eb09ee459a5fcc6a90d62125c24a8bf8ad6b11ac11c56af8cda1902b45c497092a5a2c87084e921c95a2e26f84f521e159f60a59066aceb137435886a90e613ffe2808497092a3ffa9a0c06526813ffe27984e71ffd54c61a8843f2a61592611f8241108d2fe628e8bf90a353f6e24b84951fb5590643f891f0b2558762298476a68f150c8734bf981561cca256c58f09591b363668bf89a931a8c3568766988705340a48c42976b352461e814b1769044e03993468107044c041560b80b6046c2818086abfb0174afe55ff8d8e1c6aafec03303920222af3c05f26ae23c42a255e38876534a880c7e322011c762a0871c8a8b1b2c2a245c18b8242042e190f68b8317042df908ca8af1b34a2b55db8ca21a22aeac43d090156fe02084aaa38b194c8e255a780aa3c54af14e15860e3852acec5611d855626303946ea60f1bcc092879d260d48ce0f980b4a42701c490951e3a5b6478c919558780ce4d922a2c03b0a89547e2b989072b3118060e68600aa3311c46b0545380c200c40e78088a8370144a29408ba836022aa84c38f081153ee4aa871ea9b724049b254c18d8a13f497f5353910a084a983c71b26a64c1aa5dd5871d0d521609d81e5037551760178121010d15162a284a88d931b242c5853f094946ae37f8f51235601628e2c43d2389515e16d8254813301941828098a84301cc023829b0165504637291a2a7c32084a9b53db8d8a138c95553a18e021c3415844c780d6171426340998de6026291fc045247d4d9e4108ef5244e593a8bbc14b2c8258828b9c185245a0f6cb214bf985b65bda1c3c38717f116e603880450b711f4e44a944c8d331a643e948cf919e4bd28b5d17322d613cc8bb534186121be413b934127b545ce27384df22e5288e5128a2707b2288a9abc02f26ad4cae0198086a60f017c043526f8dfe49ba980c2a91fb909660208258a5ef4a848c352d5ad5e11ca752c43b1a392df67528b7d0ab22e12752c5670ac23a9294ecc0b179e037c5d34b778aca15ac5bb526d803a59d292ac41d0905491e9368696a46310f440451ef830a115c17551c59052202a8d1c6510c0a468a8dcd2f9045d462e7b392f91a7d451e1a396a6a26f59f423d512786725552880c35107d253ea23ac33908e943f639287aa91bb0aec46e8f7aa0b310cc10a42cd859a1542826c45d2f0d25ee4bd87f0a08f211423d503d904252527dac3ef1f693b860338ee09f1700cc7c5500787de5a2a11ec03d04793c0e36c8f029fcb10ccaea435b86b65ada3c0c78128ad3f8e21280210e96106417d4a83abae4f8245cc8b9150509e60368278845b08141164fe18d46569a7e6c6712b393ea621f95089aaf06046ab48ef891a23ba791c4351e453da6968851f0c413d0e65085ed193d3c2e22c8de6856710bc1594b8b84165ad2599c6611fc21a02313c5d50c4d2c8e80084f5200d2c865e885f51bb12c7e58f904720b20c1c8264b1fa26e451c8934b19886a085a58ac44b084d2be600d801101f52b3673487ef1d5926aebac8d68856758bc10b416182b2508208fc13102c20acc08f86770eee1dec3d187a12cd64b4431088fb0a3e3fecbc689a18dca12ea0b0d59302c1258e08197268f93183cbbc4161823e0acc0b088030f4617ac40d87c907ea2cba3e4c7c91f2a2cba4adc4511a7d187e03b929c85670acc30f811f0bd6058440d86770aa21eac40192d10ec63cfc3e4d7b1163a26ac33195b085670acc1fa895a883f114492342b38c3e047c2f5816110361e1c4ad82b31f2a0adc15a82611342564c4b1855127be1eac40184970e2620049d097b12b8e03e491883550f921f9c20f95a51626198c22f8b8a93572d0c5878f4f170d268630f895b056a10dc24097950aa1258e3048615130e1542394c1032655187e08f86770fba1c14962850d12c61ca40fa816902d6056430c861f0d565d4439b4963823e1f742868705270a1e944d58729823e1f7428687a50cee59ac310461f892e3e4c26b92d4823f187c08f87290f463e544adc803165d1ca608f978f087e1e943ee93852f4a125c38289632f161094a42461f93421dec3bf872912b6047c401861f07ea0fa414897af2e36) (q (ReplayFast.packedGroup 6 0x81c12382490892109a810c111002e0094c0e80f72041280e501810314ad26964d2830514b527960888017004a607451983e707d60fbc07b89e4a14b19a494949e5a3c2005c0148175201a27148d290a513ca27328d2c9e514d542960a489ed13cb0cdc80a49c5947e27140a489e4a13f0cb48d24c7f98fe11ea16fc2dd214a0b6486442dd85be0b7484f581d819a4784c0dc9f901aa294a1d7c347075d606623382c3064a081c222842706ae0d64bce80e901e200aaa11c7e32845605e13e9214b02b01e447d5813864a571c18f40f58036004407a4eef9dde08bac01c01b0022600ac08c64f01ae0acac07c44f06565c22949c45106624a4c394580d830e17d4175580b8ed21542c04cfbb0aa2601e0c0876927356016195924a9f37164c0a18f9ab00719bc9af8234a333118c8cc58018bea1a02bffc65f2fa15ff62fa8ed6aff703348e457f98c923bd2bfbc6630e514e4621780d527222c62bfac82128fd5176410945cafe7132413357f188a651fabcec2c32f395fbe16191f92f3b0c7c8e7979d05e95fb616197eb81d254fa553caa70ee95fa621796f327dd3b9e2d98ee70b5d21e60ef887908ed5f9e8ce9184afcb1144b21d643045d5f8e264854ea8bb114cbc345958c9a054c2ca538d830e4e32178c4f728b90bb617682f1084d25e6a2687b5112625e43f849b3ac5a26ca051c0a3012e00aabf0d2e725755f7e01d84aaafbb00d427b805f23e1518627d9460afb708e4becc4130449448e19b91232b555f5e384880d0e8605fabeac14907be448c10852598e024962adfc7d9076523c6369858d2b7d0c4602d83108e171b4cbe488f12b7d020e3a1870b0d7d00be02d802f01055f4e821811b1fed5f463228680af5b15cc32f85c8af17208c1755655809e3f0c25d86e5101d528627594a080330064bd64fc980323f22a3cc01928f1589600c978aa70700649c1524580324912b00c0192ca949a600c9268a5c30064970457b803215eaa1ac0192869574600c9624a6bf00649af478380321e0aa7fc01929fd3e7600c8f9c9f7f00647df51eb803247aa60ac0191829571e00c9600876700641d94edf80323b7a3adc0190eb51de600c8778ab8b0064ae8552d8032571aa47c0192b8947f600c91fca8070064a47537d803254b276ec0191db92a0e00c8a82a4f7006493d52678032499a915c019245505fe00c817e8d7f006435f402b803200aa9b5c4f72c694bb6379805f0d8e00cc9be936b25da02241ed940329214bb636392eca6fb1bcc363937caf9f012428584b68d331b0c34c936ca4a7046c929548980a25032045c79d024a022a8b5c04722d50c6e18d9488af9b2094358950eaf97012425a53e7a7ce0f3c14757c98066017404457c7827607840228a28af8b0474085564f87b2593a6cccd9918ea037c71e54cd80325d44a66565f87ba597abe1c07305464d22be0c7070546409aa2ecf5711e25172995c05f265548ce14f9232af7f04947cc4ae9822a2ba21d5c3ab1cf55ef6022807103c202c2bddc6a30fed155e228842f0c92085c43e8557270d5ede1ef9782af6b15e430285aead03052c10952758032119c1618351113e46f41068fe324ea5a0401557b389aa4de2bd0c421082e0e42574c2d915d14afe00c80eb257d48fe00c923f005603940ba579f9782310e6a783df1ac12ed66218bb4af3b00643719600879300641e480a4a5830f040019252a2df0054960502d90423a3a815d02d0a8614fc815502da05a15048b7579b88560f649b3579987d250aabcac3d72cf117162e290eeaf230cdcaaa578da45e5ebc41652278c923bd491393eea7874f0c4a0578588d647e2a3fc42b2f094f868ce898f230a51fc9f0578587be11dab83c42d1f815ad62358324ad17221c95983091665588633996b4ac3b13dc26f8ff0a7df10bcb0e51db823e20b2771c4611dc544a61f29214a17319847bd504fa09e44a48a84fdb887255c27e2d0b920153dae0a182149e4b10d4b104ee387ca23425fcc45f1a7d237622e88dc95bb206ca774ac588764fd224bc0a90265006624b80190aa12afe0f7847c937f206cab54019937e2b7400c8825137e55ac56e4ab38ae6052c1938904946b0fb48ed49bf946a2b142b089be946b0064562855915663f6c51a4aa982f6089a550cfc512b527c61f980b8935f10dc9f7434385b60d0a35dc5410a7e407a35bc451224d1ac679986a98b5255da24cc02109323d7a31cc44f08f112663cc8f6a892b207422f8b32804f02a409840198d62006426e86a90e625a2c00cc6b70d6212643368add0ce218b43c28301092a17ac3b484970d762a844d78111155227c400c90451dc643e449f8067131e1fdc88c86fb098623fc42f95650219006635b86b1093219b44d787850c7200642238131105a3ffc14a91da8033126433684950c5a19c44d78aa90032009cbab4aa98d6e1aa422495012aee1d9c407970710d526be24c866d135d2a8635b86a910362a84a8187672add126624b84990a9d26be4d78adc936f10d47924495a61e2b7424a8bf9135f26bc4db8561157d12569878add092a2aa2240c43b09014706228842f238126be2af89aeaf07256c8cf8fc096fb063c7004b7796fa157c5bb54c5ac42052ca625707a376088cb83577d87ce3d92bbad22708ed5dce22d918aaecf0d1ca8e49f18c92191c4f8571daa02) (ReplayFast.packedGroup 6 0x279656f881d137e2b624ddc3d30d721aacb8e499f8666469cab343d381e626ea0dec82d2a9103ce012811107a6267c07991e1037a206c9978a191173112432d9512837b267c55188b9037926ce1ec83472dbd22e645c8a11066e03cc22489a514a522e645c80f30892196c08880251e3e26963b197a4917343441e9899f10590bf621784510cc611e408b927881e706f40798a10837b0f4c56c40f3933e0f4c0888017048600940de827501e60bf4c0d901513660cdc2b08a9285fb044400b802501e62a6c4fa8a4d066e50ea13ac4472e7106f608881bd133e0f4c17e88b904ea0444122981b13de404c4d28561153627d40938a4d150e114c53b83d91e4522e617e8275133e0f4cc0d89e513de22e45308a5b13ce2964bb8844d10425c224f7c9ef157122e677f88b90ac227d245cc4351e9e21f4421856111c62a6c45c8a8693cb29344d9c56114910bf61238243088e1d8c17e499f822200944cf89b313ca403a4d9c827087a196cb9e8f1e933f267c80784631fbd267e1e981111366280c1e98111133e280c78e844b1eba1ae43598785048a040c7b7d03320820c1c81a4f5d94c620748cd4f1d887a1ae4359824523a21e145338f5d1e3a0c4c7b752f7885e4bda997d54903792a2e31d85490bbd2866b16881d10422a7a4f7ca49152627bc52f88210c92463249bc43315fd1c861248243265d0f4e08880250ca61c8422483d32a223c7a1e9d33d0e42469449b83d315be11ac233965b303e277450c833d08f623848ce94c715155f8626497e0a3372b7c50c919b14cd57de305923887a71c841e98a66926f1c8432986b30d5609141219577126e57dc0f89280926f4cf4390981f2af624dc53d8a1914ce10ac85249378e424cf4c0f957b234a112c1228467126e2b7c53d8a19067a10ac8088472a67b4cf44148aa2afab0e241fc533d8e423ccc329801700522a8ca6880b9127a4cf2780c0d92b192c562218fac926f2a2c1ec8a7a8e432b04390956b1052206c088981d2a8224dc780844313f22c542b18a9e9e03206c08889372fa92c56123824901ae51047808b14afab27e44ee8aa314f6035c21797d48e436074aa086530e4248e2c10ca9f0ede296a390c1110d661aac1228017003e090c30b87310e425d1a49bc2470486608449b844705e960861238243087a0bd48074a038412280ac0fc81f15bd607608881bcb02f10bc23c43d38602044435c86b3089252e41e98785302e2b7c19a90cab02f1dbc56f4a118ac215ac55e499f942a267c2b58a10aec307ac1fe572393ce1dbc4fb56ef885e193c10a56ad8ede4e6ab49c653250159f62f98ed6acb727741ee8a8a9f9f11a47e755f7adde28caa27c5730b294ff6b9197a4a5ff0f9cc0b501f848a091c18f901aa02323844c7904e85bb0b7c80f82dd20220b6c80a52f5a17a443486890ed1f0241122edc2d90bb54b561958472a51b10bcb179622a09f596cab2504990f63d3a537ca4d06562982534c64925fa0aca520c245048e11ac18f4a3f885610b451f49d18cc2205a4e5c9ef13a23f9453749b58bf65f424d3c9dd1a7e28624d1c65b044124de4d3893713460ce44da49a7934e2a7c19d8a4086d30da45348a7f07be272a80dca4f1472296c19c8a62949f406c5208333149d406e195832f153d403e824900f07e228ca807ca332ea2412480d900f08c61ae435986ab2a9e1e1439885110aa14126807904908ca2862824d00f2092118c5335049a09e403c2308a8b201e112c53d82052091413e122900f0cd2264c22588890462413c40d84611516531c4ee94cb1465413e22588170ed23f12824c3472d9a294a81dc185211d40863b4904f06120c1c82448839106086280ec2bb2d25406e1f896aaa01f005c123801f0492009421e91a5084e03ec0524f5f8d0247a458c4f5b9eb60b6c7af500d89ea1c5a7efc247049210e4bd29723084d3bae22397a4940711945014a6b8bf659f2501c43d23a1279621c8017048e090c01295f6939306049464937866e0cf452748cf814e5d422eec7ef289d0ebe3f783ae89f7199c0c397e487a7005c012951101ed0f364238eea879710ccb56438d86624b521b4c36907b60f644e6436993920f7453542758492090c4f282750f960da4221839286d329ec13a89e5303a044400b8243004a03dc808836b202d09d64f28a33303a40841c6846108d2119c209836907965d44b5584dd02221ae4359824504e90f2e0889751048a005c00f80250162088c1e643698222104c1b486ab048a005c00f86bd004a1f941e59751016205941e6c0f3202640244d290148797091412183cb055909d639785110f0a0f3413a903520824ff481d4275934a432c13a90c2879b42b408e9032879700940888017005202b40bb80f723c10da608880170492090c01283912aee03cc8089017201240341b48a02871b40844f2981d02221aac1228017048e1af41248243004a0e741e683cb234a03cc80890131e02405ca4f8587071a16a42d2900d2032403c36989371126226c8d488f725ea12ac80d84dd0bb90e36c0e8111002e009481091a501e63c0412386bd0d560e7451989e5049209141e683cb084e527c80b90130486404480e838d201a0da40e989dd034a460c0ff83d3119e406a1c6c587071a16b4958901903c201043698fdf09f65d8497f43e186d248d40e983e0a34b))) (q (ReplayFast.packedGroup 6 0x2ec3c3879b221e26ec36b945101060d6c01548a186de43dc13b8ff70a221c1416d95ed221d20c61b790f704ee3fdc28880750e0a0194182827322220c8c16686f90f2a14bc51d932305a20b6c88786d70ece55043d2911908e2208486e82ab1a85189e36982d9022a02f42a086b284ef09dc87584f70c4e442c13b90eb0da6017c0928f4d2fba287c888853f05a24cdc887462784ee43ac369803309fa4c1a13bc05f04ee442c37986270e6b4d748214627806622848d492071eba51c4a2b84dd0a13408c453910e84ef00cc02f836f21ee14243139043060a0c444258849240e46a4a2b8277221e1a4c45394372045189e82186270a02440a313c11906de43dc28486db0e0a00cc79e862720d642347bb81c310961cd490391112606515c3cf910e86df3d6c1b784eb1fed0dbe7ad836f0973137c875436f9eb6137441880490db612e42c384e72206493c979911520d608f41b792469063442c41884e922153d7601986c71092224c4a9808704aa0cec38d48318d8e20c27add2ef20853d36092932b24ca29324a8c6ed0f1a13d49c5895523da1b148068f4d000200d48548ff70536433c4a890ba9e3b41acbe389549dff144c28c90eb1fee14fc365803500c204948f84eeb88925e226abc6d90dae201a60ac3ed0ff52fbe11a82330c5a5f6256fc5a71f852af609a83a7038a064254fc04728792a2e105937d1fc529fe23395d714fd2a1e228947e94ff119c161831f0512111c53f937d041659fa53fc44708ce0b0c7f192172fdd29ee217922894f310bc47088e3233a21f48c281c70429280e1958a0294ef18dc5454a639eb60082530c5ed2f59297e304942294bb10acbdb4a598c9a5a02256c03f09591b2627986c894af017c9ab4a5387b6451a527c81d2171293602f92dc949301149094a3988c244a2518c6512f6928be28c97c29457110c8804113853e044a513c4e92b0d09663698258944b107460a4a238dba45aa510c24514b9287622e953c86170c4c1854a198862535250ac4452d95284633894fe9407113cb234a0184e6355a4ffc1692f5127f69068fca8033110400c49f79f3a51e24fac0172c2d27be23593f085c3100c17049ed888e53724f5c20726a927a62308bb693cf20746bf49e58af2181cbf949e38c8e35c24f0c4512f212776b3c8c3a938f5dd434049a5934a111c9fe89c6934b111c4d249c7848e09244e349d9882647da4e3c1092d892706810905d060a44ea4ddca531dd6294c4dd8763021126ee3a58021048e0924b6248cf94f60f7c4ee48b38caa53f242cd0111f811ae678683092ac91ace01c885904a911fe30b928086d3196c40786ab0d7a233a084c44b082611fc4f283d30d721acc0848a4108d21e144e089c706d226ec45989d914725c2452f49d9848a402a459c1090d721acc1e98a410f0a279423f841308d227044e383691376432c12290ad089610bc23b88e11166091c12182f5019a06d452f8abd1f8a0c34b1449bb841e112c20982470486406c17a80cd13ea26ea4e3c6b90d6629043c2847f048a296cc108fc52081270635c86b307a629043c2847f138260844f690cb2a02406a4e0c6b90d660f4c520878506d227044f3972313ee0ccc86549c187a6290423f86b90d561af432d950120361d9c85f880f119f589c5f783f886d30da451948139f8a3dba084c47f1546091408490ad13ca0f4c467881307ae27044e38a011441271e122846706461da41b48a2507464e6a4e0c3d7140227f2409c9e50212233c12290ad089603cc23d88e1131e2704409903500ca4b1a4e0c10913ca11ec470898f217e233c1e989c114c62884ab2878d02620aac86349c1848a413a467c301021227941e986b90d6609143c28fc521961dbc50a8a31226e0da61eb8a0082130424225841308fe27941e986b90d660914123824904860da41808a4f13de1e14a8082f51f8a03344e089f506660f5c4fb8abd119e3ea432789d9079629e24e0ca9f140a19a4a74956686d311fc4f283d3048a0da45028a5b144e119c53f83230ed24e6c0c2970513990da6084841308fe0f4c35c86ab002e00a41b4865b2aee54043b3880f13822804416893d24712706518833914390da6084844b08fe27941e98247049227041eb8369203627bc4f38a5f119e3ea432789c70796295a1b4c3d70212104c23f83d30492090c23389e12f4a20041c98a23119e0da24f0c017004a5d5a4e0c44b082611fc4f283d30d721aac122824704862704217847711c2263c4f080cd05ea1d9c80d82df209e27fa4f0c44b13ca06d456049c1889609144f189e713c2119c4f583230ed255949cd899b030a21144e08477119e0fd421589e893eb0ccc4fb81b5157927be5138a31066628824ddc1b514bd042623f89e507a603cc4dd89ef21a228cc50089f50212091485e86b90d66005c014878508da444c1f39723060e05d452b89c7029241b24fac245217a1acc35e822908d21fe482291190dfa4d420dac64f056504264f28245217a27bc359801f00521af423387f9036a4464084908e93df0f4cb828a3288ff27d44f7882907a611fc5008a31145e157c5154a018d661aacb55975101561cc24facfdf201d27be21e89e5048e09244f78f75084d27be50189e529de118435c86b30f0a091485e911313de0c1c86849ef803e00a45008a591442532c0da903b138d) (q (ReplayFast.packedGroup 6 0xf147de904306020f02070c08b1fee00e4017813b03c2038488a86c300e2137404c827921ed03862d6889c8133022c7fb89cf0a1600e4885408b8116442c04c90a901c23cf487b40e1a0860264854808b22163dcc017805301c242347c390bb25e6440c277945521ba07548678deb0232527445240e1805e022c88592f322060264854945521ba075403f818103fa038487b85e50b82251485d829d17750386045910b01c2026637b802f0116442c979910300a6516487b8a09222a026486e86db096e137490e908d0b82072c03093312f91026636880331f160daca40408b813242ec04580390e2a01fc017852306de169ca3790a886df026485d808b21ee433c3ce97be813302644288959007213740178a09222a1b0ca48409981320a5e31390a8813300e426e90cf14ae408c0178297070a102488786c10072137404c90ce852f433c01c84dd21ba1c5403f802f06de408c1f090bb056a1bcc9768a5721522144a3b829687c300e426e808b21ee0184a4c90a907c201dc84681c910ad0dbe01c84dd005e14141b7808b80f6022a282c71500fe437485d82b525da42a4a3b8fdd222a443c36180998f320264821436fa1ee437428483e100ee42340e4836f0a0a440a284d0f70de242a40198f4d20850f8604583e08a0b1bc401c84dd005e2b7c887894f29410f86017836f2206169ca37436f80fe00e438a85eb0a450a5e4ac936d2229022e867803906de141c881871309ba022c122802f00a607540e590dd211a04ec7a383bf00560a5cae4920286df00e428391030e261374017836f21ba433c04581cb211a3d1c2a5829704710dbe01c8507220613740ea808b219d06ee5049114807300bc02991ad222a06ec01c8ff7241242a4019944d240e25541b79525221e140c3cb871e86df482485481bb005e46b488a80391fee00cca26920712aa22644ba836b0b0e169c34c8505220500e61b7802f00a601cc01c90a90dd2518c14d826f02d602d201cc3e1220606ec01791ad222a1b0c1b585090b0e00e444c920712ea255427f8698807300bc8d6911506d6513412980392046229c41890ce8a1320d401743e1a8be00ba1b7c02f28be440c27f802f235a42ec379911526da254c8d48735219d06ee01791ad222a1b0c86e81bb2152518c1f085a7054a0a6488190cf1fee42ec282949112a646a439a41bba1ba00bc31390bb28be1c6414f8ff70066433c1b7802f1ee6440c0dd908d00ba072ca4c86cd0a1106ee122805302763d1c0f18077077e06ec0158673106a14c42cf436f8e321bdc14f836e8e331c647fb85031ad11c6601781130def189c85d43e18dd2506a017c02f219d0dbe2818ff68527289c821423da4e642ea02ac503011500be821802f2216015485486c7052608f47fb850b21ee289c96f8f88847b0a4c26e8055215209dc85d802f221641ac01e805b02320c44a4c86f710962144811910f240e25647e1823d222a56fc88886ed0f1e57fa149c055215209dc85d802f221641ac01e836f06020c248888293221e1e64a2b920712aa0f847fb81190ded0f86835803d005e442c93193f721ba0e7438c90f707c225fc8469115038a52aa38cc6c70de21c621f0d0dd005e442c8358f3b07c2440a37bc02f22160154854906b007a515c44d88510f3209dc85d83111eee3e64282908d21ee3cec881429380aa42a413b90bb005e442c835803d06de0c24888870d06021b844539023022a51c444d8851096e0044024829324063fdc15b8f77077e42321b7c36f1fee046437b910f114e408c3ce8ae88def1e64261d45705b6291a1b7c04906de408c453910f0f32515c16d8897117e047419f436f95d21e641b74055805e442c835885d000200dc01890231fee130c37480551ee60a6c03995a71fba502c87b910f0e1a444437b920912da1374a6d485d8dd20154017910b1ee621747fb8895053601ccad3940b21ee1c340339111241213749b288ed11fe408c4b38fdd0dee443a44ac85d1fee00bc88584c3a1764d74452890109861ba4be7485d805e442c835811910ae073c0e190dd211a217485d935d114a2144b05485d877e0a64a338077051e4c2487b83010dd613c49604857a412137404544c3944e43da017d06b2086433c26190f7005e42ec13b80e19e7a42a2017c9cf1fee0464018805b28b23cf402790a920460b6405e802f02160c0477682a121ba22847ac8895295100be05e803110ba217c42b9207109a03841288149005d130e8218067219e1b6c835811d27ae1c0426188a31eb642ec13b976521513d6e36d8f5a914741ac867904300ce047426193d70e023fdc098803109d64bec85d88a31ede437445094531e9a2bc4425869303ea481c7ae4f6f8542512a7aecf731eb9228e0988ff7219e41ac4519102898712f47b984dd0a2e144c7fb910300624bec0e890bb010a212c42492072486130c26086930b823d7603b921d28b64374a1990a89eb70a8ca224f4d89d6494a79ec05528b1228e2f5807f024a14040e88b2515e20a840ff48a183aa073c88192f320d5189e13b90ce86df4ba48874277a08609dc7fb836f21ee189c87589cf22161e74285830526ba2ba408e88a3204622fc453833f10630b6c8874627a086047413b8ff70c4e408c0218065060a0dbc87b80751f02442c38285111062228402c8893112e216c45f97c5067e) (ReplayFast.packedGroup 6 0x3eb2030c07b005e43ac030809880f7017c7fb803901c242ea030c4dd00c242a436e807b284a43da03dc02f0971018603d90dd09ba00bc8758061005e43ac020805f1fee01d438292c526924b24846906b222a071409a808a80f700e485d829700be3fdc155802f21d61b74a23806189be43da02fc02f21d613dc03090dd005e43ac01c90bb010a046c83581bb21520a9c03d805f06361b2c04441bb80be1b4c18d411b80c2437401c90bb28aa0a5a044d3c9221d01ee888808500c2437401c90bb00be01ec854945520d64d8c42491a90375021601c90bb052e0214846806121ba00e485d805f005e43ac01a9455054e41ac0e190cf0112212c42491ed23523d24526911522220e1c9e490232bce443a042c06121ba440c01c90bb258a43dc042807b21521b7415390cf149a444438093c90e6e3bfc8874085a2064b1487b80390bce42ea030c0392176017c01790eb006a018404288a510a224047c680892206072484692c5023502ee01790eb09523d4c29f854120d6443ca849022810b00e485d802f21d600d48218085211a3bec8674085807242ec02f802f21d600d403f808521ee5f4c043884910b6410c03d90a9258a01e488180bb20d60c6c3498939219d02ee12180392176014409d802b0176433c18297c4837729348674085807242ec02f802f21d600d40dd890310a6021404341bb807208f208dd27321ed01ee01c86f680c300bc27b90ea807300bc875803905463fdc27b802f21d600e41518ff7006a0a8486e90cf053a42a4030884b109a481c45f945700b2513488782d1222a200499b911922221e4c2388039219e0a8cbe9904306120d02030c02f21d600e41518ff7006a433c188904280bb01eca06403980c25f4c02e90dd1fee00e4835802f21d613dc49d90a90dba046c7b990430262016c5928ae703fe07d42868f8721ee05f402687871eaa408a042c125219d01760308ff7243a423402e802f21d613dc08d803920d600fc3838085109647b47a4911525923c0c0dd9023070e42a49b588f1221e440c9e4850d22223c4c87b41bb805e43ac7ab85452152443c3b1826a823701847fb803920d6073c0e190dd243a4232030cf73283e42a403090cf2086408c08b802f21d6150405e86d305b21aca04cc4f32205022e2c78fa080c3410c02180731de21c1c81384670072022c03090f70a224eac5414061a11a018c01790eb1ee6507c85486d30e0e409c1ce8073007241ac25e84df0132440c28c923300c202d204cc5c111dd01867b9941f215200e4835870703f2018428c92c92229022e021802f21d63dcca0f90a90e0e409c039803920d6487486e94ad21ee137c04c81e901150266021802f21d602d428c808ba82a440a030c02f21d6137c10040398e0e09140178f73007216ec0308ff7145e01cc8138045273a440c77884670b8204ec0f08a491e8a0f0c0158239059218d43168637084e032c10d923f263a03f2030c02f21d601fc01a84f700c2423402e808b21525154a3b90dd222a0724be986cf010a212c8f684a90a7e150488786872045022e01c8061211a022c86e805d208600bc87584f7006a1c1c08d8087143e212c424884d05a247b4921891526d6443c36b8a2d266e44648888791262215bc87b867f0dde440a045c02f21d61b4c27b80351ee2072404595fd0e1644544258849109a15cc8f69207248624549b584a904aa443c29e853505a2200499b911922221e44821811b262215bc33c867f12525c4a030c707048a3dcc09d921d00ee4bc486e9489060242a403090f7258a440c0ea9043005e43ac27b803500b6046c178808920462124025885b267e00aa030cf7300ee5224854813b005e43ac27b803500fe12f403082f12046410cbe9804b0132021c28e884b03ca28a2045c7d32bf900e601790eb00723bc4776807321ee3fdc272808a807300bc875803928aa42a43698041243a423438381bb1fee28bc08981ed2206137428890f700d6130447e91ed2c6a12ac96d910f0b0e4454516838907fe578c0bc41bba08600bc87584f700fe046c04c81311652022c26490f68133046c01790eb09ee01fc0dd4039805e43ac01c8ff701325f4c27b81bb82622c9204cc03921ba3dcc26e809921ee143403d9103291242a401790eb294a44547fb81d52fa65184425884f23da24c49b5910f1002446433f8602813300e426e808b9fee018401790eb006a5f4c99880868073091403980451de20c0401c85b90276292426e85110056044487b80bb2086019c99484c0807301cc77883010e0e409c2338045048a4234a1583cf06ae00ac05d803909ba144487b806b2086130447f885f2f8a433a01cc045048a01cc383902706ae00ac2108ef108ce3dcc5179103005e43ac9d380b5007243dc9ce92d9280654fa01cc4bd09c217946b2402f81163fdc01c910b005e4c1485d402fa19e0264017803922164bcc881808b1fee145c0dd85b90b82179484682772152515450090dc837700e4885808b1fee038615482968073026487b803912a6490c149403981c242a4363803909ba026495590f681c300bc0dd803909ba026487b86f101163fdc28a910301c242349b0890112b24efc0e5c79d219d0386374808b1fee00e426e809921ee1bc401780531ee604ec03881e1241e02ec07090bb053602bc136826f0716044493d837f084e)))) (q (q (ReplayFast.packedGroup 6 0x4265378a9a81e7016c04582450f4a1e7c86889c10376296a014c01f0052016e08491a48053269400f8a3300523cfc045813b0cb6029407996ab07f246941dd8449048e081c1de805b101a2a8c51f83d7103611dc470919d2aee3bac35586bd2636269ca0c8ad280b7112405280291e7e022cb5583f9234a119c02d91e10cb626940128f1f2f9a02ac0708aa3114e07243d081ba8393091497a40f3803e022c0798787048a5f3407081c90f4a1e7c82290d1217a444c19180651f8a1be40dd93228393112432d808b048a20343d18323017706ec551405b8892196c4d2802502623c7a014c029014a4f3cabb8449234a022c1228249048602ec15783930e5e46b402d95490f3e0c8c0dd8245152a2a4c5478a5b093e3f1481c405b848a090c157813b103620943d1832308da06ec50289cd152a2a6c334805b127e26d20ddca67048a072480540bba34a022c122928b1f4a0f9c3d0832308d90296224865b134a1aac12286bd04860094aa395930fca3bac79987a51e3e029c158401f803e022e4d2900e803f27e45518a330376073c00f80a5048626ec531808b0886474408481cb01763c8456040bb848a090c1eb965b055e1e9405d408b919e26ec21784771e42238c43e808a814b073c070801f802e00944d280fb137e007c41281ca803f007c05289a5002e00a4121810923a2407c22190d1202a05d440282df138a417a0e7ca33039e565c1e941cf934a005c01280fa8397269400b8243004a434485589bb05b203ec81241c9865626ea0ddc9a5201e04ee229845f08ba28145208a5a824b19bc956411b857658c2070c0e11545043e35d901881c3208456c40bb802e00a4b3583e702ee1c8204cc6bb268d022e4e58ab880b7263c8ce866900b608ba044c6510cde184c3444085830258ea030c6172471017e8ce898f2cda016ea918f1880ab15e430285e2808311acb62403b84be3e3a01cc265270500d603180bd274500be01c910b005e43ac27a90cf0072442c3ce8041220600e4885802f21d600ec7fb8035024a016c043884b109a47b448a94c10b0e15bc33b8f690382015202dc05b2085010601c802f007601842f585248077433c01d805f217500ee86780610072442c01790eb1ee601cc01d86eb0de243dc28791030f3a0214020910f0a7e0d0c854829b28161b9c88a810f0d91010601c910b219e018401d86f121ee1e7428791030dda444401790eb0d8a3dcc3a1871f12aa255c8f69207117e3d4c91d906b20460224854804100b2095cbe3894725b60b441af8587222a292c36f9043052a1d9c08e90dd0f42022c88c80b9015a5462044c29b1fb900ee867803922161e74030802f21d600e488586c50e36254c9218089005e43ac01c910b00761b1438d8f8320461c5c29a895523da12ac3258957117e481c03990cf00c2440c28d91e30b123d4c389911520d602ec854805904ae5f1c16b82d306be4234821894d023a022c05480ad03da2c4486e83610459022e02c82d100861314bdc813d01564cb4776846706020f3c6b58340807700bc875803b0082408c854829b1fba443c29f802f21d600e488586c5219e00ec811804121520a6c7ee910f0f321c6c4a9924312aa47b401f906b28ee445403084a50b16440c044c50f052643da030c0610072442c428895903961c7a030c02f21d601847fb80350072442cb05904280c335a401c910b011243dc3788061217600bc875829b053e42a486e808b27b6482c78e408ba11a01ac01c910b005e3dfc875408980c242ec4c380890baa02649968eed011642a40239421153e29fcbcc82688117022403090bb00e602649a4906b1dda4cb44c385d5219e022c811804324664374a158d46813302242f590cf00c242ec4c3803922163dcc14d829f2152437404590230f3a026488885490b9e53ec01790eb008200e488586c523da481c4a3923504ae161c835835f03de08740bc40998072442c3ce802f21d64d644a889570a7a410c45f8915023a0c241a0945d0add022e017871d21d50226881802f21d6022403090bb053642a414f90dd282a41ac01c910b219e522c4c3808b2f8e5822045c02f21d6440c14d90a9053e4374a529115008256bc2f1857f011625549039457221e0ecc7c9408b8072442c01790eb26b21c7c88887990766443a044d0cf2206021403090bb130e16eca458073048a00bc875803922161b147b9932d1dda0e7423380b50166069496c9799211a178c82180630b0223bc015906b28065962042c039221600bc8758043008a011c811906b215216342ed407b86ae55ca030d0cf00bf410c01790eb00723e048854039807242ec14b806100f6017c7fb802f21d61b74a1390f7010a440c28c808920d6022c2448737222a1c047a4904325d64442045c05f1fee021488192cd211a14640308039217643741e883a31cd1022602f8ff7010a440c966908d0a32018403d80392176515486e83d107463542042c05f1fee01eca1390f71e62090c0308039217600bc87585eb011641aca2a9477010a44542dd85e50d9e162c93780710276292447e937d23da0222045c05f1fee01eca1390f700c200e485d802f21d649cc47e91ed094e14fc2a0910f2602408a044d7df2045021686e80392176017c7fb807b284e43dc37f8f31144610fc030802f21d651dc88a858b0c02423447c8f452712) (q (ReplayFast.packedGroup 6 0x29d42cc8545080e283c1ec95c31509180624684930c011a6624684932aee551c0a18601158d19e633986788d0f15e432c86870fc659ac0b88fb7114e16da349c7f501491a367e18eea8707268c32d83831dd51a2eaa389de8d0f196c2bc87e302e2181c2d946798cb608d4bed95d30b8f03940bf44c589261244102866327d910362c081a902ba4eb214ac9fb0b3e131414a95770cbe1234249848f0286059c2cc8ab70b26246c49285c90302124c2489395141a08144824295852a15844de4295898a551c262829523c2176cae980e50b32171c33c8a0f2b7608049d88a85152e1fbc410840c8cf355dc8f082a9011e050c066848d092612442c98921121e18dc50685470abe15643a58a171416552426687dd0a3d18deabb91e101ca189eae9821a8b8f55dc0a183c1091a124c2478ac91426164cadd891b1512249433287ef0b8d16661e086370b322b2214ac627052a18de3228647156d0a5631386670c6e242c48d893f091a124c24891e12aee03340a18593156e151c14a86808c6f199c102849309222412313c667040a0f04246849309222b2455d95770c96050c1e14603891a124c2488645078518063228593123a4922262c4c513bd043eada84690cb208cc11c81a70c6e095c08785e68a8b124c248820527d9103632f8493091e5c4c2a28841081a55e2203c49309221a04300893f080e2412262c4c5030e286c0c48181275e2a32300c4930922271c20693ec898b18042cf89fb0cbe574c40d8f33089212349448f630cfa1312300c59f0cbe123c24985c91082250c34086471585179e07993268bb7112432d96551346014c50484bb0dc23baa2dcc82108ed167e1e08ada8b33192c55d45978bde164a2a2c493091e15122c6c66d0b110f06aab83c08b1720a434643c187822a922c4c65310521a2a262c493091e13122bdc08110f10156335805487830f04561456f88ea152e2e18f188a6b194c2a543c18a6a0f04a87454b904a1a2a2a2c34328e914d629a8ae08a0b06049ca44ef873a13ba255c7fb005d10a625a84b3002258521e1c9070b250f061e0853509550f062f586690786206c214854507822b3a214c2050bd614d424684930922192c482887b123616443e58ae12a223ccc52a8f4f13f50f0e334820508a617ac29a83c3091a124c34e848f092215bc282854b0caa15ec482834311c2246c4c988892aca3c342c485930286277c306921b08fa51cc21490e108f24d044c390b08b1315144ea454b8ade152c327864b13e5152e2b78669040a114c2f58493092224141a1847510f6238448d89931e32123424989fb159e5bbc7a793ef2cc216440a18a5507ae0e9c53e87cb087e54a454645058ade17ac0e0854b0a0a27ea2a5c56f0cd208142298535092612442a5857b120a2384a3f8a7c8af70f0c246864b15962094aa4920d21d9152e2b7854b0ade19a4567849109260814482891b0caa17ac2468f9a8adf17ac30983c18c0a277c1e08ad48a97192c56745458c262b3a245c07501610f0633383c10916256a10dc157043514f624984910cca535c78445358786156c5584517885e0f7c9b88f668a230cf4a2045098ca657da255ca1b024a2b821e1c4ab07865a4a282cacf13be1234249864d02965904b1143c38c160f0c50d8ad524b611a454684ef8ff61fbc01744e58662492a262c343124e172225cc90f0a8d12ae1e18a1a895319bc32a868c894b03348f3448982861f8c4c543c38ca60f0a23ac205092612443158891045d11c626493252be10f86198944087a7114434f869b132622244718f19045e4c7c7e043cd899260221e1d2390c2e277c30585eb15aa199c1e0892d11222fe21e0c493091e061c2e443bd886e49aa1d9c5970c4a16621c5d66b0fc648921c2c3512a520e641f3948686ff114c15d842d07990dbe161841506ae0bdc8e7804d00550c86233827d0642216421083d71e1d0dae8ce898f0d710da61a8971886c3096c94843438922124c46c434188ce560a18dc42b029258bc10843118892196cb6b42f185e20f6c1ee8e3485e32fa41ec8bfc85bf3ab42fc8ec685b3194c40742d7967257e2087c2572782032a04cc099021d0aa60ab8256853b10b423a4297a542085a14ac74b10365522149c02b02ea05ec0748d1c84f3111411242778836474a137c29b153d005e00b8a8a84db005cc0140a3802e028a041c017010509ae00b97d684d3005cc0c425f802e49d212bc017257d006600b801884ab005c4fb4249802e5892123c0172c01091600b92688487005c970423d802e50fa116c0170af5087600b94348437005cae84201802e4d7a0eac0170f05073e00b8a108397005c7ce41c9802e1d6a0ddc0170ef105fe00b95c48277005ca964109802e523a079c01723f9038600b937c8177005c76f40a5802e48aa045c01702fd016e00b86be8057005c0154029a61a202a012c7890f2e453a00fc59d0c39005e0148a33003e022c1228243234a112402d846908d6005caa48369055e1e8c04580ba802f28cc00f805b014a00a48d2846b08d255dc8f089a50116091400b8243004a03dc09280e101e65aac15897d507f202ac7998f3f0f42042431090c51442533a084ca33134a009400f91e1002e016c07b8243048a00a48d2846908d6049404580e101e60ac405580a52d560fe479f86210d5612dc0848aaf2ebd) (ReplayFast.packedGroup 6 0x6bc0bf927b2fd521c660c8fe51c9d217ebd09507072d1626abb80b90cda07c42c4485d9e3e03142138857948a526c77588518d4e5b8a427c01d002205ea426cc170bf63b12425c81d1da52126011813d28d51026aca84091dd520ee58b8ed0906f06ec3d6480583ca4e7a3f5c7eb2a82201241ac7db0212072cb01483387be0524a5348318f020922417c28923a920167698ebd0ac62e323f5c6c51da11f4e7998eeb0f420c423e8cb170add0a5e21782968f4f17ec914479f8c8a191c75946c58d8a2e32385c70b20490ea6078802a849f10c44c795650dea46743f596690752062c1b8824d849a093c3664699aaee058c34c91e08f2706441cdc39b001d1e4643591048f1f1d943ae805a8f070f9c12d83511f5a5e84a719559058a05740154779a56241823add4e51cf11cd623582c30e363cdc10096070471155e219821685fb0bf42ab47218872476238ec6132bb5086e32a871b088a02ec23e801b04351c6e22296f48ddb22ac35046cd8d9a1a82160c2c10dd91c663948717a5f256f2385c70b01b2035c62c470b9b8e035465046f78ff649f2379c77f064100d61ef8e4e800b001401a46f1800a20da007c005001d1bbe002882e8ddb001448446a1800a1a82374c00512951b36002883a8d97001441946c987ba39ea362c5611d791afe3fd87d1005d1af610e82328d7739347f28cb28d670f747e341238aae048c17e46ab88be08147e9810305763db43f396368c3f3b8c30f8a388d37263ca02436f83920dba34cc0e904351a3623083eb0901180632d973e8b3f3e9405c42e98e960e4c12582e88adf186c882454588a60ccc8c98f7a8a7b5d143b1960d0fb6072c12a87230f4d129622f8205233a263c1d488d489270d441f38f0e8923193c22f81b51dfa5e9a246c41d2731100644489931e3259b41e9c7e703023b8a004c0a703f5001625280050b3e19241018493092219849f680090ade2b5424984910b3e0014ae78993094a002478c87e7111259b40c095650cc219243b4820327da07462f596e68013074400483d31e56286a1e9c3d303a20024002859f0c92124c24884a5040619849f685eb0d32221450d8ad50a7a2a341f6819d145607e43468a7c87a70744004859f0cc21294002864909261244ae7820327da17ac44489930c023cac50d95652cda5bac78c41d193be167c33084a5000a192424984912b9e250410193ed0bd6264cbfe85ff0a8a2b5455884710012167c00286490926124425282030cc24fb434c88851ece29f421b95cf12825ff456a85eb091a100422f8459042a286c546814303a2071c0e9820903620f941a88aab25ae3fa484888d3072100260048aa50b3e198425280050c92124c24895cf04064fb434c888511c610bc2298477230e074c4ef400983821a6c3558a1b0b3e124c24880052b9e264c8b88649094a080c33093ed085e15bc004887107a51aae2cf8661094a001432484930922573c10193ed0bd622244c98a072aca15bcb368f190ed22a640c087e72dcd1a6e4c4869b0b3e1294002864909261244ae78699110a238c355842f08a65e9c23c812313791aae2cf8661094a001432484930922573c10193ed0bd6264c54089a908b214f42b38a9908e22a4234dc59f0cc21294002864909261244ae78699110a264c33a939523ee112c40b87690aa614c4100809b0256033407697a71632290a252c0050b3e192424884930cc2080c482891b0d32221434d84a51586206c2468f4f14aa5cfcba286570f962b3cb30859114fa27c42a244a5894a167a34fc43d048d1a763af92308d37167c4108aa48d3300142cf86490406124c24886610c551a360a19058897312e444046038af25b722ccc42f031e199c777448f88a20aca1f0c57f24c10f0622783e0800b0f040028ada88eb11140778226868719cc0bf8236800b27ec002848f0a8a00142478601091e1664002848f2b7219842f58a1b040a117c23a83430c0606044c9881b1e325ba4ab2468b899e1cca301d1e12a923f0c246867f21d9064e0c98f7d0d1a268a2d6c25723c1133e36c86d71dd5131626b8266891f0014301954713be17fc5589577098a286cad69577091a123c40d881d1e66552457087d90b5a04ec26790e08c072b542fa868a8a8b15144ef400d809e4a22004c00d0012124c248820508a2241423a88e103220e9c23b460195aa17b456745c793b2088a2b7c49309220814a6b845f0add0f4e2498491040a23641e945458bf62b3a238c815102e1f9c3b48470898b05bc203c6730af2196410382352fb64d6c0bf42958ce608d42e397da800b0a5456a859f13f6001480284071435129640e8ae0880f2b0c102865b0cc2123424984910c8e1314482881b121655243a584a50a8d0016301859f13f60a5434c80051549064e02991ad2a4a3baa002c4531042050c32d8661040e00144e98601156e15e43438a7107be5fd447088e5131e21dc8b881db0fce060433887ff0bd214c426b80f2810f081c3ff95a30a6203ca002c8210cc2191c2b085590a8a00144ce86791385001633088210a8a1a7c0068009000a1a6c340945d080e250c1ee88770fe226144299339010e064c0ec4699aaee27ea301c9fb2aee1a64552829515aa167c330814313f6059c7958acf1436081430146998b3e208433089fb052a1a64abb88210cc2050c0b281670c02))) (q (ReplayFast.packedGroup 6 0x1b944fe4a0781665d240218f9e93f7281c2aa8a0d141e27ec0918a1184ea096c6654a0f941a27ec0918453141e14446934a0f8ad63452506c4d11f22281e4fd842f140e114c23c8331141715847074a0793f6238447188e9131e21f446f940108a627ec32485670cc23bd475385eb08e128162388854940315ac2b08ca493f703c44fcc561194d215664e85f9195d18e619886388ddf1bbc42a49f78c92191464749f382a65fa2020c2c3008126a63ef87d91351272e3248647194d26a60e581ce8aab1554499c9c10ec6195c223880f0fbe1f6412a81cb09aa15422aac0f12f2624cc2aa89a9099219844ba8681128221f45c489cb137525d633885eb163a25d4c038fba935315544d449cb970e2c3c5af81532ddd155607889332f262704b8b84c9276e27cc2aa86610d0224fc4a0919d10fa272a2aac4c92f2619c42298b330ed215524f9d717126617ac2649809114d27362f584c930125cba4e5c9cd139630a47e98c60939b33b47e98de0926703c44e689a91266067c4efc60f243124ce0bc89332b860fe40ae9060935303c44d48b6d0ab22daa4d4d71b2f2626a477a49d99712598458749a58cee26924ead5c313a70fe40ae90de939b03c4b8b89cd139f158474749cd89925e4c4e6845330162cca4e6c5eb243206c40cf845302ba19842b084711336211423b93ef085631ca4e5c93720b2054c74449c5899219c490c8fa302fd270e26080672089270626888a0937b15242e749a9928221f44d48b8893772c0cb308b5693532c3cb308b5e89e313c44d484e32ded26a687884fd1fe113c687090e509e23fba37dc60f16ed12fe10595e4851b15ac693406b8b7612fc26086fb00d60a324d2c6211349269e1fc815d292d1efe3df85e8934b05e45bc893320cd22663388898926724cc5848af302922d6a4bfc3f51f2d25d638d971a92af111401583a902c6089a4a9c2eb08a2116c5a34929814a0e0a48ac3f902ba435a44cd2e70bd1225626b83a885e351a4775415d82ba0bc4730471b89921552354d5c307f1175e19e83311c450576178815c8af706cc0d5802a89a315acace428d805e175c847427984b646520d1c1191fd905765f983df1c5503c632d80f1040e19dc0ae85791e3623bc0d185eb0ffe14bc29880a509aa099c48a817f1639068e0ae86871e3615e44ba865b01e2081c33b88ef034619c43ff852f0a62029426a82790c8e2c6c354891484f33bd449489490332255a0d1c89502bb176c078867711de05742f5971b12a2068c34c8b1d2e3617ac26489150afe1f94267851a8347196c3ed81650e3600440d193bb09a2025c0fd895307d21fe20aec0f12e8225d433b8ef5127e25fc0ae827916d215ec5aa8b5f163a10ac1b592b284f33bd41ce889916be10ac4b6415dab2619dc47787db12fe25d4078974128ba1f9c32d844508fa09e40ae8389071e0ea44ce8b6903660f44468828d083a1e3c8ca499d95ea47bc58e497f8d3225d407897411dea2524422897f133a114c17885b908562d7a4bfc97501e25d0477a8949108a24fc465945d08a62ccc33b88ef0fb61f844bf899dab862da24bfc7690fce114c57a918107ba16e4201978516aa1dbc1838b91075a09540c097b292eb03c45ba496d88a624fc4a49669108a16e24abc84516ea2c7457a8a8716bd1c6e222816502c21c6a4aac62f2851254e3518703097614824a8cb890bf62bd22e8c7f50fe617424a7c4532fe9253616182f49297117478540cb835e05fc93d80ca928f18bc2c08aa8928b159c741493b8c62032a49cd2e7125124c602289a2925b4b44b73492984ce17a42f589278fce5172490c4d71f7502561fa825b012a5642476c57f2575233e215964e913333d4bcd8d008333068c0cc471b844e0ea607483a88af7111410382c308ce485c2bd882d1e6655243b287e48af71d8c13a8eeb0dce1f92149c763239d03c6467871b11da03c479f890f2bea3cfc22f86630cee0a4c340978716660bac49f87e70ed206049bc92d111310a4e2f583cd2e2d03c622f844501e2190c322864704f211f407481431d7215e4ad680f309ae24542f58c0d1c8a3a9c1ef842b0af503c622f84450ce203c42bc8659250e3c6c23e829309ae24542f59787010a0baa078c67108be198c33b80f112421a04bc382eb127e1f9c0c08f2925a217a2490c5eb122a1324b8b490986ae5b12476c71b119e117c33b88ed1e7e57d4b9497332f0e2ccc17587e70ed206049bc92d109ae132448480b123b523b647686471d1d23b622f84450cee23b42bc8659250e3c6c23e82932b5a19c426b89150bd65e1c17587e70302573248ac67104ce4af42ef48ed88be19dcb9480f111da5e1c59982eb127e1f9c3b481810ce24de49688f288e371114111871b121f19143238eb88e37233c38d845f121d226633886631e524f84317858109ae2262487d57723c2055c074802b0346135c7dd85eb2f0e2ccc3f3876926f124268828907879a5caa078c4450c5e160413c847d01e205ea467c8cf114d23fe12d827491e32ecca3f8cf4919f2254467840d0ce64f3c0d4823491df3ccc7758763105923b633085610d023a242fd8bf491a719143238d0e919f56e4453c5611a2d229626b85e48333066401548a389a21472450d3c7170d2276307802b014655f244cc02b01d209e244acf1b080d103620695f5272a) (q (ReplayFast.packedGroup 6 0x220e21698048d8303848e4448b81c204ba0b6c67302da03ac072817f046905b6339816d17de122c0bf4555886a080c1a38882843f0c341d6416d888205b410f4533899227143ee855489832e143b78b4a8937126c6fe833b1b05126e19a832d1b71122e11c841d12765f6a204c53309350b7619e8f17066e363a138c71b091508ae12189a280cf019c11584c927fe154447d877b0f421ddc1244067845602cc0ae83f9217e0fe4264815d21aa13742dd890300ce1304480895904e21f742a890d90f423e2436090da84e304745a9405184e2014402689a2845702cc9ff822b023e110c16e8a172ef10b7632d95d3044a59bc058422b85ba0fe40ae80b3103642fc498907d1a5e2c4c9ff890304562674224865b2ba60894b378409016224cc156499d81f2405c08a97772f622ccc4ce83091689254e52493ce92632c4c1fc815d030249044818fed02325ddcaee864712a51c6e02189308bab19c452494e685bb0b74338823485bb06bc9ff86710166175408f80b701625ef40238043088608e420d8399072220043f087db053e0b740e588131b0a361c2ae8b308bab4ffc0d78671016624cc38d87a30fba154c9c285d50a62269448a8a172eed26962248f1e926747d4901877b0aa11c6e1fc871b1ac5020e94d80828e370abc15a804701610d66161835886df00841b78fe2816724cc0594487ab5a2c72059c06b14ee1c6c4f880b300d610e453b8a1f0ec6121c20e96bf2d3e5de238dca7700d6287c21c96a3017210744d297250ec61c6c17d49a594ee287c03596a3083a02cc21c86010ec65afcb4f89a494ef01ac4138a1e94eb1da49ea4a71808e0114bd0952e877f0a3c3388eed26ea0efc2f44a6f903a2e42533cb2d0abe2c9a531c76f2ce9283e3848a0e8fe71fccb5e4a5b89924f7452d4a5f899e1cc252dc4c90ce24f540d592e7141d287e45080b380d6287ca8180b292eb552432d897494af207460e42918522546c38387a894ab17ac59949fb87e249548e4471b8ec65d141c3919481675c5c33880b30e3527ae40e8d268ff31ebc3d685510dae132426a873687731fcc3fa83b88bcb1fe42f249c38332270a4bac0290f1d0f8e3a1870107c5251e291851f2b120ac2297cbc11a9e3f9462540b38a5e287c0358947100610e405c81e703e6486405949478a5e287ca65806a912b17ec75c452f8a5e200c89080f50ce25aa402185312fc602c22efc51f0a46181cb08452f80d61804338929b0bbe1c043c287310a5e5f8a2efc97525c64a6c0358a1f08724c4c8ee85df08724c4c9dc86711e66552432d82f32b8e020c15782b107e21f9444a92e70c0e49042f445df8ce25d1c97184392626477494d93b927ee3cccaa489a30106251c12d87e50b52177a4a3c9a31e660bd4157841d13d64c6c2efc5e50bbe4b0c2bc894686b30a241ac83c9084d09a67ff828904d120fe010883f06df1d2c7a5435986b20a2c1b743b9877227ea524c6570ffd291e5238bc0819708cc0d483430a62032a523c5fb1ae9290e210814124f52906a3b82f8947f148c28e86db249928e63819324944313249ee8a29144102ce05b9121008602cc00d807100ea23ec7dd8abf2d5128ce94383a88ff315fc3fc45e3af4247222d8c049008a16c2133c67104ce178c26a87f304a928be12d885e945319c40d5855125ce17a4513c7f5141d2886338855125ce4b942f441ab899223ea03dc1ab00f51f1e33885510a9e4c9429787c6943f01ac41384d08f8f1c243c2435da4f6109c3e3835d0bc5286e10591fe942f200c89080f52bc1284e7e18524851f47d4a8d828f2aea52f2507c7470f09281e38086af039d225633881cf14ee12fc44a854e8f8f1f1c21349fba6fe016a4bac56b0ac235ba035c67700d625d477b49c38c1e5fca4bac06b124f1584816490382ba0fe481b48fd868e0524b6447c9903a3a82035c06b16ea01ac4e746fb8cae297a2aac51b0092148a035c06b120615544fd877f124e1ebc3978b2e84b30b4485582f504b23f0c876455580d615549ff843f052609d412d87631e96227c0784361864650343d540f18efe55a2035c36100d627ec3e4406b81e21554035853d0aaa0d840788677245e1882078c55506c201ac33880f113f65ec408f87630df6183c0f481f303de283449c84d7140d1bee3b197af023e17acbd886770c4214642298b330ed21eaa035c3610df615544fd83610cee4ffc5bb84dd0c0e4b4487c806b11fa481c59786c786be0b4412d90ab04a6016436390ed0a264432429d2c301f90d862aa885312ea05aca328903141e0d842bc86711ac6132438d877b2a9623ec2d9436182d6096c1fa9483247a0d84381954a92eb270c882885313f65c6c26495b912e9283e50789c3245e1552507c9c3220a214c4fd971b099217940cf89749387214c48189270aaa0584338811f09923e8c051492793f65de2481c9fb1141214e2aa89272f5e249c2bc89fb0aaa16ec33b882d16ee137426492bb2fe643e44e1928f11fa240c85e920710a62cbc1af82d104b642ac12c8253265643b43638ff91e5e4432493c0f113f65ec44a8892713f625448828a0f1426155433884c925764c94317857f0ec615347fd87e10395284e0788555087e047c05b876304b651b40219284941f27ec4a893ff2209283621f8faa93fb584c8b8470f8e1e1c0c29144b38966) (ReplayFast.packedGroup 6 0x2b065868f4f16812afe7f38f928f8f00a42648abf0bd61f1a55fc55f0cc24f2c3238681127e0f6c6934abb8212498255cd14b0612416a543d735150d2ade68a85651a1529e60e293c294eb17fc7534a5b994a159464c4a5587ba45da481c77712051e0e22287828b73114c2dc4545903e15124cfc81f133d166622b859886370f7c18d438b88860e2a24dc64914f100fe01f933485bb126c08882dc81074b8c0414a33888a28ca4f2c2072da523f621988fc82370cbc08d49d58bda5ffa4e2c46f2f3d0ef623083bc89df16ec277493b80e648ca1d7c459075d24564109226907f19540304293888e0a4a41ac0b30fd51a76413869c80bb3c5402e47a788ce4bfa256c6cf09591b36088883e8d27114477743af83120eba12fc4512f1508f60e08bb480d710fc12f4067889208f2014c06b205a00a403586cd106a1a4c0338c0d1a2e3a9c70785ff0f4e329c123890f122924e62238763101d1e9e3248709885e5a2a366c06700d600a48168c0d1d4e159c2ff8b870cf2570c6538a21244d1a4e033806b0a673a9c2b28ec280cf01ac816802900d6019c34986cd048e273468b8e0f121e14ca366cd17155e56b4bc9469380d600a44118067127601ac01486930d9a15e4303808725761c2452d46cd8892196c41a8d171d72243c2fd86cc8d27019c49d806b005219dc3d3857913ca181c32b92bb105a3dd491796571dce1a4c4d347a7906a5e4c68b8ec31c1e329c75c8663066610bc3d34835889e1144670406780d600a452a902d1272019c32d88350412271479995490ebe1754298976280cf00a4035893b14aa40b449c845313aa570c0338a21245e437cbc983fd0e5e29d43b487ae927319e4653864912712956035802914aa208e4118ec294ab01ac014867714aa02cc41690d105ba577252ac0290cf24f543b48453126217ac3039793166528861ee8e6e927701ac60646cd94421b32035c029104201aa498d3d514b61c24bf0406b8c8e1564014893114aa2adc0358e0508a634340e8887d127617acb9a82470c063274470918703a64fba49dd68b0a6623c62178c9c80d700a452a8ab71262191c55784530c8e33a449d8c37048e273477a8949108a2694478806b19b524ee32383cb301e33d466d97af139a24ec68d4ab78abe15647588a550abe00a43238aaf1a4d2ac633191ef0d6617ec2158ecd0d0e3952167c44f08a2339a064c0c9059d295652a89310ac215640148ab12ef2191c33c95c3236e32747028e69085e0f2cc0783dd26ce38ec6e197af2e692ac6323856100522adc059845316aa2d0c330842d065626949148ab111c120d64e28834956f191c49c4a558abe156475886470052570c9ea84530ed24b9452a97e0926315644988c02956317ac4c784709263191c498802917662abe2298aa98e8e2a66ad689cc92731324229867127aa153c49c87690a6205fc599809f0bd61474499c04f025924c62ac8c03154a191c0148bdb0cc2114c26486712b8606ac9ea89390ed21ddc3bd81af1532205c54d893313360fe40ae884512624142552c55f183924ee49d8ef4954702cc59d4a9f927e25241b59046951b0ad48fa852294eb2254599494b8c9210bc4e341d18cc6264c44489411e325594b3686810fce1da40c081d0928f2fd42b08aee87b7117c54f421f88b60814a638185068e0f6c444888b2736211c466821e8f7f132433884491e66552441a95c128d204ec94a823d0f7d00a60148e8e922b40b429942478892196c1039657048e021a481c77b151914ce22e8677209a2ccc29982ea805315640148e868a671da40c087e70aa20f16043892c805314cc014867f129500a648185330c8e2ff454b8a752a921d6432d94f71e66081c3af88350baa14c4167863b099219c43308dff1a12117454f88730052181c05292bb0fea2452014c65b1c6a55243af8f330892081c74b87e5029a1ef401485e908da0f140c081d91ac201fc3978946906b55243ac875f106a3cca366c2eb03021b3253ac81b1296342422f8746920715644818e86877f0efc1ea4903952e14cc2ac8647120619845fe8d0908be2a7c43d8c9714ea3d9c71a4a9f899219c48ce898f045e06049ea92e70ed254842f44a75888614f4bad887b233a08bc0c081ab0d99240e743881b1296240c22e845f19b9252eb9495ad1a11240e40d874794ea2cca299ce8f0ac22dd42ac8e872b8619e42998a970ce6082426481ab27aa4b9ca7b87470ef62a6c4a58dff1cc2325c71a8dbb2eb6080c4814a9b888604244054533952e15643238e872b864f543b4894b0a652a6622e8533903629542994a2190360bac0c08a20952f3a8454ac55f1d1d2a4e32386451d6d2a3e39187ae8d9b19c426493d525ce09ac2f444a38c8e383a035c67700d603bc4778763151d0e0e07983828943128c25086cc952323bc0778a8fa2ce268a123c77b048e2a3605289298f423baa043c2070cb6595c2a8808709aa24a2514c4c927ba28a2545c07b04ad2a2606e813500092a1e9a58c0290d321a40074a8598523d9c6764a838c8e19146024a818c8e2e1a53ec32b168529de1ee93ee943f0cac5e74a17857615523a2c65b105a552479986df0ece1ad43a29657293d27564ea89c5ab86019a4d2c44f133b0cacaaa493ba3d2588a498c47b060a44c2350c8d70d41240e21983471af5240622187e11011)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12041eb91f3103615e432c8ad327660a240d98143098a135c2f5807d0d0201fc9104adbab3e2b4a56cc02908c61d24240877f270a4f54098832302264eca569c43b1d4a4a1c12b47f98efe1fe419182a10f5d1d26569874895ab24fc4a0919d10fa48b47a78dae95a72b7401447f98efe1fe255fcf671e9e36823a4c749157e2b3e2af8d26957f2afc331874900522a6449f919d245a322cac08c4a957f1d2455f802886f30de43a5876500423f54c094abf8cc6118c3238a99127e25048ce898f240a21f4916966d1e320b0c7b38f4f03021f9c6d08ee31b5d2a6633186470d022a643e34a27904e26ba4fdc3e50fad1d26014874908c61dfcae4897b825e04c43fac04301f51d2623182c32b1d135640e8cba870f19c42ea92370c822a6c0e584d50e910a9e413843d2e8a1d8c17d82f7070e0a9c3d843b98cb22afa043c81121fd00a61dc8e0f0c8e021c1dc80290f7f20747114029810e0ee440d80290cee5a543df881b087a2f6c6368ce90fea36447a7887b233a531c6f993131a891fd63308bdb0cee5d0c70b85fb144d0ee6043867d077106ae264845b045e06042a881ab04d6226234ec94110fa3d3c5e8467fa5f248b2319d60d0aab1f6c0e587ac877f3d3c06f96388773021c40e85551d860ee40598555010e00a45c38dcd077e401468b43bf865a117440d8fd30206223445b92a90ed235c4a07971687731554043881d1d8600a4b4a843d0aaa021c40d8c0d1a2e081433f83bf077237346b893131cde531c44487ff2e4a39121dcc0871d723034014843d0cc2206c300973f2e8a1d8c65387b102961b641dc8e6f298e222443e917314b23914066946d1ae10ee63198087181a198440d80290cee11844d784831c8a0ee434e8fe4877f021c01496951a2e0814606843d08ba198440d85792e4e5d0c32b8e45050e3734406880b0862329c15d875902923f94052917310f639bc8ce88d508c24c4c3fa966d068a120c0c083be8aab15544bd80870ac229ba4bdc02912f61554043881d1036295c21e93cb2626349c74094c7111221f42ac8eb101562b3c76689fb1976552479995012e4a55724fdcf4f1ece29646ef8e55019a27ea567c5790cae181c95d880b0e1e552a4bdc55513ce021a40cd2f9298d15562aa8087103600a433b87bf9e66196c33891f30f7e091c9d984610172574c310838902f64a54b4b93168fff1174b7e4287aa921d7c30080511e661d64052843b23e6118405c91e1250e0fec12b8725050e0244158467b81b2035c62f4555810e198440d80290cee15545d493cb176619ec3ff8bd11e9e21ec1ed855918051ffe609973f2e8a1d8c3d687b10ef61ddc36c81090fca2fa43de96610d3b25ec43d40c98cae2924b2b80c88aab1174043881b00524f2c34e843d0ffe156468688190aaa06ac569455599b60aec68d843d186e33d42aa89519a024c4c66548198ec65a7c66547ff887a195c406880b0eb21d7c3ec80a503961ebc3928cca8d3b206c22e8661087a25443ff8caf0bf6156464e84c9159e26bc64594c7111e2664569862f0d221da43bd8777103204243f3869d24c2016a569c80d10161d643af87db02122a3e0e58a8e959f32bc21e8c7d029a45cc6459313189528a620e8bb68fff195c406880b0e961d643af87d9014a00843ff86070ab232724a8c43d0cc219dc33d89510ab2289c5148f4f10f646741ed94c71cd24c4c6b44a29887a374c6e1814b07b621ec48d8a590a820ecc3e581ab1015289eb9f97450ec61f2c3d687b10ef61ddc36c81090fca1ef44bd887b12363d9c724814b14b215041d9497ba33a0f6cb368621030225524a8c6610bf62a1c1ed887b1fca3d3c724853d12a119ee21e86571352202a2bbd4071d8514bead68d16810f14bc7078029279614bc68b852f181a19ec32286490c8615dc2978ec30ede4e6c0c081850aca2b3c0438e6b14523a8a043c2070ce215e4ad68383010e17a45138e628cf700a49e5852f1a2e00a49e585770a5e3b0c3b78495153214ca2bbc52f1c1e00a49e5852f0aee1924322897b0cf6234c1238c2c92f72e7c1238c048cf7191432188270e8e47cc9d990d1017211840a1836b07ae21cc33d910503b606143588e6a8e8f19246534577a796345c60693cb0aee2a6453a457783a2081422e86610b7619dc3a391ef2f0e2ccc17587e70dea1da40c081831f265b9c293862111b2161c3dc857712f52b3e64f95ad193125465e885fb1ba5121ebbb848712a12b2e0c09218959313240424ac3950e17ac3014ab99a1a17fc5d94a399dda021238dcaf902511a7e38d80b08a5f00a456188270a5e10f455c85eb150e195c406880b0e961d643af87d90d3e00843ffc7ff0396135451c87ae957300a4561852f0ab2381441386470cee117459987690f5a1ebc3ac8ab90c421a7c3839020958f19c40428f2909aa15fc09d438393ca14c432b82072cae135426b80a507052b0e29787c78ab2157c758452f805210f43e38827158e14bc2f589cd0cae15e440692bb0eb209ac547808a8a5f00a432387c7158e2b2426487bf0cc21a0449f8941010a21f4297845d158514be3308681128221f426488270ce22ccc3b4869122fe1ebca078723153614ba3dfc8270cb64ecc12395d30f7d2b2626488fb2e7d2b1e8028028958733347a78c22810b263c8ce8671254659b478c863b0109) (q (ReplayFast.packedGroup 6 0x21cc1e28ab71a1e024c5694a118cee00a44f7810d127e345c1e2c46323e6206c1e249ef821a345c0d9810d1d8614cc653881d0c922732297c8950a5e29d24e6c45f155126d643e81d092ab30b47b38cee928f329c7b38e44819711ac54e81af0352570c16180e10196111c8fd89ee86c31d3c19c836084c3098415b492da50600a2086c02925060432205cc5f14ee36ba1b0c42d2e12102c1df410d821a0d845d94837812604c2418cbfd0d6e2f423fccb950d6e2e72365c87d0c7d0d861b0810d14ae0d84410810d03662ff2286c6cb19890fc61f88f1e86c30d84086850d127e263cab287690ab2157c9ea8c008efb0f5cb3c8bc68c7f2f447a78ba88a1b198c323855f0d0215642f583cd18010d8608681b306c2191c2ac89470ac22abc57843618cc6191c33b804d078a00a449f86810efe091c9ea8a86809b00a40268ad90ce21dfcaa29569026204bc298809d01f5013613a82930ec60134338877f2a8a568c31f8360821b158408644c58efa5942165c8211b750436165810d1de60b2c08681b314dd126e229912685970b2c24d8a99159d126e2b0849b021a2c721e2c98f1e321f9cab28769233a59b40c083c50109126e49f82cb021a2b245bb43f1818e3e4a1dcc98f233a59b4827818127a10b2e08683f1021a5cc408683b90595121e233926a877324fc8ce898f1e321f9cab287692cda060432d80290cee0ee434384872f6620c21dcc0b323c25ee4abb95d308920ee40bd4487958e4b4404242cb821a0b2c1f8c6610c8e1a042b08486859704340598029128221f4165977b27b25daca008c3685970434059802903660b2c56a43e19eea4da41f842cb927e263cab287691e321f9c8ce966d0302475414584670cee2b6c90284c5059604241f0813b1ff659ac317862d12aa17a4310850d0f5506ce9ec8028821b04340d98259021a06cc41080290ab21dfc3fc410d8052043456785592bb23432086c10d0366191c24d88370abe3a047508457156122fe13e9397169d20de24d810d036600a433b874588ce081c53f87448f93196caa48d491535126e08681b30052126c3a486630c8e20dc3e48681136a22fc2f584510cc6253c470898f08e22b0a3e4c4510cc624fc4a4919d108a48b4a3f892d0d0e19dc3e4492d82ba5c1c6c9483788a2198c3238677106e1a044da86c711c251fc45fc8bf0d0e2734b9a48bf848e392241bc6770d8e24fa115c2070892119c1a884270592497c32d828b05120924084822b04860e163af83848ff34f54743449b821a06cc24d47f588ce0c8cae4828901e51f264c78f190fce55943b4919d2cda060449680848e9303bc14946c7931e3c643f395650ed24674b368181209e119c3639679051209f490295c907fe105c121807b04ae089c317862d12aa17a4310850f02591b1e2338659131e4814827841705920a240798a8b044d126e01486630c8e19dc22f82472e5247bc34082eb16665e1c49f81810ed21f9c73096792d221d241ff429f8d6e31420e6c42f053e126c7e0887b039a5f9a14fd187085e126c0e98fc0821b06cc14f810d04b319dc81e87c8821b0a7c0d9810d04b22b3c56a8a9884b30a7c12c8ace8cff1144a3f83fb989e1adc63d4259805204340d98677053e20b454c893f131e09644a48845128221f456d83d707ce0fec6208fc1085a30e21fdcf4f27de157c6dc425987f60fc2086c1b3053e00a433f82590cee20b44d3922f2e5e44143108ccb02220c04363889310b604348224259858619dc0888647060220b44d38a99245e09641fe81c521bd096621f835f21a20b4412d82f704b2225c45f855f067d0716ad081c48cff00a40d98677053e20b42efcf75113e5aec1f8429f836600a456c829f0bbe206c56f87f50cc62084730867f2eb51fd613a82930ec65d14a7b80ed0dce195c25d87f902ba1d863ed88368bbf177c01486712a8a04bc09885310fe9177e0148761142206cc0148ad9053e1d843b1844704ea0574570803b0586191c3308a850d022ae4264872f0156177a542c941129221f44228cf5129e2a12570c76315c11d8601481b315b20a7c14980ed019a1d8c331864715d21d84bd784bb0ff207143409729155e5cd20e2c93f12824674b34887d2cda07141098c8a8ff31fe486d4ae980520a4c076876304ea198c16887870222191c180815d21b642fc574833f117a2574577893f0d0217fc29f925d21a64364397920895df3d841688787131e413cab2827f281a1cf4bd190d895d31d8c0ae8ae1a1b650243fcc53f21a50a7e56c81b300520ff41fc877f0ff2047c14f832295ab198c49f8ad5233a325c76d8c8a95b32b640144adf9042342256ec42d18412b6eb3c893e95b31dfc098812f27aa5694ad18a47808602d24a1c45125191d264c7919d08ce4814b368f19209e0b2c0c087e7051604241f0813b049259ac317862d12aa1884bb685e8898b24fc4c783ff07f709f482743f187fe5e7c86f41b383662b6456741b380521d2456c950108c612041eb91f3103610ec0d9957723c2196c0a180e507f63cfc1f8928b048659546a48a2d098a17acb9a80930a490feeabb81432ba6118c24083d723e6206c1fd8adb279e4a542c084c50bd65fccb9a41b38052118c3a4848107ae47cc40d86470d1a06cc52395770286131633186470d02250c43b81df00fe04c20d9c66308c6) (ReplayFast.packedGroup 6 0x21366938a4f19d11ee632386a10bea3bd44a0893f131e11bc3dc8a4f0bea19dc416922f0c363f6444f8c6d0a76385a3dcc6470bea3bd44a0846f0ea319dc4168cbb245e14ec76645ff8c8e24b42ff9501163a1e0c59745ffaf5e191c2fa8ef5128221f42ff8b892c462c3a2ffc7632f5e191c2fa8ef5128251743f385ff189614ec6ba46a18d422e322fdc6470bf51a8632386a10c8e1d441a8855f109a35dc3f1977c8ea3114c77a8b33127e1da44c787511af25ae470e4751949e3b4a350c46f0cee5ebc3b1883b28ba1f9c5488d790bff096c1f3946d141a37a407680fd11a117ee77a855f109914de32388e911be2a1477a425d8ac206cc01485370bf62d7c12e855f1ca9097632385f528ba1fbc49686471dea250443e8e2b19ea097455f822118f9097667a84691dea250443e945d0fce111c3b1950118fa10bc48a821707ae2714066825c8bf7393c29bc4530cc2191c1ef842b138e17d45c686470cc2253c474842b07be3ecc470898f22e21bd42af88e3118a114c4e385fb0bfe17d43b48845079619dc65a8ad11d5a20ec224815f16421d3469082050d26060c0e385370d420d2c3da96de8e9b26249ca92872bf51a867d986f5040a597c34987f1030625f44c188d712ce18ac294853914061dd20afc65901de11140af45378e9a1d4429b88db0f721a822b7d22f0add2a6e17096cc82f7286c0bd41b383662a6c2b08b74953706cc2b093cb0052191c54d87ea95633ccc3c8c7912aed2abe3f7953495533c245b44a9b925a2c7229dc91d10fa17d4323857302962964ae7853b0b252a4e3f1836884bb0bec17c8421058a097410e83ce951700a43f548499b163d3c63346bb8bea5a620d9c6bb036600a43308a8b1092157c7408e991e121fbc5298189132a38cc4208f3f23863a52424ca8b005226244244a8b8d7606cc9e580291516157c3238e8108b22a4c2fa8a998fde5e1a549c6471a3e4f348f74a8b8abe191c0148a8b0d1a35da545c92d1a4d29e60a187e32a511aee53c86bb03664f2c2fa865f0c8e1a0449f898f1e12262472f8a4f2506379a53cc1b3005229e49e586bb805219840d986470d7624b4545855f1a0d2a2e323892d0bea1a0449f898f1e122a2c2af8cfe9517191c2fa8681128221f4496855f186a3d9ca5f8cf28d771aec53cc55f1d311aee35d8a851a42191c8f7855f1cf11aee3308a790d762a162af93cc939b273465a4a798abe347a35dc6470d02250443e893f131e4674b368f1903021f9c771855f0d7529d68f095d305e2039410e8f36847344bc730422188d208e4119862d044128863bd87ae9423108c68087ef21350886ada810f034e095c4b58129008a0882113d5d3044d27be0228132844f4a54abb415f9e36089c0af889501e649eca9f4895812604b20d9c1b3250600a40d993d910933a6c32389ee836700a40d988952e222844a8086471d361984340893f131e3c2473082f1a3c20394abb84490cb6081c23495b504ae03cc00c88490eb20bc2508c6470052225474d89ef925a342244ac1b300524f2c44a86470cc217d4340893f131e24b478489e91a01225633088950c8e19dc340883b2e3e20dc5694895927e209c8688e1d06d634820d9c1b3112a4f6464b49cd9e9e37624d3c92d1e12309a496c45f301906ce3238029036622563238029112a5a5433097110d02250443e8f67123a3a6cbad8e350ec659ac74b857302960c9cae748958c8e2254330892d2ffa24fc8ce898f17f2254e7848d00925b19dc73d8d211d3648b48f78889107621f4b938870912b191c44a97fd127e25048ce887d17f23d9c68494bf19e9225674d8827087a1b1e9898d78836712246368cb5036630da33fd3cb1d3512269e58c968367116cc064029821a30340d9810d205a00a2026c645138d00a6496867f0166122408688230cfe02cc02682070052196c22491e11e3e5ee416480c7090e254a33fc0292c421224026810d005219fc363882308560b0c0778e45239235c2411cdcd085a1b1e68b8e6f0cc61144359467f891201340d9810d005219dc68b86c711c2253c72284931ae112260d9810d1d1d01360868ca7021a06cc816810d009a122401481cd250619240598b1b19a6177e2299390891306cc02680b3021a00a45b68db1091206cc086902c8913323432495ab10fa250494189cd1a05073621786490cc611440e68681138e29e417543e19ece38b2026c1b3021a40b402640cb90463a3a026c029021a06cc065804c838b10b42178c568197570c339820901961222026c1b30cee0134086882d1a2e0f844d3922f2f2622544e691ef1292395c6418845038a4fba1f0c1b3009a19dc4168029021a177c1f088e1127e27343249793191a48bc33f43e1805206cc33b804d105a177c233845f0cc246744c7822f1e32205c0c087e70ed25a441f082c912f5273633189cd0d0112263a3866113de1a042f58895194e3a3c2bc86571442114c1e597e90c82122472249ef929221144a0887d2eb6329c51093ee80bb1dfc2a892d300ba0c8a4e6cca7039a3a3a0d9c1b3021a30320d9c029250606ca1e2cb852b56372a0d9c10d1a2e04340d9852f078a27bc2b58b772b5a5d044e649ef821a14bc5bb95ad15262732297c81d1d850f1601481b308c6043433b866113de47cc240881b2aee0f5c297814314225f44098807f03be))) (q (ReplayFast.packedGroup 6 0x24fc8ce8bf91a2d0f0e01481b31d79076e0c491c2836706cc41081da875f10b422792d483b70ebc0ed825903650ece2a0853907850ebe9e58086843b21ec10e887e87173d3c6ef40878366076c1d783b304b206cc014881b2a923ccc36f87670e861ad46a4865b071600a433b87f7276600bc43580868767076c1d781b30ac2196c7a08a6e875f06cc0ed89eb03b600a40d9855f1096206c5fc888908be191c65d853b23163b349178e54871717d442542f182ba0fe483e421d923e080c55941db876606cc40d802903b60e2c9dc8e9b0cee08742b08ef6843b4784ae984ef01ca398410e8f3705e10e2e01481b31036076c79987cb2a921d7c3238677075e2b7cb888e9b030e117c5fc855911123a1c48e84230c360e2c74b87db1c02072c0434423aa921d643af86c71e650ebe0d980290cc2206c79987cb07561fac1d797270ac217d43238b1d171208145fc857311122244315891d2a4d0ebe0d985611036191c58e8b5f17f22224bbc891d2da217fc5c443ab9e66112432d867723e653bc9d980b923c2574c230886b1f4a03940dc87fb050e213c7f0802f162e480c84190b508460eaa0edc5b3005206cc1d9881b0c8e19842fd85f52d2a5d6c64b867510f621fc10188cb10ee247c2ac85611d0e2dd40ed922f15663a5a0edce3502920ebc7308469046e06040ed81d907ae01fc6b0872f025a5b643d845fbad2a3a6a2d9c02903660ecc2fd85b315be2fe435dd2f92eb516ce01481b3076616cc2fd45ff887a235a2d9c029036617d440d86770bfe5c9c4d7861b0e9a108c3fd8a1121362fe43f785b3111117fe21e881b0ab217fc61b8c7d193a2fe44458877119a0ebc645846109060f5c35d814d195e235e32b956f10161d7c3ac86c78fb22a3c05245ff887a206c3238abf10f646744658bf919ea0ebc4a845fb9d3610f440d8dd91a4232d47a7887b233a531c3638e7a876700a40d983b30bf6206ca7b86572e8a1f2c3b195490bfe197c3238c971d2e080c0a5951f2b3214e49a989228bff06cc40d96a48bf7206cb528e9a876706cc40d94f70cae1d8caa480290cee2c5c30d83b30bf62b7c0c3908322de03f464b8a6b1d2d17ee0d9881b29ee195c0148b1710365d143e594f70cae1d8caa485fb1a3630dc2b985950c6633d22fdd7450f9653dc32b87632a922fe4444888f13321eb43b4964b0bfe26bc2fd45ff97f2222448e86470bfe32bcb688c7c8bff2fe4444845f0c8e462c29d8e488767206c3b194f70cae5d1440d95490cee186c58b87cb196a3b1c0a587ad0eee1dec08485ff02f221fc83b891f0a7e0eca468c88f1332592a438c65f300121361998b9085bb0b745a9484987ce57e23e8cce7067233323dcc33318b91e0ec078cda8ea30cec6dd438b9c6a5b4474b417186a205c47db927f07ce0e2a3a6c437037245bc1a883e5262659c2364c6770fa11a860148e9a8bff21c465a44c58592121a205c65b070b4784072801884bb0d441f3825b072258fc7b241d381de0f9c12d91c92f420b141218091050654aa0e6c4c52d1e27d410e41b38ac209740d98647039a074c2fa945d0fde0e145b486470bea3bd44a4884528ba1f9c5a189a516aa1e9c59743858366191c0e985f51dea2524422845316661da4a2e87ef125a073412e8385081617fc4d2865b1be634046ad846b2446572400c45ff8c8e17d4a2e87ef1b5d102e12e81b3039a074c1c286470bea3bd44a4884528ba1f9c49684530816269421691270b720f5c2ff8e230f4e35fa2ffc5ff08ce08ac90a45ff85e233a2205c1cd03a6191c496898919b50e1632385f51dea250443e945d0fde0e142058f4f1915102e3238ef51292211420545378842105c1ca43858c8e17d477a8949108a250443e945d0fce0e144d28f4f18961e9c63643858886191c2fa8ef5128221f462f8d3b0a76461c1f38a791ba5074e0e6825d036600a40e983850882114c33086470cee14dc47088e9233a263c46f88171dea1da473d883b245a1d3469045378a6e37621c2c38511c621f44e64385870a14de21686c90b710e166d48a7718b1074e12e81b30052074c29b81b308a600a46ec91271da5074e0e984410c8e19dc2ff88e911be3bd441d81711f6e59ac3f183848bff074c1a886770d4217fc6ec842d0b720f5c93f883a8bff114c3238b330ed23874115832283a71d440e988e111c6263c43e917110921f9c2ff41d38f06387465a93ef03a617fcb7787e713f91e0e323945d1dea1f9c4a0887d10921e9c6228f4f1a691d4632386a111d2237c77a8cb5301e2c82350c9a51bb117fe3d38d78839b09740d98647005217fc0e685f528ba1fbc350950116d11a860e686470bea51743f78ef5128221f449f898f08a62ccc3b4892d0d4237cc16196b5134e330421797fb042d1a8632385f528ba1fbc77a89410bf624fc4c7846f149e1d422fdd7af0b67322c29d8e74839b2e34350950108a6198432381cd0bd61e0c47088e311d2263c43e88df102e157c2fd876919661f8c32b918702864f7c2d947838abe1e0a0e6c4531dea2ccc49f89490ed2263c4228783149e1ee4bc281cd186247bc64341cd839a24541ee8cfa8f7337bc53b8c668f0739e453b8cb28d4311bc33b97af0ec61b2441d8915152232d22ffc25d0366191c01486a10bea24b477a893f131e17fc3dc8207113e2134a80878314cd) (q (ReplayFast.packedGroup 6 0x27f44e28cb693fb20b4103865b0d36552479996572e0527ee2d98ece93eb0ccc1958dda93b7183c28e48ad9f2a0b1c3ed94cc8d8322b404d86c08c6718ccba249a781524c62207c42106aa604a174c345081e110c1748808929b196c224847d23c20aa44a3c08f026123ae0be8317ae0a35f2185c30b062d02567608e9f012a35f2456d1f7272a10740ca819b04020384a9f487188a623aa42cc8011159037610280dc8d7f2624692469b905a253a04ac17d0d361afcb708ed5088e54044168cb915ae025235fc3191daa20b486883391bb91a6e0be869b0d7d1b069ca8195033604a60708128852f193c14b46bf905a40f486886bf1a4656ecadc8e7d09de3b3a35fc33319ca56ecadc86bf1be11a6e114817d207a1a6ca808ed5014e269c710469ba07a20b44a88870877312842c940dd885e207c22993ef11c6592406e43918d360ee206ec669085e193c22993ef05661a4cbf488e101ba04d48ce800504610256327881f012a10bc22983d705662164066829912990256b5d83010222276c4a396a10836096c04a86c10722008c4aa49db8cd210bc327845305664144bf48a890d250dc632780df163221fc463884307b20d1c1b896851e4527363b7833322a11236210848c934f19a4229876f06661514ab3899f080a10bc215899707ae31e445b96872a5521c64d389c51bb621c465b49c5a7d615143348cd7136e30ca4d3cd8d10e231a24c1c3f5230525f6047802a8d830b0c36047918152183c26493250f21259ea808cb892ab05640b4802a92a3196c8dd9547129f5524aae8f32928f0b0cb508d7d237a1b0604a86c0925b0fbcb4745e384b60fd42f14923858a54fa484c3391e45235e20e841b07ea3ea2468c9b71c41090611f824111a921c64388dfb06c2387a438c9b7301e3a722c5c7ef17e50d3e329858a801f0d3c007484ba72a60549c2937b11f520c64188a1f17f520c6199832f1791208eba282090ec658341c087db04f210747e487250f611ff68f0874b019a59da3fcc8d11f4d1fd638187fd0e6d1e9e229887b10fa0dac9c3474d882e586233ecf4f10f6114cbca8f208bbb0d1c2ee45098886202c40687e10fb606ec09d87af0e0e0c8a0becc1b2a8205f2211c0df29263d3a1e1c36b11c10dfe19583d9068e0dfa1bbd1c706ed05f60be8c1a849f0d441cc417daaae05f460e8bfd181a2f44127842307862f6a211c24f08461d3c8f080cd14062f6a127c24f17f9121e1ec8598849f1424606848729da55dc8f0867d08462ecc07280cd10622f4447088e30e9e22bc4629677057a0afc5e0898f1e321f9cab28769233a3c34b3680630302276c0a196912b3e04c45f982430156156c1278bde8a13142460646cb8c9e5e9a284c5090cfb0ce45e84509884653b4284867d0d96238a33ec451302e1fe2284cb9306c22eaa0becc1d02fa1d34606417d97fa05f4606867d17b62ea421785090a8a199460c4791947e57c23a6d50d090d126697e821682fb3074606956b02fa121e2b18af482fb19f432984870d8e5d4c0be924d0645121e33e85090ca65d4c2438765100220dc53f812f0ff655a4070835b03a9121e24c82c3088e203c17b8c090dce121c3ed81d52ad11d1e3ca91088e870e0460446c7888e1d9436c880e8cfb156c6014625885e16ce33485448adf0ffc24383fc8a5f0b0c23389088847207c5fe43e1a862423a1e1c9b71751076678d80f32a2e00aa065c0cb18e6053464f40cb8292052c71e4007878617d40d9800703b2032c1f080290cee20b455843e18786076400381b3005219dc065882d07c248bcbc98871128221f47478ca72c463ae21f0c74710e215bc8f483e083b34f2c0ec425d970e3ae46e68f05194d076600381b30052076475e852f036617d433084230c4a16cc1d58cf683b307640d9825c8bf715ac58d425d8d1a35c20ecc00703660f0c29781d90e8e24b4438893f1282263c43e8a4f12aa27ec67041d99a2a3294324892c800f097448780070bf606cc0ec80291d7a19f479f8e4514a639ba33ec9890bf7001c12e867d005206cc75e85f50c8619dc48785fb1d1e1b1c0b897af10451b1e68b8a5d1c8917ee22488270f22202a2d9d5851cdd0a1e41382868a831fd4abb43ab9e120624557425d84ba206c00381b3005219dc32d8449101620343ac8541245e042481681d90bb6186c1d58b870ace3a9c39184cb0a351506003825d036615040ecc1d92059150612e881b000e196c1e1844910161f2c0d98029205a345c1d58e4517f22e1c2b388891d4e2474b6885ff1d7109760038449036615042d983c30bea21c4a2e894112921f9c3f7891d108a39bc0b88eb91ae21e9c12e8e0f134a37322d9c541036600a42b7cebd10e22524422894f1c8915060d980291d7a108c74781d9904e4ee2003c1b30e8e001c23781b3205a06cc65380290366001c75e85f510e2250443e9187028610bc4a488452966588c48a83d7128e39bc5498eb8800f06cc3a381d9000e06ccb4a902c8a732d8c06a8da483b306cc1e181d91d1e00a433b85f50a7114ee164802a87c30f8464641d990e2250443e8946800f0f0c29d881b03661e1c4e58ca71a2e150491781870bea2fe4444888b1d7221f448e8877108215cc0a58a5914c23c940ec85930242001a2a0c45f2316391229dc1b30e8e0f0c0d984228a73209c2b7442390e2) (ReplayFast.packedGroup 6 0x1cbc0968a130f61076e73f8bcd1da219940ed46c3a45e3b2c0e086790ff62f34768861b1f4a17c48b1422191d6073418b809514ea3b0465c8f4f2b86087c9178ecb0c9e3b4433285f10439073640d831711d607041108453039a598c7608f211971073618b88eb08a602540e082211036082410f844306a211a47d686c31c42497c1648ec119723c841eb81cd1af91b0e229832b1d825c2465c4221843e08840b688a88d735f040984509a70a142218bc3171d3d0efe0fa80a72cc90d5e4c988890d710c5e18b821f02fa0d5c1df8e7f0d86206c91789b2848f091c65c46c3885a1eba1dfc35702fa1b0c32d821f012a38841df85088487090cabb46c3840e087c221830108da0efc79995492aee478452293f2877f10b440d87ae86af0d5c1df8e21145a35f21dfc357043e0254710822b2c090d5e04a821f08a610b41af82bb06560d5c2c38171245e59acb76881b0e961e843d2899d129e432c86388e111c61dcc3b886c311aa59243db86e912e61f521abc095043e05f41ab87f31afa0cac15d842d07ce3b046928cb911a20efc43d874b10c628723f9c095043e3cccaa487db027635f41f382850e4a0abc76c957686af114c0be881b133a238c43e89c502fa025410f845306ae3bac3f087db0fe6196c0e595a307091fce40d899d11c246745088d2486af114c40d899d11c622bc19582bb0ff9056e1ab815b2a29087e18b821e8643119c05383ef04fa577c19087f30e5606ea1b8c7a72cc1087e10f8ddc848f2064468421f848e025410f817d087a209cb4a837113f6195c40587cb118631e467892991c81230e0be8cb911fa230c464919d1086531c7a78d1293f70dc4b4a817d136732e4468887b233a26ca1b8c8272d2a47cc32d93b32bc63ccc05c844b02861f2c1eb8e5308620d1c1b988c31c420aec46a82051a49091e1238e7e843f37747298e9f043e091c60d8e7f089a32e41b88ec09367531c692474582f232ac830421f9bba35f47298095048e0fe43a2821f183626cc4fd881b1e6655243ef87d90eb2016c39296d493f710c43a289fa9367298440d8f330f963a7c6928ecb1cfe0534a63942f1365298621889fb9d3e1ebe692965f1cfd087e123966307f21d1410f8e311bc60cac85f47458cf222a210fc095048e0fe40be89fb043e3cccaa487df0fb21d6402d87250e8a5a249fb87ae843f10c4123881b1c42349410f8e7e93f7091cb31817d1d3e27ec6924247812a27a41238d7c917f117c45f4a3fa99e18840bc9066945b114c6ee8cb91a4a3b043348f4f10f622fe8ce898f2cda0604ad2947b117d091e04a968d048d287ea67975e848f5a741238e9f1c42114c6ee8cb90656287a4fac17913e9287e7918ec0848f5a741108e9f1a4a05f4710809513f637741d788e1233a091c508c95b1da127ee71086691bba3b2c19583af11c246744ad8ed107b63abc0c994cf0c42450424f8ec093eb32ac82f4095812a3b52240c7ff1325084605391b2819310d4ab6409581924f2c04a40c99bba120406482112abe0252108c0c90902564c10848a98ff62f3401744819a4a03242408095087a55c46be448193ea032404a843d27e903266ee8d25012a28444fd80c908be306c2408e7f298e222443e8cb91e9e3b02240cc1b0cd2118c79f95e32aee176c240919902860f5c9458d49145a39fc0c288a92c8601fc2f58525299d284604a80c913f6306c73f89fd1036280eb928d7c93fb531c44789992ace38824fdc0c9012a27ec23189fd1212394c2188e7f2c3e32e48248ec093fb394c21e820708c655dc42b84270572306c22f8205086239fc1a38fd093f703244face531cfe22d471049c591a232e2064c095297e0322468cf251e9e3ad2108c8d11971032604a80c92b0235f2064c095138a05f4108890908c210f44fa89fb2a6603246b649fb82f232aca99905f065e350a064c4310cd208143a780210192109c1a288dd1c4127d67208de3136e31e2108c9091c421dbcab3939b1326061c43e8e4b196210c40a495a10421271604a868d1af9253e86688012191242640d8bb091a323447604095812a3a7a462c2d511a91f2609a815100091e4e05392fc8d7f051c3c94095812a3b021b8c203085a05241b842e38576269447382e28a2f193c28b45b3933e384a04aced51bba525404a836119710256a4a846f067210b404a81c10d7e598c2d98e7f1a4a21c433c8ed08e8b0fe402882b6821f196c08795b5070a253a35fc6bf0b673b546ee949508de20b404a81c10b66598c4628451085a0ce448491272f0623843a2922f0f922b2431094cf22951f26b2f8e768e8b31e44fe8e4a8b673b546ee85b3292a11bc41688c508a202541b0912711c2467469f87c90e8a32e23e4c4671c9632c422183510f9116cea4a846f105a23142288095038216cc9178ddd085a449c470919d1a7e27145648621299e44124e2c9fb1c3116ce6f18d9d085a16ca3e4c20724be1f22462c46f012a07041af919708a211bc04a88c50c9e0c641e548c5938a119c215846f012a0f7c1af8451105a525423b88e3118a27d410384490d36552479987d91a921f2c36f91eb068a50724faccb718b60ce486848bf88ce22fa028c4490cb6553402849c588a211bc04a89c50c9e145c4fa8e20938b11bc04a949514ba0d7c23789c518d227f470c49c588560d7c114846f13f6)))) (q (q (ReplayFast.packedGroup 6 0x1dc3c78ef90e8612ba02ec059279601720e1c8f9272904260768fb880bb35f404a80bf00b2017441180bf00ba48bc04a80592a0223ac0e083190212598c0e1845d038d042612d8209088e0d442348fad07ce4dfc7b28109050a3f3c9c493a5055d017604a80bf04b6016447581c100ba20b43b1827928da37a416280ed068622a20e3c2011d3d070e6fd8c691c263f5c946405daa020b044164059817e0254223805d00b20b0c3eb846306f1016605f805d1406017402c88eb104e206c73f8d2513fa3b5202ec05911d60704b318095017e070c02e822100b20b0c10f88eb038248bc0e3831929610886b0687630ec25d120e3c2c311fe472418c80cd04420dcc0e3845f1d3e32e4311842f0d65087e077865b1e66472450a405d817e070c04a882d0ec609d4132805c838735f469288eb012a02fc02c821f2a0248bcb06825b088e070c406880928da0bdc32187db019a0b1c02d81c70e4a1ea493382b0838f117c0e0966306323a7c1598cb8838723ac0e08095017e016410f950108da48bcb06966304b60d7c168874b0ec6008418c90d121be42ac17a837d2faa5b1483682ef007a40941288893113646a447b81c3211e4b0c25d90ed2476443415582a107c63fe485e8a4d2225070e0c281c3038e39746448e73085e531217ac319038248bcb06966304b6111c40591170c860bd41cc906d08425844876858f1d3e16cc76442f58382050c429908f030a3974bf48c88843f016447581c12cc6025405f825b06be206c10f83c3105a1d8cbd7827928da0b1c0668373030a0bd41ea94e102121c94158870d0f550f563b1878703820b44bea88532116421c83c86d104a6225c4af87530e7a4e6a1e1c25b088e34146198d1319fa479453b928d036a238c68c80cd10fa1f8c8e496ef084253aa1b9ce5d23ca1eba158c095017e096c47581c1056202ac2598621143d0bd62238a2f10a641f202cc0bf297e01620d6c4470fc659ac1c9874b00420bb202cc0bf012a06b4b0680590ec61554ba242c18ec60dcc13c405991d607040d6821f017e025418c8d7d1eea48bcb068351088e0b4412d83e721564fa486f83930fb628248768059112646a4160841d1f920a149c48703055d0b0622382f705ea1e3c07686eb050a03f41f090bc835b23ac0e08095017e20b40d682c11afa0dce163841d2f5e1d8ca36825b07ce03b4506927101fa04241428848858302fc04a876304f235f2110cd0518663464229928c835b1d8c07789a303a6290447740bf835a4f2c72981ad017e4f645d888eb012a06b4a80822119725a0c05f84630586206c16083471a4a42241399250858339b467e864f240a5bfa110c7b1017f06b405f82c11ca60254475973f0c861d8c22396831c4211741108e7f068e0f0a160c0bf035a23ac9e58e7f1daa349448489fc817f06b42308bb7035a4f2c72981ad08c20254a8088eb088e02fc1eb84831d8238846928ed51972206c32795672c263d9a05fcec11a4a02540d69501197223ac32796ed05a21d144848f6710f6263c8ce84612cda559422f8f0d1e3206043f380bf068a4e641ea83eb147102fe37a8f6710fe231c4218149086654741b9841104761b443da80bf0e820c3c16047458c9e3d9c43d898f233a19a45d8881b17f238647bd8ece835b06b43a28e8d043e324c3278e31043e324c47581c1012a5a743ea827514fe092cbb38e5c8e8b02540d6830111d6070416881110fe61e1c3b18749052629fcb4e80cd07f2114c3a290db217e195ca7b881b067e22f44ae8755036a32e23f9c1ad0fab23ac0e087b1105a0c644e947b194fe02523bdc1d506450f0e0a484330406547410a824b10f6357c17b41ad9d3e394c0d683c3012a195c49c87df0d861d8c12a81cb0f56145e3828550835b06b447581c107f20f7c04a95010e890f0ea4a88eb07be087c0d681c107f23f5c3bd87d5066642fa1bbc7650fbe3baa0d6c51706ee02543b184471a4a069e2348233035a069c07082f905f604b4023927a86ef3a7c28b83771c42394c47581c1012a1d8c3f983c3103653dc3d88cb91afa195c0a4872f147d0f0e22883c328fd1fce0e0969d13ea42fc37483fe86ef114447581c12d3a02543b180ef134623bcaa482f902861f2c40d824b1ca610ac1bb947e8fab1f54705477b9d7e39443bd8cb68fab31a43bd8de28a2f3a7c47580951daa3b047298e21089e0ccca80851719711d160e081790e8a4184b788c788ef7193c1e547778c1e228a153c2a724f507e60fc81f501521862319c7630c6509263b1816101c2135cad188fb0eee1dec12447b78ec609e405383f5115a2d223d7cc89036a39b2374c7630cae1b0c49c87df0d7d1b0e32b87d912711afe12a81cb21f90a3e0b0828f011e0382147c0e702c2066414796db01c105662238801262a0e4c1ca82f302b20c5e491802b054f023c0964247904e02e451482a68443259c04a421faa020252100ccb9251a3b2a0edc09b0401075e21a82bb134a2384252864d086a2384471919d10fa3c34b3697a7042a018c06d80d10d7d025604a8ddc839b209c4f84095843e02540e697272d2a209c4f889af02fa167c69282471cfd073674f8317043e025421681cd245e23ac0e084530442598c7608ecb0d8632e44688f23029621ec43f832b1afa249443b8e2108d6076c54e818122ee075c2f594cf00fe) (q (ReplayFast.packedGroup 6 0x116c175818113be198c3238681129221144d28831085e21262ac8c549063191c40c48238df6198c1da971b1686128c4d243b588b6198c34083b506d624fa124c3170ffa1ec402787bf0491203e75c85f91d4d092601481610df6203c12480290df65e4c22d82050382071465381d12c923ae40eb8dcc9033116cb4541ab8152047c0d5888f133211c2407c6630052070405981c525262c1c5c08aa3135a075a3fec317009e1ff43df880f103618ca407d02d0cc65d6c43d83db0fad1ff601486fb062e013c3df97330052058474784430ac22dd40e8887d054e5d6a3ebc5591d0d0c5e3fe8821021e1ec402787fd00521efc3eb8161101209263b1810904920c5a153c7630492042415382fa8faf02cc40444d389a61c8c2914791a452087c56e47338c9219146174719800e2eba2fdc55f0bf5013e12c804e8e1f198c5b987191929013e0278ed3009e178e2af8ebc896746748c2818113bd12c64a0887d2b425e9a029c5790ce21324054851d09623e8c4e1404f89661ec44e087d7152e203c40c85eb197600a437d8ec31d9a603c2fc8ddf1d62132405485230a3a1b6c25d804f00a6178c3c8870f0e65206622d80290df65e4c3848cba901f1ec422d83330052120c21784790abe23848ce91850302277c29944b3821e1ec43eb87fd1a4e30dc21784b29013336c61b980f1a2d1ff60878d088fe7001c60c47d78f7e564c3eac007180e1f262af8c168f7f564c01447b98f720ccc1958cd88f73341c1978cd081ef013c07b80c713c91ec60608de48f5f1fbc5be43d38c921144331893f1282467443e83d28ddf1bbc77243d3a30a08c48c387c92f4d0f0e06f849081830f8408780c119d20f0c0e683d31c3a163c2f68a2b1c2d0f4e3df85eb0df6385c2fc83cd1c090f0e0e687bf0786564c70e8c6d2b0a192422f97871be60f4c175441fa6761a4440743c38f7e564c37d87b10cc60fcc340893f233a117cbc3966d0fce06040428ee323ea37ccb34959a81830f8408787af018233a420f87b9103648bc1e18e1c8f7338742f68e17145656146f9441f9bfe208437d86630bd6385c2fc8e050f72564c0548c6d083e37cc1f481a503f6050c8c387a987b621ea20fd59318da02a40888e170c8a2994229839d0316238420f418b8cc64674b34918504620accbf4818b0f51107e20f83d71a8a1cbc54647b98cc61ee4251c3db11c103063d7810f0faa33a406088211bfd03061f08dff1c3a128c2288663040a1e1c44382eb00c6063c6f98a2b1c2e5e1c59985730fda4fb4060873f0eea25944b788c110c2158408547d5821e33a433185bb07c21bec5328dff1c2e114432288212f0e1a0444382eb1282018c43e959318da252c8c397a7026a2af40a880bd07351ee60598b5513c236423d8c6490c8a31923d7ce230abe383a026c42d00991ea601b80048ec3063c84d4753989a0ce4635474597ce06cc7214741805e1c963f78e2a8467209c24281e304651c3640e8e548e0748bc0b5843f07ea28ba2efc94113a90dce2fa8bfc821f043c1b993cb2b7656e42ef46b389de2da2321c9cf16e9188e2f68cae8bbf1fec11c802e8aab1fbc5b4448b800e2ff21b9c10f000e4f2c5fe425d800e295a087c10f1bca20841b9810f04ba122c9ca819503365c142d68c3c891709741b9810f0c924e54b8281950336122c0ed80cd2f4e21f447189a51a55076e8fb841d272a04aca9f81da86e70dcc087c10f0aaa0f842d9d5bb0b1f38742778df28aab56e4014450b9e9e2f2a280c09d026512ce3308544834f0cac3dc410f84ba069c0879501096656ec25784b30cc210bc2a28e8109de56e476944b3aa020a14330842f0a8a001c60e41a79042043c36097af2a025e4c3b18443000e00a460c8b17209a1fbc0d38bf2895f32ec241c55f194d05b6216832b2825043e410810f2b2605b414bd705189505b6add816d1b5e13bcadc8dd882db603c73784ef2b723af2087c82108de19dc2418297105a48bc257816d021e001c60c8b170c362fcc3fd87ef22f512be33090a30a8a32ea14bc4830cc210bc2a2820f089e11bc003929d10620a5c60544838cee0fac003802917a22ea460c832b14ea3cfc5f987fb162e186c3f7914887d7001c1f1cbd1301e303212ec25d16aa097450543e1800e2f6a1e1c5ed1c2d097612e8b5f06fb15847224373800e2fa212ec46f0cee097477b825d06e60df41e189c087ab0ccc10f43c381665ebc69e95930ec61fac32f97b10886113c1e1842f138e0f5c4ff928504b62cba1e1d593161d0df62278a7d2b260df21dad7b1043e48a42168afa86fb2c3c7748297170d0dce12e82a1800e2bd212ec82104ba0bd44e09593106a5ebc198844f0ac2197c65382a11d71097612e846f124d097617a86752b26428c31c88e310fa0dcc2b0825c86e7272c8518331089e1bec3f1922f02d659ac3f5856b06e6047c3d0865f245217ac2f98561131616d4753850b0a990de66e985f91b850dce65d918d1bbd0bd600382b18ac23032150c5ed043d0a160038ba884f31fbc784892b16f5099632488210bbd08867848b64843f192453d420188a22a820e3c669031e1fbc1da40bf80ee2c8a04ac015002206fa03bc4f309fe1404801405da20e13d48734059813e024c0154041812a111c05f80590412017416196b508d601047ea979d063e46f4070870d04fe) (ReplayFast.packedGroup 6 0x60443e81f70286461c58743c9809a048c084959313f10596331845102121becbc989c7085a34ea026c10900621becac9802d07e60f5c941873302c900c6084802d07d20fcc1eb92830fd6110cac980310bd601341e4816b2cd61f8c2da8f350dc20e6420d840e879317b431197210b3239d2026cc370c920592018c1092b260fcc3f5865f07d20f5c026803107922d8422b818f0dc60baa1e4c65f08a2252c645865f031e428c34940318fc605ac2c383f307d207041af89b1219a431482f8feb2ec200c483d813502aa20f44bb869682cb30dc58e8d092246336a026c65f009a358432f89e308a20bac4e3818f02c901366618cc7197a3304226804c82d3063c3494165885a34b2016c109005a07fc8d881fd08860254084816502d24a0c2568ccb07920664260c0f92cb10f266bc85ed2b0a35521cbd72d0bda561473a409586a254ec0cd8954805b4a0c08485eb005a564c25686fb02d659ac3f181f5072e0254ab0402d8982042433b846706a254ec2218a2b033625541b487db03ea069430c84dd23ae0d44084953b03362554b29802d26664fa42338301038219dc1e491eb0dd60a2c4168ff912e242f2260c5eb25060424ac984c10302047c91797931996117c17544c182124a0c2f5959303ea05ac256d7931996198c340894110fa12b469d419b841a131204dcf3703360654add846b0136029c26044ad989656f4597403f826a12b447a803e877b19144ea857326e508ae3f586772e42188c2f684530c924fec9c88dd2821308ac1af81ad054e29fc2c1822b06be06b41538007077a19dc01481090e925ebc30d8b170bc90a9e1af81ad04560a9c1b7889e854f08ac41a80070bc108ae115881b000e00a41de8821245e0a04a5f8bfc8503306433b861b162e2ecc3fd81b90b161d845f9422b80520a04590822b0212001c1de835f035a5c9c5fe82a702e22ecc606867d17510a9e084800704565c9c0148bfd077a3cfc2f08719054e301a140c281045605c43ab4281877a08ac79f828087872fac5cd8f4f178d0a9e5d18bcb07862fb2115c109000e0d7c0d683bd00522c5c3ad8bfd0eae2a0c2298bb3054e08ac59997872d360baa153c029054e191cbc3858b18311d6e0148b1706be06b40848757104e578a3abc661000e1ad4340894110fa14ea2f2c1b90ff61784841802f17da0e9c2f247279916124c62546e38c92325a153c00700520a9c12446c9a33e1ada200c65f00521002084c0290212160ea5f80070052142e2f08c188503001c35a86610d02001c49f8941131e21f414082b50b163c6215ac0290492142c5d14281975a2e4c7a78baa84ff1924ad8821284c30ad415b827f0792098415a802b27064914140925f144a160c55d45f58bea178235ac6490c8e2e7a356d64d12811a3627e90e28c3f011cba64261813a09822f2cba3122a2fda2f0c5bb0ff6162c017453b8c7e3032260c53b0ead125603980ae891b10d4324821487d71c9c396805a87cb196c09f8eea877f17942f043bd86be4a0c0d641d38e224cea0d6c04f0f62043c0e98007035a206c2dd8a572e4e2c5c5d9845b135e304c3d78bf2858317b460241ad800e074c02787b1021e0fac51383e506a210dc2dd82c10fc659acb5b83930dc6187c0d687671a921ad43fb41ad87ca0d4423081ac858316ec23083e5077e0b045d98b17077a24fc4ea8ed717410ef61f2835108c24e62160c3e506a2081ca80868d0cb60ef48f095772ce64f4c160861e877f0d445d99399127e27541df848d02e22ea2246cc11280e2bca200c681279a157c60643eb821e013c0038bb32b0a2fca1dfc5bb1dae4f342b593e485831ab499d428f94c6349a0e9c48b1042122c003828f009e1ec40878bb303a656145f997af02e20fac5d441d38b762c5c2278c130c8a2754ac2968b12c624fc54f8bf3085e10b457a83d717522f440e9848d0cb624e40778a1483a7074c160438b912a3002153d58517d50a3e02785bb021319dc12c882d0211021e0c78bf2809f021c02781cd01d61fca043c10f009e03ac043843727ea1fec01785e30eb5021e2378249010e3062086c4350c92198c102876f149e23749cd8993068a060443e8f6b077d042691786c881d7013c075810d0211056607c8561161e2d0c06f8f4f205221ec43e966908022da2086c1cd0219042602780eb02120a9c08641098f62125402780eb021a0fcc21b838b01664fd48eb80b90836107446b815902120a3c17d438b821a1becac9845b07e613042af8cbb0716198c323887b10fa46744a0822f0d0206042ac85eb03fa02a418b8ea88983191c2b0855f136a2b0224ac0eb021e2b3a075c029009e03ac153c81b13e103ae0278029039a013c01487b1054e3b0c37d83f301d65e4c53185eb1262203a1e2cecd062f17e475840eb82c20594ab180e501d6095c0cc808f03e90a9e01482a70f62564c18b86fb2f250c5e0598317170a130424a85eb079a2dda18bc6630e5215ac4448a0110fa0f12153c10f1a2d06ce04d897c83570a3458e404f83561fac02787b1054e0c5c0d988210f7e1edc6bc47bf9bb2564cc078cb4836706cc60c431783563a6a153c1ab1d7909260038c0683571ff441083170ffa1ec4014804f04921efc0b0844303560a9c41a41ab8df6191c2b08823106217ac0d58855301e0de20d5c44308b6198c0d548318c8e))) (q (ReplayFast.packedGroup 6 0x5cb476b8949108a03040fa89a51a120d7c016804f0b76043c007972d0c92030408481cd051d003e1af802d0182013c2dd80a3001e17b40789721301e3ae2078c35f005a013c00785ed021205841f480a3088603c406081cd021a3b32007c161073a028c21a835f005a030415d845b0c92013c7c28ed705d604144a0818d10fa2c6406d97870fd2003a0b0c35f005a013c2dd810f072e028c1af802d0182116c0788649009e16ec08486771dae0bac4a089490302063c43e88451e9e542c4d281431cae0fcc0fc40a386be00b4060845b0c92013c2dd8109014605840e687091b7505861af8109005a013c2dd80a302c2030422d864905d6060432f816b1b760f546ef416b87d20d4422194b71dc62aaca9985ab0e223bb442c841e82c30d7c016804f0182116c32482eb031e36ba0acc7171f5d03c61af802d009e197c2dd810f02b25cb40788cda82b31924107835f005a013c2dd80c102b2058411583b516e905661af802d0182013c324815904c204241f4835106f10566107835f005a013c2dd810f02b25cb476b894110fa5decade8cda82b31924107835f005a013c32f85bb0182116c0b5815902c234f476b82eb1292063c42289a516c10586324820f098a258a0acc35f005a03040278161021e209c0d5835f02120fcc01680c108b61924107804f0b76043c1cb815905d6063c5b141ab8c9216ec1cb896282c30d7c016810f03560d7c016804f0cbe16ec060845b04c6058416e849305fa34f410f44938c92083cb90870f12c626dc5b6416184c60d7c01680c1021205841f48351009e0de623084350b7619dc1bc93fb065a1aaa1bcced7273224fa131c35f005a0304324804f04c316ec051896316850586107835f005a013c32f85bb021e03040b0972d1dae250443e81f52b665dea0fac35f005a043c66d41618c9216ec22d816b03ea05845b441f58c9216ec33b818f05d605849fd416b88b616ec051896305d6063c59a40f1ab662c7204ad2fd2f4d00b60848095145600b407881f4805b0254084802d03ea05ac13180a707ea110c917966b1e221e843d2875f0ff6106cae4826084fb449c62441f58212025433b81f484c70fd41a8827d200e54ec3e2802b05922d3a0fad55f2c5505ae08486fb012900b604a87e3021205ac01683f51e22520c29b841b06aa098c0fa43258be632720fac1d50649051e0ff81f50bd65dfa08fc451085a198c34089c7023e5e5449f411f885a198c34092b312da0ce474040958212564c941809519b602540a3810906f2124caaf84c1168602a469d877f023d124e04a83d39bbe0c5e2af8dcc828f025462f86630c921a040a380950602048c6e98a5107a5051e04a83171b75025604a8493250602540a384ad0bd64a0c0a3972d08a6345c7a7866110f6263c2ac84711a1912b694197f9128221f47a78d1689274a0c61b43219e9e07de43e89412ff1059668a833903ed054669383611a2d051e18b8d08812b051c04a81510e4e0e740b281fb93f22c3a0b2c10910aa02a43bf80f1023f047ca074151812a32bc04a815108a210b433186452fa2271c49f83d712da59e46454095812a059473a84931ae90596256809502ca17acbac858282cb19243318681128221f47a78eb8812b12b40a38301096617ac2f685f90b06025473d84931af102560918599086a110c08484af07d20694190809502ca07ea257c6631cd212bc7374599805a124c5b44583824610d4324810906020f2443d8b192a163d3c06681430b0604b40538d708b070424016898316fd12ce0918451086a192433182050d022504b2483d2895f1ea47a744ad8212557c256972b2e420424aaf86630f525d6a256c6490212557c331975c879319240918451031608fc252410b8246192422886630672449c97b88e111c6467443e918504622c64031813501b603440aa810b10b621920a3c147095d0c5eaaf810882a30424aaf8c96828f0f240a38ecd02461144324866306020ce4893836125ee2384471919d10fa46141188b19026a036c55a8004828f0f241808109095a17b42fc8147062e3b4c7618f4f096621ea0a3c12308a219243318339224e4bdc47088e302a2051c8ce887d230a08c458c8181000a2ab44ef8ad0895b10d432486630d024acc4a0833910fa115e7a78ec287930424aaf8a9683ef19842298790801f198c3408941127e08141758f852c922354031800e809b17ac483402d821200b42218165009a05acb3587e3295e5cec1cc841b2a09013601681090cee0134ac981f72e360f249fd41f7809a0424016844302ca4a0c18097b1163a198c340894110fa2e2458789b916862da42468b1908ae051c0a881f6889b59b40028f0c809b0424ac9810908861134026440f8c4632d20b0d5bd10f615ac8ce8ed31f4e3a02051c40f1bb1013608484ad009a13140b0802d0b06028cb954583821200b4256804d098a058409180a310a91316b9087eb0246188a026c44325060424026844d1a1112b608495930212557c2568663098a56cc62544c5895a130662f81231b7512b69418cca82cb0d441f48164889b0fcc93b440f8bda374a1e4c1610147130405141f785d600147c24165812a5992026cc370063099466d402d821200b41f9803116ea0424ac986948063013433181090062564c01683d708a205942f583c9168610b423b869311c6) (q (ReplayFast.packedGroup 6 0x54414f81f7064e026c10c8cd51a1e603c2298ce31e420f64663968d19f10866193809b19b6598443e88e30bf22694674877f2e5a4f5468641f78e6608640fb839682a30a7c04d815119b50b563dc87d084fb026c00785eb2f2609f416a8d090cc61a044a0887d060636cc1bcd6611b290c0e7a7848d1d12054c71642d5992e09f61bc827d08a25e4c33185eb0856271c9598681128221f446f82050606598410a821706c6374c16a8410860709f4bc985eb06050de62f5809b04325e4c2f5809b053e0de41cbc6611a1e1a044a488851e9e33521bcc5eb03ef07dcb304375934a33841b08ce6868b55a44bd84672b910c9e04d800f19e90c0e228866308561a044e3893f12920f64422968b19160c0c636429f813630da13ec5eb01360864331827d0c920c9a13ec4510cc6003c63a8c4f0c8a5f44216896d2d16271c14f893e8433003c6128733199e198477a845303ea086413e8b32834f1144331842b25661a0417589c7129206041ec8845034d0c9e2588680835706ac4ee8c3e853f1ec41eb967918dd09f63d88ceb0ed2569465f41a788a2069c13e892d053e3a0213ec27d18710c0e21597951f81030e9088ee88137030c04d82c9ab721faa0b5c34707b22722061c16b2a8e030a0b5c16b05921584add84ef1b4905ae181816b2b7a158443d898f1e1256ec737430393f2026c58742fdab7639a2169c21119150b2604d8b4282d705ac04d8b0f0566080c04d8f0913261ffc9418b54856756ec5b4428f8be62dfa115c00f18f907d6227822a8137026c0fa898905660a3c73042b3a796395a147c55f2d2a3a020fac09b03ea4a0c13c828f131236ba147d5b9301e16ca13cc9891cdd07d606185c71312322a04dc0c32b72171c13c81f50cfe56e40078e4f013637620fac00f051e31dc65081f50abe3244b4a8cb283eb07d4633428fac4232d213cc27908b23c244c9828f04064a0c08783470866211c9e58dff057636ea147c2790186171c24442798fde3c244ca88cd2506043c282891881371924101845907b256e41bf82b31e420334704809b025509868938f4f1c8508ae195821e83eb32d4101837f1bb1074e215822a833b11ac10495770cb656ec22481571e3e0b24213947d0fa6215a061c0c3033a56e48f084490cb63c7c063957702ae082400786770cea4f2c9ca813f07ca528c34d8f330f424f7a0cec6370185028e0518b548187030c0fa819d1e564a0c087843304c219840e98db31bee56f4ad9845d10f6159c2f5898f08e23a120e9c6610c92114c1328d890c720cc44709229131e159c2f584711b7906760fa80c3033a074c36295bb04f213bc6d34279ab7a21ec4c78f091ce9074e941810f03ea080c061819d169a2e340e98b3c84c3030c0ce8b8883eb32bc061c19d03ea030c330816b2cc221ec43e898f12822754be885eb25061b14795826108e211746ff42619e565caa061c1f5040619140ce842f2506043cb30815310f621fc43e898f118e238c4a088cf13aa1fac0cf866108a65fa48b88ef525ee27441eb87e70dea17ac3ca92b70ae2241439f826108d20f3c1a288d501860c0c3ba896512d220e448b82d30fe21ed41ba4261885e2da413286391b010866229842f040624fc4a08949131e21f44229171042e4fbcaaa83a1118907d6add81f504323cac64b42198c8a0674330840f0d0224fc4c787eb1e12322a0fac675235e1984941810f08a610ac237819d04c2314c23c88e1131e08643f5864503ea17ac502426188a608643f586451602198446781f511c217ac2fc898f08e22c1210cc6450cbe17b40fac42b08de48a44e38c5307b22c020e6c3ef2b1506764c481f5250606749e595b90406043c0e68e711b9e38441bf8e90839b080c0e682111b4e37b4c078e6a84233c248c888ce83eb4a0c087819d131232140fa95b9195107d6784899b108a233c130419d8c8a4a0c08781f52cc210cc43e88e3128208644ea810f0c8a56e4229827908ee46bc0ce83d70cba1a042f585f9042207f40548d6484f3233c6f789a51b5107d6adc898903ea32d2131c3d91915073694189891bee39640e695ca84c34f2c647424b865608ae1ec887084334f2c007821904564a0c8fb95b91312112c7458db51bf2285c72d422b821e4e0471742198406197c2f6857302d6054c4c49395030209e472b8da303f3086443d887f120a247c19341f5a72a060413c9705187d074eadd8b65090208820e6cdb30ffe39620d5c32b1871069e0d3875282db1fbc645416ba506043a0b0cc8b021b063c13c402d95563b8c0e99256801f003c0848d41001e04341af802d021e03044048d171a12157cb938d26821b0d7c01680c108b6003c02781090fc659ac515874b021a35040b0816b134a0cac17188e104964674a418fa707ae322c7908e6e82d704245158e610d763e9a0b0c35f005a013c084800f145656146d7410d8212003c1f98f1108365752051c9a51685003e1af802d021e028c00781092b2630da051c1092b265e4c1af802d009e16ec00781092b26103c05180c10cbe1a044a48845021a269464b410d801e0424ac98c5e81e32694473816c81470d7c01680c108b6110c007804f0212564c0e680a32a665e4c1af804f0182116c05185bb081e0bac0c08ee3155616acb0d40a38b76103cbc982eb031e322a007c35f005a013c2dd810f001e) (ReplayFast.packedGroup 6 0x59612f800902ca09f415f81ab301e10bc32387a72f4e0334acb85591a6106ae6c886471e9e21ec43e919d131e25040e891852ff206ac70e41d78f6210bc33184530f0e04440e08f4f03ae21ec8ce898f042d0afe3238c6d057e10ac424832b134a4acc47083250ab217ac3018c9a857f003c2ac8c7084fb003c0e28ca70c92383c40c8e4501a237320b2c25f0136059413e87830ab2337a13ec5591855059604d816484c30d2c126425f809a009c115d6050efe25ec2a8801b0a621c4c16641ab8b8645c2026c04d1d42013454a41a78cc619243408a63034d020e9ef808325cd069e49f919d2cda250443e8649086a123458c80db026a042a0a8c6350c7a08b2085d19d040a117c120844c809b069c6ef8009009a054408581a71976003c2f581ab1c1a3d3c43d919d131e180c8c291710b86386a0d5d80f01a2390a0d3c31702a2120c32483610d6e238c2b2887d2f4e033424b8ea68217054402680090216069c6ef81ab0bd608ac18081f51d02097c0d2892d1afd097e33e8eba8457003c7218e4d0ab2014c71c41ab801e395476181ab1e9e21ec6bf919d268a24b20d5c4871d01069e65d810b82a200242418587062e10bc324830108a2198c10281110382042c19c86b725ee001647088e3029e05148ce887d230a08c4bd39649000905964048ce0817b026c68b404d801201340b280bd034e19243238ca4834f198c0d38681128221f422b8dde817b272c22886630b0e069c05e821f06c20ccc6c8416581360b5414f816519b20b3cb848d1482cb026c0b2855f19a5059604d829f06ea0d840d5404d8012059402686490c8e329462b86b711c2296c8ce8615230a014c0c08ca1031e320c49689e2809b059422886630d020bac4a08949030221f4422804d034e08ac46784571b5a24b469c422b801e09846cf41a7834e0e5a026c1650cc61a044a48845128221f422882eb110e0c042c381110382449c02681a7230e5e9c0a7814514a200120b2c09b04560a7c0b28cd906423452115c6490c8e30b20b2c09b19b60a7c04d836102c906ae47488df1dae344455b860900a502f633181c1110e097c34080631282252443e88450d6e013421581a72566461cbd38333029e051405e8a370ddd0136031800f07f628f48c397a7006e04d40aa80bd10d10026007827d001207dc0d5804d191e36cc744830310f646744c785591d0a0f34b368f190b863a42026c1ab001207dc2f6804d1d3506ae00481f70cc627dc0078681128221f40d58c8f060636ca0d5c009001e07dc33189f70d02250443e81aa83ef026c68441ab992e0c0c1bc419190f6062e8ce898f0a9659b2004c27d03ee00240c8818b0356070408887871ba6002e21784510cc659840a9887b10fa1e9c97b919d079225048c2823113aa0cfc031800b117506ae0078da0831706440c581ab03ae034470b82631d7219f473a4217a30a08c4115881481a3098c217864908a2198c10289a506561e9c47092f7042e46744c78241029e05140689185046220542e1810707364d3a131c20506fe07d2115c5c3057d07d621788cf079223820ebc42f0c9211443318205043e252c340893f128221f410a821706c623120d5c42f0f0e11443318111038259840a9887b10fa4bdc8ce8941065646141da82308317064432484510222003c0d58a731b3238f4365980f10f61ec40c5867d1c4906ae0e0800f035617e42f681f5301e29b40eb41f58c921e1c3d881f51e9e037c33e887d0922074471341f5885e192408881c11c6e07d4054821990f612620fac42f233a0f2410c41ab8cc607d4259419198be0644657416987b205a20c8c22b085a5e4c2288663040a07040d589a506560aec47092b3233a263c2f691850462018c1bf8817102a064446a8773074103c619580f10a860b8a0d5c22b085a5e4c33181ab233a238449f8fc1119e1a044ea85f918da08ac1ea83cf034a098a0d5c22b2f26198c8c281810356238449f88cf0d0227542fc8c6d07ab0f3c90c8c9c879f3114b468c86835731b48c2866308a208c4115842d0f0e04440e081ab076b275415fc98f00c6081440b88150dea0afc46a8191094a0e861a5930a857f0af415f8aa6835746140c0842d08a225244228fc12aaa233c1eb81ab125a098a10cc4510cc6461410c82308323081425288d506920642004c1f704fa5e4c1d08009076a0f3c6e58dd12cc221ec43e919d128246144ea85590302375c90c8dc0879f0f3c2af8dc4879f1144b30815310f621f497b919d11c60ccc8c288cf0abe361c6998181125a36921dac27d03ee5e4c1d083b51d9a5e4c1d0800908a2198cb30815310f621f497b919d12820cac8c2868113aa06042fc83cf1c06277c70d43cf88a20e84bc9800902a64bdc195966110fa238c4678663128221ec8ce91850382044434085f913aa08c410c81d10cfa39e21dac009085e114435b83610672238c97b887d0aca054c10b8ea3019a125a004c00f0012365c2af8d9e8013198c00780090d02395435b83610aca238471e8e37233a17b48c28acb1c7d0e861d08c570abe31721d0d793072e069c65d86b70abe23847a18a5b233a4d1490c4397801e31ec193c55f18e50866031856d1222002e42d886d00150026217864908a2003c49f89411292467443e8845230a08547e095550302050c1eb80091a560ce46a641f78136))))) (q (q (q (ReplayFast.packedGroup 6 0x7340a385eb0286041a07bccbb01ee0c9a0b2c6090af207fc76c85ae81ef08142af80f6821b35fc2b28d68817b001405e809b104e532c6654095814e0adc15687070e36480a03ec5611b9900c603e8031000a209ca658d3a80fb00c46ef8031062d01e62198078806300c4002809b087a01f44138095040e196c8f096cf2bc65d8caa48f33296e031c3af8759021a332c8228103070e163a086d6cf165d0256002807d104e00c407c809480fb13440188b910062157c5c340798c8a054c0834031800a01e401888272996009c4d54079806217ac002810d02ca02a4abb91e10bb6055c12b807907ee078c266852100fa1c1c3454079aaee055c8f082570bb602a40fe80790a39059601881d7078904360d3819702ca043401885eb000a07140fb83ed07ee085c76680a90862157c10c8e07116a39aa10cc6490722086210bc1d71d9907de0e28197006217ac0fb80a908be07320fbc197038a069c01885eb08be07340538d7303af157c40741cd8c92198c0a381fd028606048dc848c838b32bc0d3c0310bf2065c0b2810d000a06640d381cd07ee35fc2af81c4839b06ac4d341c587ee35c20d5d66110f646740c0966c834f04340b28197006217e40cc8cbb000a10f43318205034e0fdc62541a7886249dc4d38c6d034a23741a38c8a83333ac42af8ea6832f026c68d8005087a0a7c1018165021a00c404d85f91a4e34340cc8661032d06661fb8cca832f10c493b89a719d2069446e83471a01059601881651d9a3b1c2af815482cb17b42f18ed282c330c42f68c2e821b003c72a855f1c89041e33186ad0d0100c6002809b001e10f401893d9104e2edc9fa80b92996112c0b08107021a35c40b38c4a821b043468b41079c8a33d40b38c7c8063059401881070f8e14ca0b2c0bd022205940cc81971975066605e81650222065c2414165817a04440078164817b026c56780bc80a7254c69040318332001404d843d00624f644138bb727ea02e4225805302c355dc0f8910480a7003c029810d02ce0582086cc371a3633a450b8d0080a733d40b380528063026c0cc8031159e157c76980051d9a04345628e8082cf198c32380df1ebd00c60078199034e059c33181ab197600c476641ab8abe0662018c0df0061069e0cc809b159d06660cc809b000a345c5628ebd1d7204347374199800a026c007843d194e391475c8d171d7a4fd4b868e6e832f198cbc98681128221f4b3081a71d99058665781611969059e08881659caa069c63e40f7994a320c6508a1918c5014e63a8c77021a31ba002c0530ac200140b28b7481473a5c24f8e8680a73a3c002c0051b9a05940028561168500160b380f700a600142b0800f032e157c5c880a311c2198c1ed97aa8147233c0518b2f16d23ed4bd541978ac22d7a0b3c00501ee026cb984005800a03dc029842d001e0144abb95d323c20394154819902ce041c22886630c8e15640cb89c70bd624820cbd4bb0c5235a20b3c00500a603dc04d81070ab23432068c66101a1041eabb91e10552023caa385db0eed03de029800502ca041c0b38f7901ee268a083c165017a014c4878107101e198c5c384a313c105964a6800482b7031c2ea410788a2198c21692b305d61a044e38337030225241eb8845020d05562f68eb880a710b404d866100a604443f588a713c24a4c2b088e1233a263c8c28fa7030245c43f38e0f1cde07346b8405382aa1fac0299585170e191c2af81352f562e445b48b551f6a2cba0aac0052a8e001404d842d02aa05943cf80050cc255dc8f082a9011e056c01382de82cb243c04d800502aa1984abb91e10552023c216815b0bda17cc0138eaa82b7114433b82eb138e06041eb80270c3207f20aac661085a234cb96868112922114abb91e1134a0aa469084ef28ba16e46808ce90fce0f5cb7d413588a210b44d281352d1504de228820513aa15cc2f6893f120a5a2c4438b3328ba0bac294852b00c61bd4553413583162382083c00f16be2cbc4678b692d1e028a068c453138d025606190248013065c0ad40058012001404a8b370ac236c204ac009000a025407c8b7501aa40244a285612e9602b46ae403182a609fa002c09b012a00140918030800b00245a181350012041c04a800f026e10bc324800504c60344bd38f4f0a725c3c3798b26826f19245ac80d11e9d04d600481351676157c5a04135820e0254004800f026a1924002833901a22b045c2413596ba0d845ac40d18cc621ec43e919d131e25040e8918522e21a042e18b8c800b1144331842f0c92080c95992f708f2034400241078136002458e409593f2025206dc561185902560048b0e80a7026c58e40098012003c330825f03ee325c7478dbb08be192410284351e9e21ec43e919d131e09044a081d11e1a59b478c95650d0237fc08381050dea0c3c3b883090b8623542118e2f06920982026c1050dea1dc4126400984be01340048165015206ac06d864700a610bc09a87a7012904d60eb8d9080a71854029866108a6003c6368c5f0c8e0814216832b0576269495988e101e246744c7823b230a08c4031810522e2559446a86f50b861dc409b87bb049a31da06dc1ab09ba114c3c38587022207040e28ca70c92383c40c8dcd0c920cac4d292f711c2238c2b6919d10fa244c8c297a710ce04d406d80d102a906ae04d880919d1) (q (ReplayFast.packedGroup 6 0x3be0778099103602e209bc029183103be4f380ef005203bc04c835f1036523479593d9048e2edc2258d451996081409b8c4b086635c46ad901d1a7504dea468f391e664784abb96970552078c0f888a481df03046bc40999042030433b81ad1036026471a804f0efe142204cc0c10d423a6c33b81ad103602640778d09026e195ca7b975b10f64674b3681810c1215e432b89df1352530c403413781de342404c8c97205a03043508e9b1d2e06ac2ac89df1d0d03be06086a12b723a6a060c81b0cee030407794ef035903be40e80c101de13540af8a57021a1c3409b86491c465dcc9e589ea82bf207440d8137291a03042778e80826f030412c41358bda513a08fc3e906a2110c48087e12c8903060608247000e030440d843d023e52349898bc0823f0304b4a80ef023e2fcc5d9970b0a75047e06096951036532c66585bb0ff600bc6ad88110ff1030600380c110422ff2060c8211036047c91780ef2f2616ec74b9721192e15cc060863305950306101881b245e3a5c8168443086a156406f8f4f1d0e220442180a9116204d4405862d0c625514060845d057610446b083f505d104d67a7887f123e1f2c3ed87e10b22072c24e966702761eb208fc8210916047c09a881b0cae53dc30a80a91ac21cbca0785252f021dfc79695ef23ea0fbc15b41359d0e1564816411f81de16ec40d97211d2e15cc64b811f05965d143e585951c69047e0778c9704063a5c2b985bb2e4240b44fb865f1c6a054c0fc40f182122fa433b861b162e05e4609815320cd03be077825d01de206ca80895081df206c32d85bb01de5a548f9859f276602e4003846101e20a1c14040f183da04c2077c8210133122c8f09577205a0aa441b88210fad002e0058027010f001c606400b8016001c0138aa4809b001c6068ba917a2059c31f400b804e00a40038c19009a002c4138099004e00a400382290372162c3fd808721390136013800b104e10f498980071781002e013800717fa009c0038c0d0016009c0848007009a03bc2af8be681df009c01480070f9210ac3238099000e009c077950101e2191c0038027127e1002078d5850316034408f877c81df009c00380ef032e0742077c0992b0a001c0138a7f0abe2fc2026c00b004e04240148007009a1d240788be3178a10b407740f1804e00a4003842b183203be3c386470132198c00380270222561409b877f17e61504609404d8016026401381090052001c0778b9917c656145ee804d0cfa2f12077c0990602009c014800701de2e8c0fa8bed009a19f45e540ef8132001c0139585009a1dfc11597530689013653f8bf28017002c32d8099004e04243318007009a09340778bd517c2302c215854481df009c12481090132198c00381110c8e03c42af81350e8a2f3c21580ef08ea039c09b8c110ab20e2c07940f1804e001c2af8bd8809b009c0038bfd0016026422f80270212081401480070cee06445eb8be3039a275c2158647103215645ff815f1796269415d80f111c246744c788d5230a3c348b8956506960d24031804c82bf057c41d4191804e001c606800b0132009c0038647032204d45e8865b005219dc077876311de11d417c8a0910d651dc81586e9162d064601383e08017009c003800b049a009c0038231004e001c04c8663085e2f6c2a28c1c8017009c014800703222f5c5fb8ba3039a603c0058bca8323009c04c8007001606645fa8b9d17923d3c0b3c19102cd0666013800b000e2f6c1f18ba880171e1c04c80270212001c08882d117fa2ea45f4800b18261ba45e04099804e02640138007005206620cbc027032e001c34e8400849b2fd42af8bfa849300a43ea4231973e07462af8ba6833326242854099800e2eca02fc98f00be55944c3980a804f009c04c412b9a4e157c68b4099825602640cc412b813215642994099800a08c4002824701320744002812b1a1a3814743842f1ad21e9c3db86e9230e38ec0a98eaa83a31b040024099800a08c40028247000a1b0404c824d025609240e8424d8ab23a3a124c7b10c9210bc40c85590be6013c72241d1800a33d43db8cca81330014360812b0c92092422f809912820744b3e85591d7902660958433000a1d8c2238649040621f42ab9059019a0bec17c82b92412211c1b1824d01323a3a126c661025610cc1af80051f6629a43b48a232f1d09262ac8d168257001409580272ea908ee1f4806a84630b0c3bf958f2e0a119cab4412b81de3b7409542198666074a10bc5ed0779082e40f89cc83ff10843a141f78cca0eaa0ebc5bb0471041e2228106839b00a412441c5950e533a0d6c2590631069e541817c832f001c35a40eb8b7603aa0b2c20b0a5d051e3d88de2812b0b4404a410d86be06b2027c35f009d03061af80c081cf039c49140078382001a083c20712e903de21f8a2e8063111c42f4005800a00c404a80f7087a195c41393d927ea434440594cb0fb21f7ca5a81cb217a444c1838d2881ef02541e940bd8e7243c204ac0bd000a00c404a89c1104e17fa05ec027012b025405e971516fd02f607b80bd0ace025459740f7812a159c2b28b90817b5b3c0024095ae0a02540078d4f017a0014aa783ed040a209c9ec90d11ab635143ff8356812b0434053800507ee02f40188f39001e10f432b95d52a6649dc22580951e5a059407b8649086a) (ReplayFast.packedGroup 6 0x1f4bc9802d0cc21a044a0887d0052001c00480eb023e4a7c09b407d800e0264158807c82431da406141178ad62efa087d2830011026603e8099005a00140048735114d041e2778d00813301f404c806f005a56140674099805a0014004810700de00b4ac2810f01320022087c56b1d01041e2228207020d04161618467242e06ec0824107afda1dfc082c2c308ce485c8ef828b06b2072417b4099805a0014161867708ce0264351810704d220b204cd7ed0cb60b0c222820708ce059490b96c512ae0754144827680fb00b4005807d001206ac04c809ba7b2270204cc207005a19dc002806f013224fc04d978d16bd026e01689d527f25d0477a8b6e813300244c7809b113e2d7a03ec02d001600b4004835f00fa228404c84490cb61d8c49c86c306ee0b0c35f8c0880fb00b4005810500fa0d7c0168b8913aa24fc4c78af500121dfc224865b005a001404d80c38ec624e416196b91811026e0168aa880fb00b400589c080df00b4002802710690026003800900de4f2c03e406f80de16ec5ed806f0b66002203ec0c300de002403e8111106a026a061c0070185026e016809b17862e5c1328bd280fb00b4005806f005a01f4575406f800e01ba067c5611cdd025627787fb005e05b40438e7480df01bc9e5800880df05641588159018604440168005106a025422e86610012043c4e7842b0a8a0cc411288e111c623a4422898f10fa205c40a85610ace1dcc3b887e9139648a42e185bf0b7a329c10192f70aae573c120814f028a033c08b8121115614b437886ed12c22564479806f0eaa129c18688470e3e0d9c1b286d482b30564016800b054105660168027000a20d4004810f16ea08441594087805a021a061c009035a0ac4004804f035a2bd2043c1592cc10026027800880f3001c2b08bac809b00b40b08a99184d00260268009114d013658e800980f207d40048087009a20d40b38b55018637fa026c02d03325d0c0264199805a2d5463681231bfd021e043810c82cf00b4413802901f21c2c5c6410d80521faa043c009005a021c026c0050099021e00480790cc607d401697432f5e021c3219293024610ac63e40878dd22cba004c00914162d52004c00903ea01e42b08087005a158433180051e725ebc3218e4508564a4a004c07903ea0024150410580522e32004c449005a00140b383772f5e1b0c540802d000a20d4ac28f3916d2190c5af8255001210ac40c83a90bd60a3c04b84d280f3001c01481050332043403c81f90ac2069c0e641f9800e15845ea407995e62e34576807915c50666082802d000a20d40cc81f90f6231b403c8e1683f300b400288352f2615840aa8962833300b40028835020a06643d88b4d00f22bf20ccc02d000a20d4bc9845b005a56143318b6927f206645878f8505d65e1c5998b5f03021f9c1848ee3043e2dd2082c029000e1fac08282a117b6069e0168007034e15841608962820b00a43f5865b03ea00b4002893908be1f2c0828a0b005a15840818155121e3e12082c45f005200b4ba08d3d1f0a0bacbc38b3316aa2e1c5c489b900c606343f687e90ee204140fc41f583ea349c0fa85fa844b10ac31c421793ca1faa0fac8a103ea282a0fcc4a1042d07d601685610aed078e016800f106a04245b4818f05d60a3c4bf8b2e83a310b46d04079805a17b403c41ad805a1a6400240f181e22ea20ccc02d171227640acc87d0bbd04de0168c971a123a5cb908078826b10ac5aa85d72c79047e5ce893717e900a6016802901660012075c9bb16dd030e0168ce9024631b204cc00515e901f641a8004809f002c016c04f0ac200b4816404f805a0264779402d805a02642688a6e805b00b402780c3035a043c4538198809f00b40618cf527b2043a016c1d1035a0434ac980c30f62013c40d802d0c6601f2016c1d1035a04341f980c30f6203ac02797270132206c33b93f9005a583429e97450ec627b430c87db135e096c0e58291163d00b60e881ad021a564c09b813501861ec422d80eb009e198c04c881b02b23d3c43d919d1f4e08bc0c08b6907e610f408f8351262600b20e8c1d101860df20e8c0c301322d7a0d6c4371036534a0d5c2a715d906461048675272a189cadc813f818e04fa0adc70707a1030e0ad80c309a1056e061809914dd030e04c80c3124e3bca061d3d90185056604c8b42826f0264587413581322e1a060c3d90181030e09b8927026e282c06181372d9e0bd2061c1371036030cba186012e8a1f2c04c88350ac2329c09a8eb8818704dc17a881b018604dcabb80b903da200a061c007178204dc21e81910186332c79587fb005e05640b68cb482b315843248dcd0866080c15d95ab10f611546a940c393f25fdc444887d01321924061855680fb27e40ac807c826f026433b815b026e3bda0cbc2bb08a904de003843d0132206c09b8f2b090a52dc5c68c150aaa00ba0adc0990cee3bdc21e809906be206c0d58b8d032e081c32d8f332a921d7cbb1815b0449065e04c97b1032e06640d58835040a001c09b843d03222c3c5b480c3168610cc2ab82bb2d8506ae0038137087a026440d94b70d65066604c8b1c832f02645aa4191903652da0b3c6592df1057e03881b6826f026457a40efa42e04ea060c42b2cb9026640d809901de532c0608007026d03be07780990182206c6a7967b009d))) (q (ReplayFast.packedGroup 6 0x15cc333820508ce19542dd82070586485c74785850c96034448d883f0146165c74340d1920a149cb5740cf8012401c22484670caa16ec103874d1e3e485c06385852d5d01e600280791ca5013e027957680f301e42dd80c3800a22a203ccac500f102ce0028d7c8137001473f4099800a377204ac33d03a5021ea7b962c80f3002403c8005010e5a8469285dd1cfd021e0028009001e58b4002877f2b4a35f203cc735033900de0028d2480130024043957b1bca021c01b85bb010e0254a7980090ff655ec059844f01320cc471586650e4a01e472a881f0ede3dec4cb899b116e211410d8da1057610b408d88831f620c2a04cd57b16bd025604a80872af600242dd87fb0e810256043957b0012026404d80c3012a206c8f09549019a1d2c67a8faf111222bcac68da0812b021cabd8009012a5504679856319dd02560e880948187021c00480c31036554c04340c381760684abd8cf50662113c3338103012a3ebc63f8405111a223c1eb88b713320c54139940507a102ce0438009013755ec71a4099810e55ec0048b5e812b199c94940878012013403ec005024e2e3a026c0051ca5002600480051c420134004c0092aee055c03c91e12a8e112432a866f0b76081c10d8f1f273e031c32083e510a2161203cc8250951013602680790012196cabb954723c201f440d808680fb0014004846f08560d7c2dd95bb00165a8427288e1131e1994a9b4079801201f403c408783223cca03ed5770892001c232823280f30014b16804c809f4784224865b040e2172026c009001e19bc0269577100a14d2026c00f0012013440d84a8809b0134007800904360024a79878b05ba01e2026c009001e1e2c5ba400b800a2f32004c00b000a3884004800baa82002a004c00b0012003c0028d250cb610ac33392931f5e206c444954929ee22bc3a580051d823c046ee400b8012002c6748b5508a655dc0a19547009a57cc711404d8cca10ac40d8e23026a385c53291a111c2238c2b9810101fe46744c7818b123a08bca9b95651c1e06343f687e90ed6192c1dc402d800a3882005c009005a01340058d270ac6345a026cb1d0017551c2158667009a002c799954906be5704952820b1721002e33382052aee055c22494b9019a551c227842b10362e441998f7b1326266c422924b00162d0c05d804f00f3074c5b4404f8342199c102842b06be16ec1998f7b1332266c5c38b89108a192c2b9924b11b62cbc1eb866d0a4e0a0c3e194a2809b196cabf92928013002402696cf009e53d4037c0051a85013ea7a80052aee055c21d8827296e16ec8f086012cde06fcb678cc9104e10ecb6794b7009e040c00285bb179a1fec818818f1ab1013e0028b2a809b0024016803790521622016c00f00530014b164027800a3b2a007c005171d002e4578a9a80130024aa0800680132dd475085631d1d001e74f800580124a0c002810900de002c014800f000e041a007c649000a0424037802d004e003c004955f08be561411d8e610246078a014c12b005a0014084806f2b0a001c7408005021201bc0169585004e15ac2af8b62801700b4002800f0212009c059806f0012557c03e800b005230a411d97af08a61ccc0264029805a0014084806f2b0a003c004802700fa0dbc44f8c8a80170014084802d004e01f400580db15ed002e03e8005005a04240379585000e320c2af8e80800f0014084802d001e08ec0044005809e001c002837c800f2d7c002c02d0016001404d8008800b013c0038029000a00dc215815d0b72238c43e85f5012900de037802d0422021a002c029091600b4002806f0166075c2554029809e00dc014800700f22a2c324802d08a60f2c2dd82b127c901e61b9810c806f001c037802d000a111c00480370cae270449c86c301861f7c0dd4037a7f215840aa4029809e01f40fd4007805a002c0168661000e01e401486490d0224fc4a0898f10fa3f9457a95b30ac200dc5e84029805201e6016806f00f23b5c49f898f1e12021e0678b6880f300b400280b30ff601bc03e816d005d00de01688351e122faa003c661005a001c043864908661a044a0887d1fca155c82c8037028a0264330802d2b661924340893f17a20024233802d058648149418078813319840168681127e0024180810b021e2b92043c007005301f414240078012001c0168005005228d4004802d000a19240378ed7128221f42ab80cd052624fc33b8087105a00b400280090586111c2338657101620343ec878f05164a9c94f828c810f00b400280090c9201bc76b894110fa155c0668293127e0b0c22384670cae19dc416880b101a1f643c7828b254e4a7c58e4029801200b40028a35005200b400280070cae021c229844700fa002401689cb0ad62ccc0908cba810f01f464b402980fa2c3a003c07d2f2600b400380090cc21a0449f89411292263c43e8845012a3c24014842b08a651740688b330fce0f5c3b48087013203ac00283c281d70a4c066855705a502661eb800700120d0404c8bb90ac22b9a043c02d08a610ac23c80951e1201f40758e81067a08840438b0081d7001c00483410132045c573409988ce00b48fc8004805301f4bc9802d0cc21a044a0887d00520256003807d00de20d415a4029813201f40148094813302640758029000e01f407840eb805a002451a80048133) (q (ReplayFast.packedGroup 6 0x7e61ef814d09f506260c3818919fd074e0fc815880a3014403e81d280a307e40ac800700fa003c02880d1016607ec04c80d5066e0d320fdc1fb2d7600b20fdc42f03f600dc7e9888910fa2bfc0dd41fba35e07ec316881b00f107ee198844f288206ea0fcc00707be07d602681f1824e07b6020800e807310fc2139245007203b404641e3a5ce4dec9ef41e18f361e543ce917c83af1604ab98a43082a0bda046c4152bd500061d287b512f21fc40008985076e0232002c00519550106002804082fb00140be41d3800a5a82093c005024d074600291e4839b00147eb41c9800a3b820e3c00516cd06fe0028ce48377001476041ad800a2e0a0d5c0051911069e0028e28834b001473641a1800a399a0cec0051cb906660028eb483230014607418f800a3a4a0c6c0051c25062e0028d0482db00146ce4169800a39020b3c00517c905960028e4682c700147184161800a2e920acc0051835055e0028dc882ab00146db414f800a2ef20a2c0051a9504de0028cc8826b0014649412b800a328a091c00518f104860028b0a823f0014623411b800a35b208bc0051c15043e0028c68821b00146fd410b800a3b52084c0051b7d041e1ff979f047a4182080c6552376022a07fc14b0c9a17c42b98667040a08741d98a5881e301d426d40eb800a532c40d8fdb0e425b3c76a80051c420014b7240d1800a32e2064c0051b561fbc6ea405f800a0104029c05300be32d4aa08ed30177207c1b08ebc80bf014c02f94f329da049405d8203024a53b4a7980d1137e1994a76842d0192092c0e983391c450326a7694f31d0237cc7bd8993115e032473740d18cca114c2168de51caa38ac19582bb103e1dbc7bd88dd10e2265c1cf94f0817710b463e8c8b18da32ec40f824a80bf014c14b805f017655046938d17103e0d8205dd54109de55ac40d970501760d846b840bb9d0219f4761405f80a60a5c101842d08a6017c67a8ce90cca0cacaa08d27103e3dec46e8993133622bc422829d05c21e4c665405f80a60a5c21686672a8202ec32989bf085a19b4030871d00be388c1b88ecc817737942a28e54815b17042e2802e812f02a439c4053812e02b40298c7d1c9e3954217866509de15147158a7f1bc9014e00280410ca61b04a7c842b00a634847698cb51d8e19a440f80bb0a8a0f6470e8d792d7639ea029c0050082194c068881f00c248e42f5805301d60b0c53f812f2e0a04c4ab4808f03de07a4a82937b01c2106c973814081d7207c332842b01e2017c6368caf194e559c19985730c96127c4c9899b123a21142c9859106da492a02fc81f0cca10ac07585451c2e59841eb858f00be21ea029cd1b186e345c68681530ae6193424f85931236263c02994df14fe33a2078c5451c0903ae40f8665085602ec2a28e1681a3001421580410ca63b346938cbb2cc213bc7408a7f1c4655fc3d340bb8c9a27ca056cda1000a025c02080ad29da53cc05d8dd91bbe36bc10c8d90815b025c00280410ca602eca7c80050082194c66d8061015902ee40f8dde815b374c62f966110f6373432589f307ae0f6402f8dae812f0014aa08040811700243f588b300a101de05d87511d41014602880090fd6081c32d91e1099e551c03b808b1e665704a3480d114bd022e00487eb00a2133c03b93a9010e4784224865b07e101deaa38051099e112432d80090fd6183c03b8f332b8251a4045407780121fac3078051099e20b43d2872323123bac02d857f0f7a4aea028d57700a207b40f89547015a064c00280771d5d0146aa3957700121fac04b8f332a921b7c02881ef03c203c2068d763018e0e1a04bc0090fd656e4abb805103c2206c04b808701d642fa028c0052a8e02b40c9808700a200243f580ff03fa0694b5082b701a2040207fc0090fd6021c07f4101800a359a07fd1e10892196c1038f1f018e3f32045c08b11da1f92056c0090fd6183cabb80ff00121fac08080ad016504068f095d32aee055c44e80c70c1e196c10381fd0bb2148a07fc1ed2d6102fead785d480ef02fc03b868d09ee45b2078c7e50afe1ef49bb4097800a02cc00796a12d1e3a7c04b8e5281d70014a21800e81b7001496740a3814600148da40d1817e01dc8b084fd22a5033ea2483ae814700145b88b3f06562d4204bc005085634948528e20812b00147574087810e195400494fd0fd5021e007957702ae47841d484450446176c00487eb000a4d3426b809713b501e6002808680130024abd807c8013025400480790caa16ec10384492a8e55dc8f08f1f02ae59bc063866d0c825cdc2a74009801201e45af80a32ab601e2051c655088a11f40f78802812b20fc03c40098012206caa98078801301e4004809529a2055c0b1846310524714aa8893d0d1d025603c9541014601e4067800929da03446808b1d012a349a068c42b0cce05a4740883f1cd2156c73740cf814601e4004830103ae3984a769547068e19947848d091d2e071c4ca818f0ae621042e685cb0bde0bfa05dc33d066e377a051d54700f253cc0518b1d29e6349c41f85691a19028e03c80090146478405d80cf1afd02eeb5d8d7e814701e405d91e1014655dc228842b00f200240678b2f067a11e44709679031607c486240bb8012119c05d828924a1028eaa3800900f21124abb91e10286055c05180cf1ac1028ea798d091d2e) (ReplayFast.packedGroup 6 0xba060c09900df032406a81f10186047c020800f0182206c09b806f280e0692037c14500de118c161920510f624dc08d40d5808203ac00740c98e4202ca061c041010d03060f680290f0e10e4a5b801a81433c245c6409b82d62e3201cc7e32e75009e00b80388037006c0138158810b02140b1842f0245021621584330269009e059800b801607b4088810b004e0fd41fb808b010a026c06480d48137042c0f6800b004e02141fb811107ea022c06a802703da042c3b1809b03da04441b784470016009c1fb846d07ea022c061867101ea5acc40183f5014102161fb811107ea022c06186710d9a021422380c101ea5acc064846d100602860f981e701420d72064c77f04ea0a6419140c18ec6026e17c82a52e8d02161fb80db000d009e0f6810b2a9e009a033c02d065a0262013c11100a242fc0139017022a40da013c11101860144093808b004e021485f8f61206e04647f696a9018e2924003833100cd021685f877f04ea0c8c81b829b0345019e0938111022e043a013c11101f2021480b400b83da044408595b90fd600240ce80d1024e05fcadc8067004e193410a887b1196049c08880510016045c1d8809a80cf05fc22980c9024e044432b94f70182019c0b680511e4606ea064c11110360144c0881ba8183195c0bf95b929ee06ec04d940107b2114c088887b10fa232c47180c11e0e028c06483b0833b001c0bfc43d23b1019e0b1833702d9006e00d80c300ce00da0abd5d30ce6101c113823481ab03e480a80858cf603540ab401b8216006c020800f27b201f43348205013648b4444887d005a06ec02687ff126e026430080d080370104042809b030a08a4085807d00a2070417883f9258601340bf80d12ec655dc00d920082ff070410781490ef1021611481c11036069402081a9033a071c0e8812702ba0fe40d380c328fe2384471887d010a2b2404a817f010209c47f641a99036001c0078127009a10acb2f41a5904e042a0d0c1a120aa137c82b41a189ea13a4829412ba9ca3a02090c1e509ea13a484a40df8d4e5eea06cc6530081011e023813281ab03540d680df0241035606c80d50255066637c936e832f2e4440f8b74827f39540a4813e82df052c0d240018dfa00020b4d17909ea45a20a6c691256904262b18eb0817f2dd41ee8b6880cf0534104806714920e0c29880bf021205bc1a195a912061542084d577029902fe0338209149214c40a681ed02225d8c014406780ce05340f895b9044d019e0f6814d0052019c264865b089207c4ae1889927aa5a5c494826a80cf053432d81ed279600a4adc817d03a604440f88673041218840e280bf10360254799954901025704a34875f00ce1754ad79325036209c41fc8ffc817f56e40e28621029a176c32d81ed279600a40e981f1017e05a477589390f4a1aa489f81a9000e0cdc0844169ab720714310814d02fa4f2c0e981ed022207c4ae081692b865a5c0cb81af012a020434f8ffc832f56e40be814d2796074c0f681110ce63cdc1df827123ea3ff48498081034105a60f895b927961aa205fd5b9038a18840a6865b03da4f2c01481d303e219cc1048f3322ca5524ae0946907f21d7c03381b1017d05360a681ba82cb052c0b2414d829a055601481ec829b07d40a681690332570c94181ed08662bfc43d82032d2a0674086819702a90666ae1814d000e07b4adc816902fa10cc57f887f118e209cba287cb11fa026a0b4c14d279604d20a6d5b902fa07b40f8846f07be4a0cae181cd029a043c19891ca829b035c0a683310059045e0288453022e604401682310099045e0288453085e045c0cc816904620cc48e6924a846310bc02882311ded08ce23988e310fa0134b30802683330854326819884630e34013422b8c9a06920d5d401037505fe0bf81aa842b10bca00821502d2054c0cc41a98352454c27f9154835313cc27a9160834b10bcb79863882ff50040d2412981ce47dc9ca841d035206bc0bf952f025108961f395308447001ca868c9681bb267c06e4221988230ec60f86251895087e40f8eb0843b18bca0b421b887e093a083c179020d086668b8e8f194e250c75c42118a7e4282105c20b214e1b3c850420b8da61b4487441fdaad601020f5c61d016a135cad193dd25ce283c44c41e5a132137c84b41db9ac20f746ad419f8dca0b620cacd7909de356a0a6c42f106504fe72a814d1959014e04a805303d60ccc4c4881f033e04fc6018e6907ba3ab443884032d4d04fe17e8095033e07ac9ca819504da16b402f84430ca6207c02983330cde082464e8ead085e21c41eb91f724721b040ed871d0836079409f419fa72a067c60180950ca6082c0f5881f1312014c22781fd11c621f495c821107ba32749468eaa84233204b118e648417574c14a41fd9cd2207c53b8c9c83d74f2c74340898ca61a22029d3cb00a653b44c4858e80a7014ca7692b91c2d014e02994ed17b602240f5820b04224e540c095c329da194cafb81fd18d908460f58679041753b470e41fd885e38146f985fd14a907ae044805302fa207c2f8857303ee53b44c48df2811353b46ff4053a9da19bc10494f304da02242c393cb23ee4e54adc86c103b618dc20d841303fa212c91c948503d604fc0298dfe827f5dbc09f8394811353b40448e1683fb194c23f41f98be207e20fdc60b0799)))) (q (q (ReplayFast.packedGroup 6 0x431c3cd853f1d85005e0be81310082036491c8027088e007440682d9024a19b4073951105a20d7c3f183810fb61f8402c95f7039e03f402981d50106567c12d80f7044a005c0158de907ae24ec4de81d71f92447c08481810dd600f4128889323520684098807f0082036491c85eb088e203440d955703ba0174018887310ee232c47280bd0446052c74b40bdaa22114c23d84770f323d4420183ad1d01020e96581ea80b3010422382d907021f8c09880d92472555c073861d00b202ac287851925ce050404189892ec2045402fc05f21b1020e06c8041247204c422382d90fc61874055817d0082111c16c87e32a1a35d46258d79199603fc6b8405fa1aa40dc0e490be8063441c87290c7207e42dc8d590f0804f010406c8447003a0b6401380312a1a48e409881450b5207bc7a281790c3a0e241c7919501561074afc81948063009c02080d9088e007416c950d247204c40a285a903de01cc7a281790c3a24d41c4838f232a02ac20e82c327cd009e02080d9088e007416c950d29fa24d401380d9008253f422382d92a1a04c4afb92b900e609bc0bc8de90fb61f847df81ce804f0104073950d2a22036402094fd026257dc95c817924da09141c487e1071e03f4157401d819a0494020955701ce5434a8880d9088e0b443a5875d0eca0bcc1778021017a017c01881fd100204c491c801d027257dc0bc817724da014c065835f06a6009c122812907260f9c089846d06461dec4de87b3022e447c36887cf04a5007602080d92472206caab80e72a1a544422381450106032c070801d130e01cc2a8802b2c1e0c7450d401d9e8a0abc9a48195003a0b5c0ba40e1808219b406c9239088e5444a8680e72aae020c30e859d0b0e014c0a28f4502fa04941bd81132d8a082c0708549022e048408d810721ca137c878411b83aa15bc5a786f6820f11b42d5839d005e1ed43e689732352490c43784c72165038622581130aa20c8c409807508da4d241f38de501c237fa07cc747218d038618d8c6c810705142f5807f028605f4336805901564abc09e817907260f5c2b781df10ea088410c887d0c9e084a03dd61d023500c602080d9256a0bcc05e805f01ce111c400807b073200c49c1407b81b20104a88866d024a1d94400808305e602f402f817d2aae01eca8680e10262024408340cba752145c398407b8082555c40082ef0eba19b4a8680d9088e01ec0ab878f02a601040be95572a1a132c06580f907d6041a065c17d0156041a03dc17d00f60fe40ae95f700a641842ad80ca81071d2c01085b70c76020a02fc0412aae039ca8680d9088e0184a7e81512ad6251c400802b2e9e017c029855b1d1d02f617980412aae039ca86951101b2111c05e813529fa55ac400894700565d3c02f8ea0826b010406c92b5026e03840be80bd0082544476182f30eca0494aab950d01b2206c4008031027e16dc31d8134827f04fc72a403190020104aab844704360e64018835507fa1e3c04884d92742154209bc17d017a0104a888ec305e60494aab950d01b2111c0fe881b10025d3c72a8137027f04fc65d864f1d420f7cbf4415786b62e2c2d183c70ff5054e30e8688826f15f42db40fd940e5142041c22d010502f602080d92a220bcc3a5802102a205f407e81431d860bbc066866d2aae039ca868447247255ac0a285eb1036200465d864f042621fc43b813100fe3d140ef815300a618742ce8527026e13d426f815701c2024403a80bc82af286c9de844b1caa0f2c750415387ae5d4c02c979f027a0e4a0a8d23903de04c20a2c989038604c207ec14305de0494020866d01ce543406c94fd027205e407e817724da0d4c01384bf0896149c02081392a223b0c17980cd2a1a111c0a280412aae0364afb956b137e014c400849f072632b474a83d703690516020813901b253f40be95111d861d2c066950d026e32b43258547025226fc83f90c1121630d40c2836b1d0229fc635413994622004a644125808219b42238123024a1d9495784ba826f193c25c8212826b05440414125888e0104091866d05b24abc4d04123a5d2067c25b411f824e013208dcfef09d6438208cc45110f1045e0b484df09d245d208ac1db1781043e05f8af481df0a2c07740f98a3e13c402940f58f0e262400d40f3893e014a075c3771e36196410387eb042e15e41c196570ce214c42bd85e90ba2076206ad6b32d81030e0cd96c680ab114ca3f88e1131e0f7c3348a5d1e320154349403385ca0b9c01982bd0a1901560c087e700aa1faa04ad5570081014e04a8aad021e3a1c22980f901ea2dfc0298d0d040a19a406a8dc3085a3a9c0758eb1067215141b091270e9e381464e88e111c619b4aad957723c246744c788af019a0394786966d2aca3c64b3b818100c61da43b6876b0fce0af42a98527022a3aac30280f3105e030a08ac90d0c9623642a381390aea128206ac0531a1a19a407a8b7f021e3a1c04a950d193a10bc06a8e050a8a544475840d581ea2dfc04a950d00a634340878e8701f229fc3298e6901aa561460194fd1d59014e07a8b7f012a014c0928eb0821f555c04a4005800a05840b3815303210016002816502450426084907509be41ca084c4e909ea41c207cc0952a82087a07acea7021203aeaa0809481b710340ab40d591e2597a064c4b7282212d2061c7fb159a) (q (ReplayFast.packedGroup 6 0x1ac400687df0fb204ec0e585512c0609c44c080ed00ba3fd203cc17d23c2033448180790e9641ec0418187037d020e067909f031501e67758409014a580c0944053a3c255dc32d844900f224e4002800d0fbe16a43ec85a1146603ac12a826709b2020c9d2851b00a501e6007865b105a01e201ec03d00d22e4204ac7a5010d01f639b93b502b5019e39c80010e75013622886c9045d00b607a8028800b03d403e804d010a03440078051000a019c0038453046500163c3801b010a0344002817920c20ffc04a803708a606ac3c3801b10f621f44718473066202f4016409582c6063c0c596610cd221ec8ce80bd0e520432026c007001e022cabb80512d8e5d8c40d88b900760134229842b08ee23848ce8fd3006d024e00780b7026a3fb2027c04f01a101a609281291d8501060798ecc803f15244de801e806b04f45ba884d16a9000e00b8a4b05b1000636d86d70db21cac39680411d8600040858129172214fc07c90f301e604c49ce8a311d99000639686db0002000c151806280070104395872d1d8604a436e86d70db6000487390b12182438485090390dfe0c14069800309850006020872b0e5a3b0c0948b91021600d436e86db0dae1b6404980a7013a024415582a3273a30740718a3129b243a49ce90e30b764b142e98069214242c4000802e80d3455c89e915b2256446c848868505b601a44de8a3b22b1024e396872b00823b0c09481311721018e7f7810921c1010639681250db2018c02091c5001d010602080630db24712031c72d024a07b4396803d024a2e1c36b872d007a1b640318093002e0b646d88413082e0cbc6fa8b4f0d720c7a049c339002e3732031c72d0dae1b6c36c865305b248e420c90c921821e2409180f921963fac86189bd273900d639581550dae1b6440d93c48067025474d8ebd129a05f401a957708a6050c4a6955b0bd626fc32a8f41006604c403f88790856366c79f81170126187201ac035022e567c6bc4033826e1d3c21683392aee0514229814323c20334aad85eb137e044414e88e111c646744c788af05ce08fc690866918fe0464bf28063006504deaa08ed2806710b4b3695652ace060c3c48032823f047c7f781211fe9047e07b811e82670d8461b411f8246439208bc6550709041640094c281d304e46bc40b38a0e517c06484da813f51ccbe58132810f03b408b405b80b6439403dc0f921e1016e090810721c1013e0a4811e807700ec016804f0f0e006c233877f0621013e0de802d0076013c0598036809f118c0f8804e8077552440d8eeb0892196c0f88207001e021c01d87872e7e006c0e991e12ba655dc94480e902fa06ec02d8147037e04342158fc114ba23843f580eb1592063442786212bc2027a02dc2750dce041201dc1bd005a55247758449040e1e0416181f108c601ec09b87c100760754793805a827f0b0c233889f02f503062099320813f017404f80f32001019e033800b02160cec0604067811a04fc033800b005a02ceac080b280cf019c01b413f865a0304005c13f000e02cc00583372d760262004c0090fd505067fa81071fe104de22388011811002e003833d001501be8df813680cf01bc0a7806729e619bc941860d27c611940a0406f80de019ca79928302a220ac0a541518d1e019a0a7c06700de4a5ca799283029756e40a0c7fb0b1e00bc198823880df0444adc806f0fd504f62eb8dff066a3a82037c06f00ce53cc2dd813c80df1e2c033d28300ce01bc09fc02d0662001a033d28300cd04f63fd802f04720cf409541398fde356a032c73d00ca1be41899342826f261c1e8413580ba053a07ec0b303e64c3a029c05321e243ec07e90e481db048407690e2822f43ec05690e481ff0124064405381fe045c02990e081ff43bc07f90e2825b11cc471887d0355014e27c80528253157402941258ad2014a091c4f700a5048627a8052823717dc029411789da014a084c4eb00a5041e27480528203139c02940ff89c6014a07ec4e100a503e626f805281ef140c02940ed89fe014a036c6ff00d90206289808081cf207c24d406580ca0662070c1110201022e088808a81b34ab402040cbaa1e010205ec669117d01b603695e904f5011632a921b008a25aa05dced31d3632d405d8dd8815b13cc029409f8bfa014a046c7870035020e0569132810305f4309921e80f70b0c21c8463084d0176040805280b301240914047808220a405c4017802e03b42808046807305cc01c4047802e03b4096804707ae005c02080ed2a72555c538979e80af207c6844047802e03b44f7801701da011c0248132808f0104223801701da5444aab9539008e0be404680d900ae027c02c83ff0c3e200495a404781da011a02cc0530e72434c27a90d8807b156c0294017802e04ba018cecd029632ea015c0f90f1a1e7486540279caa0f7c750402583c20094864401d80f6014a00bc0270082111c00e82d901ce036491c8131002e0184a7e89470366029c0f481ff03c6050200bc1310082036491c8027088e007416c81250cda5434a8880170062302416182c70056143c95797010aa100ae0be80530e7200aa018c01702fa04c4013804101b2111c00e880d024a5434a8880ab00a600f4015c0310056017201ec0412a22036436380ca80631c5402e8797006213d483140319caa052465d402ba1ca) (ReplayFast.packedGroup 6 0x5402180448023206c06a80d3006e0044ba9808e80230f5c40d80b9002235fa01bc81b00b1002e040801300b600fc005800f0c3a05f42d392e900fe00dc65d807100e639540a49069020e4192039c5a70b4a0f9c1b44071837201cc03840378f3600da040c05b001e187403dc5a72aed015e02b8d26806300c460e406f877601bc1fe403f801e00fa033c00f00f600f2024c08b0112003e0e0809901060124041800f0003034c0004011903e3582007c1050106019c007801080f7013c0304029809e00a2023c0470222020c033c0d300250076033805a80030074000811e80930204024808700f5011e02380fd0261024e3f78e6e810b021404c802c806700cc3f5408f8c3a00f203ec09700590026086800880f7050408480f721e101e6427892e80e7062473c81851a3d01c68408107210901be23281b880c7022c2a64059809e040201fc61d0057035403c80970056004a01dc131025e01d4523402b812e0354010806501320214097803f0b4a166c2d39209001a12dc0158641018e018c037805900e200ea037cf3f29c203ea01dc17d07fe310c01d40598132025c01f8131001a02d403984b700c61a942a886a30f0a030402c4063812e0014098403f812e035404c803f026202d403a80630fba1ce2031c0c5016900fe0978043026100ee904800d271e4364083911d20de50b48ae400f8106024c01d803f001e029c3fa80e9005d003e0418093001e00fe04c8083013e020c0498131011e04bc02d937b0116154c0638017129a25ea01dc06f007e01ec041803b03d2029c03e804f00f2355a01dc0830126003e08b8099001e00ec031407b810601bcb82873880df0264041809f007e024c041813103d201bc02d403f83e604c201dc0830126026401d807b024203e487880cd010603e401d8093013201ec06581e9210207cc0f781c101a21b6483290f5007e4352068c08303e6029c0f48737276a01f43838e6f01a20e9c1d1913481a3457c89640cd8106024c04c803b00f603e429f90f280f7048408b8987128e4dec26d87ab004a1abc3518ec30ef6047429f80f3227238548be403b8262020c0108093019a01ec0788a21007501ee090807a819b020c01080a70126045c92c810a8197048c7f840b380ea26f49bd40a5802e03ea04ac00d271d021e0be8099012610a2024c5152f95001603a80490009019605280d4807b022c01e80d1013d00f6043803d01960006382800080831c04000402b840e106421280e305ee2be200fc0e5040e005c76c804f141216a40f7817d0c3a02a408080d901da008405980cd0122102c07a801f004a02547618027008200ac089811d224a450c8a280652095047629f8121229903d6504805a819b28249a480c580ea016a059c0010e7257040488242812b1eac0128dde808300943d58a090b523b0c04a80411412439a04acec305b60842002d393000901fe883810721e5008e01180e5008900ae86c812121a5008603c8021024a004a010c0210026047402d4021804200ec0094021812a014c2f5874b1036000407a806d00260494010812f0262033403f807501e2031405185cf137a05f4293853112f6090cabb814300563b0c0138e5503be21d443b890d11ca049c87297f10165049e09085470c963b3207ac0170025025607a8095024e0004382803c824f03d40434105809e00b204ac09501eb483404280f50209049600692e8823b1e9401d8000822f4e74098403d807a045a07ec3f701f904662179768818b013c06240118116004208bd0e301f243ba059ce9501e63b0a002c0b30009000e0018004806700cc00240ff81fe0012088c58d000902060408004808b0114002405980b2001202ac055000903260648004821b22cc002410b829a0012081c1fb00090406aa1800481eb0874002408981120012077c9bf00090386070800481db0d3c002406180c20012075d5f7000903564c6800481a7550400240d1abb60012067d1a300090316a7e8004817b52e400240b7a5720012057d281000902b69568004815319ac00240a58d060012051c605000902663098004812f184400240938c1a0012046c60b0009022e3368004810b194400240838c2e001203cc825000901c6415800480db20a400240698d120012029c6850009014632a8004809f194c002403d820202b48704011800a00f434780110f462642008c011007b0014054871d013e021a01dc0171a9100de8648797218d00b691c800480534ad4002401baab60012009c069007a2e1a000c73900021cc2008c0a7012d001600281ec801f5e5c006c0491265002e04e8932800b00a400289e90015001e00980110086179a002c007003604440168029000a1ba40064007805a00a4088800500a2001c0ac801b0cb2200c09383ff012600dc0888d370076003c3f5403b822216ec2bc86070b6202bc24a807500e240dc85790d520fa040c0c2806c8037001c0ac8111009e049c00d80d52241006e82f811d205d001e0938006801702340144007800e002c04580d10222021402884530259003e0af818720f900362248005250e478432d8f1f2cde031c3c3801b000a003c093808b001a27940db400d80a6478432d8449040e3c7c00680c506021dfc233803b01de0ca2006c0a3000a478432d844900a2003c0be8f1f2cde14c44f282170376026403c880b2a92))) (q (ReplayFast.packedGroup 5 0x2d0c00b8b6908d22c541a882ed058a00e435e401781a6000c0028b8900162d7c79f8b0f170e193c3f1846f032e0f7453b97e911c2050c4c780cf0141002e069800308de065c0028b8900162da400b817d14a602dc3f5401781a6000c0058b6907b210ac004846f032e005c235803510e20b2200bc0d30116000c004800b16d211bc0cb95b7013608da005c9890013034c001846f032e2e1c5c88b1d0cd20024587842f06c203742a28b4316aa002c5af83d9165e5aec5b4400b81a6000c5c8846f163a00243348b0f085e15145aa8b87032e0d845a180172d76002a00bc0d3000611bc58e8009170e065c5c88b0f06c22d0c06e80051712043c3818b2e8013034c001846f032e00145c4800902fa008c5af868702e22e34ac28b68800b034c001801708a62e4440f8b8716860ce4002817d00125c24587400581a6000c5c880171686207c5c38361161e039c470919d005200145c68025004100a606980030025005e06980031722207c0148017163a00ac3f58103002500ae0698003005200240be8b91103e005c58e82072c6607e40c38b6916be5ab444f8b54802f000c004817d002e00945c6402981a6000c5c8881f161e10bc229846f009205f4b11928d10fa002c05f88e32c7a5aec01a402581a6000c2378197131258cc5b4400f8116003c0344023800610ac02a402192b62c7200fc0a30c05005600380148037011c07040098006002200bc69901b5004600180752bc10036007861c8017000c5974005811a006a001c08b015a07f4098806d002e000c0558d7f00ce05f40028d3b00163582002c04f0006019c05780eb02624e544c491f70156143c28c806f000a017a005c003001a014407580330016000cba98cca801b000c006804f01d63af40058d16801b000c3c382d1009e03ac237800d001602ea006c78708de015c099400b867210b40338667040200440c3804c800b04549e581b88007002c002813100520274048801f0042000c0788017001a25ea001c1310016007c01e812f013a028c05281310052000cabb401f826200a401e8053000a00fc10685310166154a006c04f070a47842248eeb01ca3f82002c005001a00660208550800700f4033802300160244029801923c2007c0108002800b0014015805a8017002c39c802500571f74014402580ce00ea006c00500b5002e00280670076016a002c03d0056002c002803d28be003406484b701be00ba005c0d3007a517c04a800d024a032425b80250d461a943c292832b3e136c00540058262034c01e945f012a03fc002812b1312002a015c02b013d00fe01e80670152019404740378096030c09f918e802b) (q (ReplayFast.packedGroup 4 0x158c750400b81a6001406b864f0782500443e88e30016349c22985108017034c0028a77091e470408c83d7004e388c740806b00ed000e06980050006003c0be8001000e3b0c6538d171d1e470447088e3233a21f44ad96230fd6007c75c400781a6000c003807d0025001e9418001001a005c00595b902fa001c00a8010802f00140069283000201840be80070ac6004200ac563000900460028eb91d1e383c326816e8017022c005400d800a034c0008ca70013158c65d400781a60014766803119763a841158e228003002403e800100060014069801b0012001c0588075005a01ec00c805a8003001400d817d001202dc019811b00ba3fcc03d80008013022c03480050006002407581930036003405e89a3088201e4000400d800a000c06981930036000400a94390022007444c400981a600140048ecd0ac63ae2005c00d00d1002600280d3006600b42f58009003605f42b981f70016158c74089891a4d002e13c8d16801317ac0198005003605f406980050006117c33382050ae6006c103818717f24e349cd888b11221da442085c9097a018c293862b0c963b0c04994072aee478422480371c1d001604580ed00062dd4001800517120024042817c8013034c0018009000a2e240058b5f1e7e2c3cb35820908de065c5c38b9106c2) (ReplayFast.packedGroup 0 0x3bc027808b01da034c0028001000600240698005000e003c0be80030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40766 : (runProg 6 (evenMask 217) (s40766,get4 s40766 0) p40766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h63 h71 h80 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3195 126),Z6841,(R u1 Z3 1)⟩,⟨Z618,Z4198,Z618,Z618⟩,⟨(R u29 Z1468 29),Z5017,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2266 u60 60),(R Z5542 u102 102),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z159,Z3455,(R (R Z7298 u16 16) u80 80),Z159⟩,⟨Z969,Z4471,Z969,Z969⟩,⟨(R (R Z1653 u80 80) u88 88),Z5128,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2458 u16 16),(R (R Z5702 u60 60) u124 124),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z305,Z3649,(R (R Z7471 u16 16) u80 80),Z305⟩,⟨Z1148,Z4756,Z1148,Z1148⟩,⟨(R u40 Z1836 40),(R (R Z5255 u60 60) u124 124),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2602 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z512,Z3855,Z512,Z512⟩,⟨Z1342,(R Z4869 u102 102),Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z5419,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2829 103),Z6374,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3274 63),(R (R Z6943 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),(R Z4258 u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),Z5058,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2294 u124 124),(R (R Z5578 u60 60) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z181,Z3500,(R (R Z7401 u16 16) u80 80),Z181⟩,⟨Z1024,Z4540,Z1024,Z1024⟩,⟨Z1729,(R Z5159 u102 102),Z1729,Z1729⟩,⟨(R u49 Z2505 49),(R (R Z5747 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3712,Z7525,(R u40 Z366 40)⟩,⟨(R Z1196 u88 88),(R Z4785 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1868,(R (R Z5300 u60 60) u124 124),Z1868,Z1868⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6118 u71 71),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z546,(R Z3986 u20 20),Z546,Z546⟩,⟨Z1364,Z4914,Z1364,Z1364⟩,⟨Z2172,(R (R Z5440 u60 60) u124 124),Z2172,Z2172⟩,⟨Z2868,Z6446,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,(R (R (R Z7078 u16 16) u71 71) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4326,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5077 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5620 u102 102),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u1 Z207 1),Z3559,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z207 1)⟩,⟨Z1065,(R (R (R Z4610 u60 60) u102 102) u124 124),Z1065,Z1065⟩,⟨(R Z1787 u39 39),(R Z5196 u20 20),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z455,Z3759,(R Z7645 u88 88),Z455⟩,⟨(R Z1226 u20 20),Z4809,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z1937 40),(R (R Z5331 u20 20) u102 102),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u49 Z2694 49),Z6198,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z565,Z4050,Z565,Z565⟩,⟨Z1395,(R (R (R Z4949 u20 20) u60 60) u124 124),Z1395,Z1395⟩,⟨Z2198,Z5469,Z2198,Z2198⟩,⟨(R u113 Z2928 113),Z6550,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3390,(R (R Z7191 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z923,Z4402,Z923,Z923⟩,⟨(R u93 Z1580 93),Z5104,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z5660 u60 60) u124 124),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z268,Z3614,(R (R Z7444 u16 16) u80 80),Z268⟩,⟨Z1116,(R (R Z4711 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1820,(R Z5226 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2554 113),Z5974,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z495,Z3816,Z7712,Z495⟩,⟨Z1309,Z4838,Z1309,Z1309⟩,⟨(R u40 Z2045 40),(R (R (R Z5370 u20 20) u60 60) u124 124),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2773,(R (R Z6306 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z593,Z4122,Z593,Z593⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z4982 u102 102),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2237,Z5510,Z2237,Z2237⟩,⟨(R u126 Z2990 126),(R Z6719 u88 88),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u126 (R Z3206 u125 125) 126),(R (R (R Z6886 u16 16) u71 71) u80 80),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4214,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5024 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2272,(R Z5553 u102 102),Z2272,Z2272⟩⟩,⟨⟨(R Z165 u20 20),Z3462,(R (R Z7303 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z979,Z4495,Z979,Z979⟩,⟨(R (R Z1657 u80 80) u88 88),Z5133,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z5718 u102 102),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z321,Z3668,(R (R Z7475 u16 16) u80 80),Z321⟩,⟨Z1158,Z4761,Z1158,Z1158⟩,⟨Z1847,(R (R Z5265 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6058,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z522,Z3866,Z522,Z522⟩,⟨Z1349,(R (R Z4886 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2138,Z5424,Z2138,Z2138⟩,⟨(R u40 Z2843 40),Z6390,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3306 126),Z6991,(R u65 Z31 65)⟩,⟨Z724,(R Z4274 u20 20),Z724,Z724⟩,⟨Z1500,Z5062,Z1500,Z1500⟩,⟨(R u45 Z2306 45),Z5593,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z185,Z3519,(R (R Z7409 u16 16) u80 80),Z185⟩,⟨Z1031,(R Z4556 u102 102),Z1031,Z1031⟩,⟨Z1735,Z5172,Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z5770,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),Z3719,(R Z7577 u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,⟨(R Z1200 u71 71),(R Z4793 u20 20),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u45 Z1879 45),(R Z5313 u20 20),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2666,(R Z6134 u71 71),Z2666,Z2666⟩⟩,⟨⟨Z551,Z4007,Z551,Z551⟩,⟨Z1376,(R (R Z4918 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2178,Z5448,Z2178,Z2178⟩,⟨(R Z2888 u88 88),(R Z6470 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R Z7106 u71 71),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4334 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5084 u20 20),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2333 45),(R (R Z5635 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3569,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z239 65)⟩,⟨(R u93 Z1082 93),Z4655,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1796 103),(R Z5203 u20 20),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2527 49),Z5843,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z471,Z3764,(R Z7671 u88 88),Z471⟩,⟨(R u29 Z1260 29),Z4816,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2015 103),(R Z5345 u20 20),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2731 u125 125),(R (R Z6234 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z573,Z4070,Z573,Z573⟩,⟨Z1406,Z4955,Z1406,Z1406⟩,⟨Z2211,(R Z5476 u102 102),Z2211,Z2211⟩,⟨(R Z2942 u125 125),Z6566,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,(R (R Z7196 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z930,Z4422,Z930,Z930⟩,⟨(R u93 Z1591 93),Z5110,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z5669 u60 60) u124 124),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z281,Z3618,(R (R Z7450 u16 16) u80 80),Z281⟩,⟨Z1120,Z4736,Z1120,Z1120⟩,⟨(R u40 Z1824 40),(R (R Z5232 u60 60) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2558 113),Z5990,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z499,Z3822,Z7738,Z499⟩,⟨Z1321,(R (R Z4846 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u40 Z2049 40),(R (R (R Z5379 u20 20) u60 60) u124 124),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2787,(R (R Z6322 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z600,Z4138,Z600,Z600⟩,⟨Z1442,(R (R Z4988 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2241,Z5522,Z2241,Z2241⟩,⟨(R u63 Z3011 63),Z6768,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3216 63),(R (R Z6932 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z692 u16 16),Z4234,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5038,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2279,Z5566,Z2279,Z2279⟩⟩,⟨⟨Z173,Z3467,Z7343,Z173⟩,⟨Z984,Z4515,Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5142,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2487 u80 80) u104 104),Z5732,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z353,Z3689,(R (R Z7484 u16 16) u80 80),Z353⟩,⟨Z1165,(R Z4768 u20 20),Z1165,Z1165⟩,⟨Z1854,(R Z5279 u102 102),Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z6078,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z536,Z3881,Z536,Z536⟩,⟨Z1354,(R (R Z4898 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2157,(R (R Z5428 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u40 Z2848 40),Z6410,(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R Z7066 u71 71),(R u1 Z37 1)⟩,⟨(R Z748 u16 16),(R Z4298 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z5067,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z5603,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z189,Z3531,(R (R Z7413 u16 16) u80 80),Z189⟩,⟨(R Z1038 u88 88),(R (R Z4579 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1753,Z5178,Z1753,Z1753⟩,⟨(R u113 Z2513 113),(R (R Z5783 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104),Z3729,Z7587,(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104)⟩,⟨Z1209,Z4799,Z1209,Z1209⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5317 u20 20),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2675 u124 124),(R Z6158 u71 71),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z557,Z4022,Z557,Z557⟩,⟨Z1384,Z4932,Z1384,Z1384⟩,⟨Z2184,(R Z5455 u102 102),Z2184,Z2184⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6485 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R Z7127 u71 71),(R u65 Z69 65)⟩,⟨(R Z904 u20 20),(R (R Z4357 u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1556 29),Z5090,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z5643,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z255,Z3582,(R (R (R Z7433 u16 16) u80 80) u88 88),Z255⟩,⟨Z1095,(R (R Z4681 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1800,Z5211,Z1800,Z1800⟩,⟨(R u49 Z2531 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z477,Z3783,(R Z7684 u88 88),Z477⟩,⟨(R u93 Z1281 93),Z4821,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),(R Z5353 u20 20),(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,⟨Z2753,Z6254,Z2753,Z2753⟩⟩,⟨⟨Z580,(R Z4086 u102 102),Z580,Z580⟩,⟨Z1410,(R (R Z4963 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2220,Z5490,Z2220,Z2220⟩,⟨(R (R Z2969 u60 60) u62 62),Z6590,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3430,Z7248,(R u65 Z116 65)⟩,⟨Z934,(R Z4435 u102 102),Z934,Z934⟩,⟨Z1624,Z5117,Z1624,Z1624⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5687,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z290,Z3633,(R (R Z7455 u16 16) u80 80),Z290⟩,⟨Z1139,Z4741,Z1139,Z1139⟩,⟨Z1828,Z5242,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6010,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z504,Z3830,Z7750,Z504⟩,⟨Z1328,Z4854,Z1328,Z1328⟩,⟨Z2083,(R (R (R (R Z5387 u20 20) u60 60) u102 102) u124 124),Z2083,Z2083⟩,⟨(R u63 Z2802 63),(R (R Z6341 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z607,(R Z4156 u102 102),Z607,Z607⟩,⟨Z1450,Z4998,Z1450,Z1450⟩,⟨Z2246,Z5527,Z2246,Z2246⟩,⟨(R Z3023 u60 60),(R (R Z6784 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 (R Z3237 u61 61) 63),(R (R Z6936 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z696,(R (R Z4242 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1487 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2289 u124 124),Z5572,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z177,Z3493,Z7364,Z177⟩,⟨Z1017,Z4531,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5148 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2496 49),Z5739,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z359,Z3704,(R (R Z7488 u16 16) u80 80),Z359⟩,⟨Z1172,Z4774,Z1172,Z1172⟩,⟨Z1864,Z5293,Z1864,Z1864⟩,⟨(R (R Z2650 u20 20) u60 60),Z6094,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z542,Z3885,Z542,Z542⟩,⟨Z1358,Z4908,Z1358,Z1358⟩,⟨Z2162,Z5436,Z2162,Z2162⟩,⟨Z2853,Z6430,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,(R (R (R Z7072 u16 16) u71 71) u80 80),(R u1 Z41 1)⟩,⟨(R (R Z774 u71 71) u80 80),Z4314,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u93 Z1528 93),(R Z5073 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z5613,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z193,Z3542,(R (R Z7419 u16 16) u80 80),Z193⟩,⟨Z1042,(R Z4602 u102 102),Z1042,Z1042⟩,⟨Z1762,(R (R Z5184 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2517 113),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3739,Z7618,(R u1 Z421 1)⟩,⟨Z1216,Z4803,Z1216,Z1216⟩,⟨(R u40 Z1928 40),(R Z5323 u20 20),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2679 u124 124),Z6178,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z561,(R (R Z4037 u60 60) u124 124),Z561,Z561⟩,⟨Z1390,(R (R Z4943 u20 20) u102 102),Z1390,Z1390⟩,⟨Z2188,Z5460,Z2188,Z2188⟩,⟨(R u49 Z2907 49),Z6506,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R Z7154 u71 71),Z88⟩,⟨Z908,Z4374,Z908,Z908⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5096,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2362 109),Z5656,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z263,Z3594,(R (R Z7438 u16 16) u80 80),Z263⟩,⟨Z1107,(R (R Z4698 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u103 Z1810 103),Z5218,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2550 113),(R Z5958 u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z488,Z3799,Z7693,Z488⟩,⟨(R u93 Z1293 93),(R Z4829 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2041 40),(R Z5358 u20 20),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z2762 126),Z6282,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4106,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1414,Z4975,Z1414,Z1414⟩,⟨Z2230,(R (R Z5496 u60 60) u124 124),Z2230,Z2230⟩,⟨(R u126 Z2978 126),Z6650,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3437,(R (R Z7293 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z960 u20 20),Z4454,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1630 u16 16),Z5122,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u40 Z2443 40),Z5694,(R u40 Z2443 40),(R u40 Z2443 40)⟩⟩,⟨⟨(R Z297 u102 102),Z3641,(R (R Z7460 u16 16) u80 80),(R Z297 u102 102)⟩,⟨(R Z1144 u88 88),(R Z4752 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1832,Z5251,Z1832,Z1832⟩,⟨(R u49 Z2588 49),(R Z6030 u71 71),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z508,Z3850,Z7784,Z508⟩,⟨Z1335,Z4861,Z1335,Z1335⟩,⟨(R u109 Z2110 109),(R (R (R Z5405 u20 20) u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,(R Z6354 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4178 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1462 u124 124),Z5007,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2253,Z5536,Z2253,Z2253⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6792 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3196 126),Z6842,(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4202,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),(R (R Z5018 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2267 u60 60),Z5547,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R Z162 u20 20),Z3456,(R (R Z7300 u16 16) u80 80),(R Z162 u20 20)⟩,⟨Z970,Z4474,Z970,Z970⟩,⟨(R Z1654 u88 88),(R Z5129 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2467,(R Z5708 u102 102),Z2467,Z2467⟩⟩,⟨⟨Z308,Z3651,(R (R Z7472 u16 16) u80 80),Z308⟩,⟨Z1152,Z4757,Z1152,Z1152⟩,⟨(R u40 Z1837 40),(R Z5259 u102 102),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2603 113),Z6046,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z513,Z3856,Z513,Z513⟩,⟨Z1343,(R Z4871 u102 102),Z1343,Z1343⟩,⟨(R u109 Z2128 109),Z5420,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2832 103),Z6378,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3284,(R (R Z6944 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R Z4262 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),Z5059,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),(R (R Z5581 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z182,Z3501,(R (R Z7404 u16 16) u80 80),Z182⟩,⟨Z1025,(R (R Z4542 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1730,(R Z5160 u102 102),Z1730,Z1730⟩,⟨(R u113 Z2506 113),(R Z5754 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u40 Z369 40),Z3715,Z7533,(R u40 Z369 40)⟩,⟨(R (R Z1197 u71 71) u88 88),(R Z4788 u20 20),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R Z1869 u104 104),Z5303,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2660,(R (R Z6122 u71 71) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z547,Z3990,Z547,Z547⟩,⟨Z1368,Z4915,Z1368,Z1368⟩,⟨Z2175,Z5443,Z2175,Z2175⟩,⟨Z2871,(R Z6454 u88 88),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3337,(R (R (R Z7080 u16 16) u71 71) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4327,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5081 u20 20),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2329,(R Z5621 u102 102),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z213 1),Z3563,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z213 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1788 u39 39),(R Z5197 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z459,Z3760,(R Z7647 u88 88),Z459⟩,⟨(R Z1227 u20 20),(R (R Z4810 u60 60) u124 124),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z1940 40),(R Z5335 u20 20),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2708 113),Z6206,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z567,Z4055,Z567,Z567⟩,⟨Z1400,Z4952,Z1400,Z1400⟩,⟨Z2199,(R (R Z5470 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u113 Z2933 113),Z6554,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3395,(R (R Z7192 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z924,Z4406,Z924,Z924⟩,⟨(R u93 Z1581 93),(R Z5106 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),(R Z5663 u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z270,Z3615,(R (R Z7446 u16 16) u80 80),Z270⟩,⟨Z1117,Z4733,Z1117,Z1117⟩,⟨Z1821,Z5228,Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z5978,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z496,Z3818,Z7716,Z496⟩,⟨Z1310,(R Z4840 u102 102),Z1310,Z1310⟩,⟨(R u40 Z2046 40),(R (R Z5373 u20 20) u102 102),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u126 Z2775 126),(R (R Z6309 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z594,(R Z4126 u20 20),Z594,Z594⟩,⟨(R (R Z1439 u20 20) u60 60),Z4985,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2238,Z5516,Z2238,Z2238⟩,⟨(R u126 Z2991 126),Z6724,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 (R Z3207 u125 125) 126),(R (R Z6889 u71 71) u88 88),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4215,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),(R Z5025 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,(R Z5554 u102 102),Z2273,Z2273⟩⟩,⟨⟨(R Z166 u20 20),Z3463,(R (R Z7304 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z980,(R (R Z4502 u60 60) u124 124),Z980,Z980⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5135 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),(R Z5719 u102 102),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z323 u39 39),Z3671,(R (R Z7477 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1160,Z4763,Z1160,Z1160⟩,⟨Z1848,(R Z5268 u102 102),Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6062,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z524,Z3868,Z524,Z524⟩,⟨Z1350,Z4890,Z1350,Z1350⟩,⟨Z2150,Z5425,Z2150,Z2150⟩,⟨Z2844,Z6394,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3310,Z6994,(R u65 Z34 65)⟩,⟨Z741,(R (R Z4278 u20 20) u102 102),Z741,Z741⟩,⟨(R u29 Z1501 29),Z5063,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5595 u60 60) u124 124),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z186,Z3521,(R (R Z7410 u16 16) u80 80),Z186⟩,⟨Z1035,Z4576,Z1035,Z1035⟩,⟨Z1736,Z5173,Z1736,Z1736⟩,⟨(R u113 Z2510 113),(R (R Z5771 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z3722,Z7578,(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨Z1203,(R Z4794 u20 20),Z1203,Z1203⟩,⟨(R u45 Z1880 45),(R Z5314 u20 20),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2667,(R Z6142 u71 71),Z2667,Z2667⟩⟩,⟨⟨Z554,Z4010,Z554,Z554⟩,⟨Z1380,Z4922,Z1380,Z1380⟩,⟨Z2180,Z5449,Z2180,Z2180⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6474 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,(R (R Z7108 u71 71) u88 88),(R u65 Z66 65)⟩,⟨Z883,(R Z4336 u102 102),Z883,Z883⟩,⟨Z1553,(R (R (R Z5085 u20 20) u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z5638,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z244 u71 71),Z3572,(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z244 u71 71)⟩,⟨(R u93 Z1083 93),Z4659,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1797 103),(R (R (R Z5205 u20 20) u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2528 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z472,Z3765,(R Z7672 u88 88),Z472⟩,⟨(R u29 Z1261 29),(R Z4817 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2020 103),(R Z5347 u20 20),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2734,Z6238,Z2734,Z2734⟩⟩,⟨⟨Z574,Z4074,Z574,Z574⟩,⟨Z1407,Z4960,Z1407,Z1407⟩,⟨Z2212,(R Z5477 u102 102),Z2212,Z2212⟩,⟨Z2946,Z6574,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3418,(R (R Z7200 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z931,Z4426,Z931,Z931⟩,⟨(R u93 Z1593 93),Z5111,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),(R Z5673 u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z284,Z3619,(R (R Z7451 u16 16) u80 80),Z284⟩,⟨Z1121,Z4737,Z1121,Z1121⟩,⟨(R u40 Z1825 40),Z5235,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2575,Z5994,Z2575,Z2575⟩⟩,⟨⟨Z501,Z3823,Z7740,Z501⟩,⟨Z1322,Z4849,Z1322,Z1322⟩,⟨(R u40 Z2050 40),(R (R Z5383 u20 20) u102 102),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z2789 63),(R (R Z6326 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z601,Z4142,Z601,Z601⟩,⟨Z1444,(R Z4993 u102 102),Z1444,Z1444⟩,⟨Z2242,(R Z5523 u102 102),Z2242,Z2242⟩,⟨(R u63 Z3012 63),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 (R Z3233 u61 61) 63),(R (R Z6933 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z693 u16 16),Z4235,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5039 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2281,Z5567,Z2281,Z2281⟩⟩,⟨⟨Z174,Z3488,Z7346,Z174⟩,⟨Z985,(R Z4518 u102 102),Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5143,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z5733,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z354,Z3690,(R (R Z7485 u16 16) u80 80),Z354⟩,⟨Z1167,Z4769,Z1167,Z1167⟩,⟨Z1858,(R Z5280 u102 102),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6082,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z538,Z3882,Z538,Z538⟩,⟨Z1355,Z4904,Z1355,Z1355⟩,⟨Z2158,Z5431,Z2158,Z2158⟩,⟨Z2849,Z6414,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R (R (R Z7069 u16 16) u71 71) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z771 u71 71) u80 80),(R (R (R Z4302 u20 20) u60 60) u124 124),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u29 Z1506 29),Z5068,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),Z5604,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z190,Z3536,(R (R Z7414 u16 16) u80 80),Z190⟩,⟨Z1039,(R (R Z4580 u60 60) u124 124),Z1039,Z1039⟩,⟨(R Z1759 u102 102),Z5179,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2514 113),(R Z5796 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3733,Z7590,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1210,Z4800,Z1210,Z1210⟩,⟨(R u109 Z1917 109),(R (R Z5318 u20 20) u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2676 u124 124),(R Z6162 u71 71),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z558,Z4030,Z558,Z558⟩,⟨Z1385,(R (R Z4934 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2185,Z5457,Z2185,Z2185⟩,⟨Z2893,(R Z6486 u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R Z7128 u71 71),(R u65 Z70 65)⟩,⟨(R Z905 u20 20),(R (R Z4358 u60 60) u124 124),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5091,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5644 u60 60) u124 124),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z256,Z3585,(R (R Z7434 u16 16) u80 80),Z256⟩,⟨Z1096,(R (R Z4682 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1801,(R Z5213 u102 102),Z1801,Z1801⟩,⟨(R u49 Z2532 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z478,Z3793,Z7690,Z478⟩,⟨(R u93 Z1286 93),Z4822,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R Z5354 u20 20) u102 102),(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,⟨(R Z2756 u62 62),Z6258,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z581,(R Z4087 u102 102),Z581,Z581⟩,⟨Z1411,Z4968,Z1411,Z1411⟩,⟨Z2223,(R (R Z5491 u60 60) u124 124),Z2223,Z2223⟩,⟨(R Z2970 u60 60),Z6594,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,Z7251,(R u65 Z117 65)⟩,⟨Z936,Z4441,Z936,Z936⟩,⟨(R Z1627 u16 16),(R Z5118 u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2421 109),Z5688,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z294,Z3635,(R (R Z7456 u16 16) u80 80),Z294⟩,⟨Z1140,Z4744,Z1140,Z1140⟩,⟨(R u40 Z1829 40),Z5243,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2579 49),Z6014,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z505,Z3842,Z7753,Z505⟩,⟨Z1330,Z4855,Z1330,Z1330⟩,⟨(R u45 Z2084 45),(R Z5399 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z2805 63),(R (R Z6342 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z611,Z4163,Z611,Z611⟩,⟨Z1451,(R (R Z4999 u60 60) u124 124),Z1451,Z1451⟩,⟨Z2247,(R (R Z5529 u60 60) u124 124),Z2247,Z2247⟩,⟨Z3041,(R (R Z6786 u16 16) u80 80),Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3264,(R (R Z6937 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z714,(R (R Z4243 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1489 93),(R (R Z5048 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2291 u124 124),Z5573,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z178,Z3495,Z7381,Z178⟩,⟨Z1018,Z4534,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5151,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),(R (R Z5740 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u40 Z360 40),Z3707,Z7512,(R u40 Z360 40)⟩,⟨Z1187,(R Z4775 u102 102),Z1187,Z1187⟩,⟨(R Z1865 u104 104),(R (R Z5295 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2651 u20 20),(R Z6106 u71 71),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z543,Z3886,Z543,Z543⟩,⟨Z1359,Z4909,Z1359,Z1359⟩,⟨Z2164,Z5437,Z2164,Z2164⟩,⟨(R u40 Z2856 40),Z6434,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,(R (R (R Z7073 u16 16) u71 71) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4316,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),(R Z5074 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z194,Z3545,(R (R Z7421 u16 16) u80 80),Z194⟩,⟨(R u29 Z1044 29),(R Z4603 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1763 u102 102),(R (R Z5187 u60 60) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2518 113),(R Z5803 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3741,Z7629,(R u65 Z434 65)⟩,⟨Z1217,(R Z4804 u102 102),Z1217,Z1217⟩,⟨Z1931,(R (R (R Z5324 u20 20) u60 60) u124 124),Z1931,Z1931⟩,⟨(R Z2680 u124 124),Z6182,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z562,(R (R Z4038 u60 60) u124 124),Z562,Z562⟩,⟨Z1392,(R Z4946 u20 20),Z1392,Z1392⟩,⟨Z2189,(R (R Z5461 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u49 Z2908 49),Z6534,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,(R Z7157 u71 71),(R u1 Z89 1)⟩,⟨Z920,Z4378,Z920,Z920⟩,⟨(R u29 Z1567 29),Z5097,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z5657,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z264,Z3595,(R (R Z7439 u16 16) u80 80),Z264⟩,⟨Z1108,(R (R Z4699 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1815,(R (R Z5219 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z5962,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z489,Z3800,Z7696,Z489⟩,⟨(R u93 Z1299 93),Z4831,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2042 40),(R (R (R Z5360 u20 20) u60 60) u124 124),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2764,(R (R Z6294 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4109 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1416,(R (R Z4976 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2233,Z5499,Z2233,Z2233⟩,⟨(R u126 Z2979 126),Z6654,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3451,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z130 65)⟩,⟨Z962,(R (R Z4458 u60 60) u124 124),Z962,Z962⟩,⟨(R Z1631 u16 16),Z5123,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u40 Z2446 40),(R (R Z5695 u60 60) u124 124),(R u40 Z2446 40),(R u40 Z2446 40)⟩⟩,⟨⟨(R Z298 u102 102),Z3642,(R (R Z7468 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R Z1145 u88 88),Z4753,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1833,Z5252,Z1833,Z1833⟩,⟨(R u49 Z2589 49),Z6034,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z509,Z3852,Z7832,Z509⟩,⟨Z1336,Z4862,Z1336,Z1336⟩,⟨(R u109 Z2115 109),(R Z5408 u20 20),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2819 103),Z6358,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z615,(R (R Z4179 u60 60) u124 124),Z615,Z615⟩,⟨(R Z1463 u124 124),Z5008,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2255,Z5537,Z2255,Z2255⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6822 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z3199 126),Z6849,(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4210,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),(R Z5022 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2269,(R (R Z5548 u60 60) u124 124),Z2269,Z2269⟩⟩,⟨⟨Z163,Z3458,(R (R Z7301 u16 16) u80 80),Z163⟩,⟨Z971,Z4487,Z971,Z971⟩,⟨(R Z1655 u80 80),Z5131,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2473,Z5710,Z2473,Z2473⟩⟩,⟨⟨Z314,Z3663,(R (R Z7473 u16 16) u80 80),Z314⟩,⟨Z1154,Z4758,Z1154,Z1154⟩,⟨Z1838,Z5263,Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z6050,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z518,Z3857,Z518,Z518⟩,⟨Z1347,(R Z4872 u102 102),Z1347,Z1347⟩,⟨Z2133,Z5421,Z2133,Z2133⟩,⟨(R Z2835 u127 127),Z6382,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3304 126),(R (R Z6945 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z721 u80 80),(R Z4266 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),Z5060,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),Z5591,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z183,Z3505,(R (R Z7406 u16 16) u80 80),Z183⟩,⟨Z1029,(R (R Z4543 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1733,(R Z5161 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2507 113),(R Z5757 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u40 Z372 40),Z3716,(R Z7568 u88 88),(R u40 Z372 40)⟩,⟨(R (R Z1198 u71 71) u88 88),(R Z4789 u20 20),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R Z1870 u104 104),(R (R Z5304 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2661,(R Z6126 u71 71),Z2661,Z2661⟩⟩,⟨⟨Z548,Z3994,Z548,Z548⟩,⟨Z1369,Z4916,Z1369,Z1369⟩,⟨Z2176,(R Z5445 u102 102),Z2176,Z2176⟩,⟨Z2877,(R Z6458 u88 88),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R (R (R Z7081 u16 16) u71 71) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4330,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5082 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3564,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,(R Z5198 u20 20),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z5839,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z465,Z3762,(R Z7648 u88 88),Z465⟩,⟨Z1254,Z4814,Z1254,Z1254⟩,⟨Z1943,(R (R (R Z5337 u20 20) u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6210,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z568,Z4062,Z568,Z568⟩,⟨Z1403,Z4953,Z1403,Z1403⟩,⟨Z2209,(R Z5474 u102 102),Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z6558,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3412,(R (R Z7193 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z926,(R (R Z4409 u60 60) u124 124),Z926,Z926⟩,⟨(R u93 Z1582 93),Z5108,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5665,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z275,Z3616,(R (R Z7447 u16 16) u80 80),Z275⟩,⟨Z1118,Z4734,Z1118,Z1118⟩,⟨Z1822,Z5230,Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R Z5982 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z497,Z3820,Z7717,Z497⟩,⟨Z1315,Z4842,Z1315,Z1315⟩,⟨(R u40 Z2047 40),(R Z5376 u20 20),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 Z2778 126),(R (R Z6310 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z595,Z4130,Z595,Z595⟩,⟨Z1440,Z4986,Z1440,Z1440⟩,⟨Z2239,(R (R Z5518 u60 60) u124 124),Z2239,Z2239⟩,⟨(R Z2996 u124 124),(R (R (R Z6733 u16 16) u71 71) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 (R Z3208 u125 125) 126),(R (R Z6902 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4219 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2275,(R Z5555 u102 102),Z2275,Z2275⟩⟩,⟨⟨(R Z167 u20 20),Z3464,(R (R Z7305 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z982,(R (R Z4503 u60 60) u124 124),Z982,Z982⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5139 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5720 u102 102),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R Z324 u39 39),Z3672,(R (R Z7478 u16 16) u80 80),(R Z324 u39 39)⟩,⟨Z1161,Z4764,Z1161,Z1161⟩,⟨Z1852,(R (R Z5274 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2614 113),Z6066,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z525,Z3875,Z525,Z525⟩,⟨Z1352,(R (R Z4891 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2151,Z5426,Z2151,Z2151⟩,⟨(R u40 Z2846 40),Z6398,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3315 u124 124) u127 127),Z7017,Z35⟩,⟨Z742,(R (R Z4280 u20 20) u102 102),Z742,Z742⟩,⟨(R u29 Z1502 29),(R Z5064 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),(R Z5599 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z187,Z3527,(R (R (R Z7411 u16 16) u80 80) u88 88),Z187⟩,⟨(R Z1036 u88 88),(R (R Z4577 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1737,Z5174,Z1737,Z1737⟩,⟨(R u113 Z2511 113),(R (R Z5776 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),Z3724,Z7579,(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨Z1204,(R Z4795 u20 20),Z1204,Z1204⟩,⟨(R Z1894 u39 39),(R Z5315 u20 20),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2670,(R Z6146 u71 71),Z2670,Z2670⟩⟩,⟨⟨Z555,(R Z4013 u102 102),Z555,Z555⟩,⟨Z1381,(R Z4928 u102 102),Z1381,Z1381⟩,⟨Z2182,Z5450,Z2182,Z2182⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6478 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,(R (R Z7111 u71 71) u88 88),(R u65 Z67 65)⟩,⟨Z900,Z4350,Z900,Z900⟩,⟨(R u29 Z1554 29),Z5088,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z5639,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z247,Z3575,(R (R (R Z7431 u16 16) u80 80) u88 88),Z247⟩,⟨(R u93 Z1088 93),(R (R Z4662 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z1798 103),Z5208,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z475,Z3769,(R Z7673 u88 88),Z475⟩,⟨(R u29 Z1267 29),Z4819,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5348 u20 20),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2744,Z6242,Z2744,Z2744⟩⟩,⟨⟨Z575,Z4078,Z575,Z575⟩,⟨Z1408,Z4961,Z1408,Z1408⟩,⟨Z2215,(R (R (R Z5478 u60 60) u102 102) u124 124),Z2215,Z2215⟩,⟨(R (R Z2967 u60 60) u62 62),Z6578,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3422,(R (R Z7201 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z932,(R Z4433 u102 102),Z932,Z932⟩,⟨(R Z1604 u127 127),(R (R Z5112 u60 60) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5675 u102 102),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z285,Z3620,(R (R Z7452 u16 16) u80 80),Z285⟩,⟨Z1128,Z4738,Z1128,Z1128⟩,⟨Z1826,Z5236,Z1826,Z1826⟩,⟨(R u49 Z2576 49),Z6002,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z502,Z3824,Z7748,Z502⟩,⟨Z1323,(R Z4850 u102 102),Z1323,Z1323⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z5385 u20 20) u102 102),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u63 Z2792 63),(R (R Z6330 u16 16) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z605,Z4146,Z605,Z605⟩,⟨Z1445,Z4996,Z1445,Z1445⟩,⟨Z2243,Z5525,Z2243,Z2243⟩,⟨(R u63 Z3016 63),(R (R Z6782 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R Z3234 u61 61) 63),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z21 65)⟩,⟨(R Z694 u16 16),Z4238,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1485 93),Z5042,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2283,Z5568,Z2283,Z2283⟩⟩,⟨⟨Z175,Z3489,Z7353,Z175⟩,⟨Z986,Z4526,Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5144,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),Z5734,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z356,Z3691,(R (R Z7486 u16 16) u80 80),Z356⟩,⟨Z1169,Z4770,Z1169,Z1169⟩,⟨Z1859,(R Z5281 u102 102),Z1859,Z1859⟩,⟨Z2628,Z6086,Z2628,Z2628⟩⟩,⟨⟨Z539,Z3883,Z539,Z539⟩,⟨Z1356,Z4906,Z1356,Z1356⟩,⟨Z2159,Z5432,Z2159,Z2159⟩,⟨(R u40 Z2850 40),Z6422,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,(R (R (R (R Z7070 u16 16) u71 71) u80 80) u88 88),(R u1 Z39 1)⟩,⟨(R (R Z772 u71 71) u80 80),(R (R (R Z4304 u20 20) u60 60) u124 124),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u29 Z1508 29),Z5069,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),(R (R Z5605 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z191,Z3538,(R (R Z7416 u16 16) u80 80),Z191⟩,⟨(R Z1040 u88 88),(R Z4593 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1760 u102 102),(R (R Z5180 u60 60) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2515 113),(R Z5797 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3735,Z7603,(R u1 Z408 1)⟩,⟨Z1211,Z4801,Z1211,Z1211⟩,⟨(R u40 Z1925 40),(R Z5321 u20 20),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2677,Z6170,Z2677,Z2677⟩⟩,⟨⟨Z559,Z4034,Z559,Z559⟩,⟨Z1386,(R Z4939 u20 20),Z1386,Z1386⟩,⟨Z2186,Z5458,Z2186,Z2186⟩,⟨(R u49 Z2895 49),Z6494,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R Z7131 u71 71),(R u65 Z71 65)⟩,⟨(R Z906 u20 20),(R (R Z4359 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),Z5092,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),(R (R Z5647 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z261,Z3589,(R (R Z7435 u16 16) u80 80),Z261⟩,⟨Z1098,(R (R Z4683 u60 60) u124 124),Z1098,Z1098⟩,⟨(R u103 Z1808 103),Z5215,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2548,(R (R Z5863 u60 60) u124 124),Z2548,Z2548⟩⟩,⟨⟨Z483,Z3794,Z7691,Z483⟩,⟨(R u93 Z1287 93),(R (R Z4823 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),(R Z5356 u20 20),(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,⟨(R Z2758 u62 62),Z6266,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z585,Z4095,Z585,Z585⟩,⟨Z1412,(R Z4970 u102 102),Z1412,Z1412⟩,⟨Z2224,Z5494,Z2224,Z2224⟩,⟨(R Z2971 u62 62),Z6630,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,Z7259,(R u65 Z118 65)⟩,⟨(R Z957 u20 20),Z4443,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1628,Z5120,Z1628,Z1628⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5690 u60 60) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z295 u102 102),Z3637,(R (R Z7458 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R Z1142 u88 88),(R (R Z4748 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1830 40),(R (R Z5244 u60 60) u124 124),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2586 49),Z6018,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z506,Z3847,Z7756,Z506⟩,⟨Z1332,(R (R Z4856 u60 60) u124 124),Z1332,Z1332⟩,⟨(R u45 Z2089 45),(R (R (R Z5400 u20 20) u60 60) u124 124),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2810 u39 39),(R (R Z6346 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z612 u80 80),Z4170,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1453,(R Z5003 u102 102),Z1453,Z1453⟩,⟨Z2249,(R Z5533 u102 102),Z2249,Z2249⟩,⟨Z3045,(R (R Z6787 u16 16) u80 80),Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3272 63),(R (R Z6939 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z715,(R Z4254 u20 20),Z715,Z715⟩,⟨(R u93 Z1490 93),(R (R Z5051 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2292 u124 124),(R (R Z5574 u60 60) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z179,Z3496,Z7397,Z179⟩,⟨Z1019,Z4535,Z1019,Z1019⟩,⟨Z1712,(R (R Z5154 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2500 49),Z5743,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u40 Z363 40),Z3708,Z7513,(R u40 Z363 40)⟩,⟨Z1192,(R (R Z4781 u60 60) u124 124),Z1192,Z1192⟩,⟨(R Z1866 u104 104),Z5298,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z6110 u16 16) u71 71) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z544,Z3975,Z544,Z544⟩,⟨Z1360,Z4910,Z1360,Z1360⟩,⟨Z2166,Z5438,Z2166,Z2166⟩,⟨(R u40 Z2859 40),Z6438,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,(R (R (R Z7075 u16 16) u71 71) u80 80),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4317,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5075 u20 20),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2324 109),(R Z5618 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3546,(R (R Z7422 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u29 Z1050 29),(R Z4606 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1765,(R Z5193 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2519 113),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R Z7633 u88 88),(R u65 Z440 65)⟩,⟨Z1221,Z4806,Z1221,Z1221⟩,⟨(R u40 Z1935 40),(R Z5329 u20 20),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 Z2682 49),(R Z6186 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z563,(R (R Z4039 u60 60) u124 124),Z563,Z563⟩,⟨Z1393,(R Z4947 u20 20),Z1393,Z1393⟩,⟨Z2192,Z5466,Z2192,Z2192⟩,⟨(R u113 Z2921 113),Z6542,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3384,(R Z7169 u71 71),(R u1 Z90 1)⟩,⟨Z921,Z4382,Z921,Z921⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5098,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2382,Z5658,Z2382,Z2382⟩⟩,⟨⟨Z265,Z3596,(R (R Z7442 u16 16) u80 80),Z265⟩,⟨Z1111,(R (R Z4700 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1818,Z5224,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z5966,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z491,Z3811,Z7702,Z491⟩,⟨Z1304,Z4834,Z1304,Z1304⟩,⟨(R u40 Z2043 40),(R (R Z5364 u20 20) u102 102),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u126 Z2769 126),(R (R Z6298 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4110 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1419,Z4979,Z1419,Z1419⟩,⟨Z2235,(R (R Z5500 u60 60) u124 124),Z2235,Z2235⟩,⟨Z2982,Z6690,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3452,(R (R Z7296 u16 16) u80 80),(R Z139 u71 71)⟩,⟨Z967,(R (R Z4459 u60 60) u124 124),Z967,Z967⟩,⟨(R Z1632 u16 16),(R (R Z5124 u60 60) u124 124),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u40 Z2449 40),Z5698,(R u40 Z2449 40),(R u40 Z2449 40)⟩⟩,⟨⟨(R Z299 u102 102),Z3644,(R (R Z7469 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1146,Z4754,Z1146,Z1146⟩,⟨Z1834,Z5253,Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z6038,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z510,Z3853,Z7833,Z510⟩,⟨Z1337,Z4864,Z1337,Z1337⟩,⟨(R u109 Z2116 109),(R (R (R Z5409 u20 20) u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2820,Z6362,Z2820,Z2820⟩⟩,⟨⟨(R Z616 u80 80),(R Z4190 u20 20),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z5009 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2257,Z5538,Z2257,Z2257⟩,⟨(R Z3049 u124 124),Z6832,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 (R Z3205 u125 125) 126),Z6863,(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4211,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),(R Z5023 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2270,(R Z5552 u102 102),Z2270,Z2270⟩⟩,⟨⟨(R Z164 u20 20),Z3460,(R (R Z7302 u16 16) u80 80),(R Z164 u20 20)⟩,⟨Z972,Z4494,Z972,Z972⟩,⟨(R (R Z1656 u80 80) u88 88),Z5132,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2482 u104 104),(R (R Z5714 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z317,Z3665,(R (R Z7474 u16 16) u80 80),Z317⟩,⟨Z1155,(R Z4759 u102 102),Z1155,Z1155⟩,⟨Z1846,Z5264,Z1846,Z1846⟩,⟨(R u113 Z2605 113),(R Z6054 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z519,Z3861,Z519,Z519⟩,⟨Z1348,(R (R (R Z4873 u60 60) u102 102) u124 124),Z1348,Z1348⟩,⟨Z2136,(R Z5422 u102 102),Z2136,Z2136⟩,⟨Z2840,Z6386,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3305 126),(R Z6975 u88 88),(R u65 Z30 65)⟩,⟨Z722,(R Z4270 u20 20),Z722,Z722⟩,⟨(R (R u93 Z1499 93) u125 125),Z5061,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2299 45),Z5592,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z184,Z3506,(R (R Z7408 u16 16) u80 80),Z184⟩,⟨Z1030,(R (R Z4544 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1734,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2508 113),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3718,(R Z7571 u88 88),(R Z374 u16 16)⟩,⟨(R (R Z1199 u71 71) u88 88),(R (R Z4790 u20 20) u102 102),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z1871,(R (R Z5307 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2664,(R Z6130 u71 71),Z2664,Z2664⟩⟩,⟨⟨Z550,Z4006,Z550,Z550⟩,⟨Z1370,Z4917,Z1370,Z1370⟩,⟨Z2177,Z5447,Z2177,Z2177⟩,⟨(R Z2887 u104 104),(R Z6466 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3347,(R Z7100 u71 71),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4331,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5083 u20 20),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2331 45),Z5633,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),Z4651,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1791 u39 39),(R Z5201 u20 20),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),(R (R Z5840 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z466,Z3763,(R Z7669 u88 88),Z466⟩,⟨(R u29 Z1255 29),Z4815,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1949,(R Z5342 u20 20),Z1949,Z1949⟩,⟨(R u113 Z2719 113),Z6218,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z569,Z4066,Z569,Z569⟩,⟨Z1405,Z4954,Z1405,Z1405⟩,⟨Z2210,(R Z5475 u102 102),Z2210,Z2210⟩,⟨(R u113 Z2939 113),Z6562,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,(R (R Z7195 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z927,(R (R Z4410 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1590 93),Z5109,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z5667,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z276,Z3617,(R (R Z7448 u16 16) u80 80),Z276⟩,⟨Z1119,(R Z4735 u20 20),Z1119,Z1119⟩,⟨(R u40 Z1823 40),Z5231,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2557 113),Z5986,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z498,Z3821,Z7734,Z498⟩,⟨Z1317,Z4844,Z1317,Z1317⟩,⟨(R u40 Z2048 40),(R Z5377 u20 20),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2783 u102 102),(R (R Z6314 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z599,Z4134,Z599,Z599⟩,⟨Z1441,Z4987,Z1441,Z1441⟩,⟨Z2240,Z5521,Z2240,Z2240⟩,⟨Z2999,(R (R Z6736 u71 71) u88 88),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R Z3209 u125 125) 126),Z6907,(R u1 Z18 1)⟩,⟨Z671,Z4227,Z671,Z671⟩,⟨(R u29 Z1477 29),Z5037,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2277,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2277,Z2277⟩⟩,⟨⟨Z172,Z3465,(R (R Z7306 u16 16) u80 80),Z172⟩,⟨Z983,Z4514,Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5141,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z5722 u60 60) u102 102) u124 124),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R Z325 u39 39),Z3675,(R (R Z7481 u16 16) u80 80),(R Z325 u39 39)⟩,⟨Z1164,(R (R Z4765 u60 60) u124 124),Z1164,Z1164⟩,⟨Z1853,(R Z5278 u102 102),Z1853,Z1853⟩,⟨(R u113 Z2615 113),Z6074,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z531,Z3880,Z531,Z531⟩,⟨Z1353,(R (R Z4895 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2156,Z5427,Z2156,Z2156⟩,⟨Z2847,(R Z6402 u88 88),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R (R (R Z7038 u16 16) u71 71) u80 80),(R u1 Z36 1)⟩,⟨(R Z747 u16 16),(R Z4294 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),Z5066,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z5602,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z188,Z3528,(R (R Z7412 u16 16) u80 80),Z188⟩,⟨(R Z1037 u88 88),(R (R Z4578 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1752,(R (R Z5175 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u113 Z2512 113),(R (R Z5780 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104),Z3725,Z7581,(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104)⟩,⟨Z1205,(R (R (R Z4796 u20 20) u60 60) u124 124),Z1205,Z1205⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5316 u20 20),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2673,(R Z6154 u71 71),Z2673,Z2673⟩⟩,⟨⟨Z556,(R Z4016 u102 102),Z556,Z556⟩,⟨Z1383,Z4931,Z1383,Z1383⟩,⟨Z2183,(R (R Z5451 u60 60) u124 124),Z2183,Z2183⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6482 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3355,(R (R Z7117 u71 71) u88 88),(R u65 Z68 65)⟩,⟨Z901,Z4354,Z901,Z901⟩,⟨(R u29 Z1555 29),Z5089,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z249,Z3581,(R (R (R Z7432 u16 16) u80 80) u88 88),Z249⟩,⟨Z1091,(R (R Z4663 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1799,Z5209,Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z5853,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z476,Z3773,(R Z7674 u88 88),Z476⟩,⟨Z1278,Z4820,Z1278,Z1278⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R (R Z5349 u20 20) u60 60) u124 124),(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨Z2750,(R Z6246 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z579,Z4082,Z579,Z579⟩,⟨Z1409,Z4962,Z1409,Z1409⟩,⟨Z2217,Z5488,Z2217,Z2217⟩,⟨(R (R Z2968 u60 60) u62 62),Z6582,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨Z113,Z3427,Z7239,Z113⟩,⟨Z933,(R Z4434 u102 102),Z933,Z933⟩,⟨Z1606,Z5115,Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z287,Z3632,(R (R Z7454 u16 16) u80 80),Z287⟩,⟨Z1131,Z4740,Z1131,Z1131⟩,⟨Z1827,(R Z5238 u102 102),Z1827,Z1827⟩,⟨(R u49 Z2577 49),Z6006,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z503,Z3825,Z7749,Z503⟩,⟨Z1327,Z4852,Z1327,Z1327⟩,⟨(R u40 (R Z2055 u39 39) 40),(R (R Z5386 u20 20) u102 102),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R u63 Z2796 63),(R (R Z6334 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z606,(R Z4154 u102 102),Z606,Z606⟩,⟨Z1447,Z4997,Z1447,Z1447⟩,⟨Z2244,Z5526,Z2244,Z2244⟩,⟨(R u63 Z3018 63),(R (R Z6783 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 (R Z3235 u61 61) 63),(R (R Z6935 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z695 u16 16),Z4239,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1486 93),Z5043,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2286,(R (R Z5569 u60 60) u124 124),Z2286,Z2286⟩⟩,⟨⟨Z176,Z3491,Z7356,Z176⟩,⟨Z988,Z4527,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5145 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z5735 u60 60) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u40 Z357 40),Z3699,(R (R Z7487 u16 16) u80 80),(R u40 Z357 40)⟩,⟨Z1170,Z4773,Z1170,Z1170⟩,⟨Z1860,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1860,Z1860⟩,⟨(R Z2649 u60 60),Z6090,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z541,Z3884,Z541,Z541⟩,⟨Z1357,Z4907,Z1357,Z1357⟩,⟨Z2160,(R Z5434 u102 102),Z2160,Z2160⟩,⟨(R u40 Z2852 40),Z6426,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R (R (R Z7071 u16 16) u71 71) u80 80),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),Z4313,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),(R Z5608 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z192,Z3540,(R (R Z7417 u16 16) u80 80),Z192⟩,⟨(R Z1041 u88 88),(R Z4595 u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1761 u102 102),Z5183,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2516 113),(R Z5798 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3737,Z7614,(R u1 Z420 1)⟩,⟨Z1215,Z4802,Z1215,Z1215⟩,⟨(R u40 Z1927 40),(R Z5322 u20 20),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z2678 u124 124),(R (R Z6174 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z560,Z4036,Z560,Z560⟩,⟨Z1388,(R Z4942 u20 20),Z1388,Z1388⟩,⟨Z2187,Z5459,Z2187,Z2187⟩,⟨(R u49 Z2902 49),Z6498,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z87,Z3373,(R Z7139 u71 71),Z87⟩,⟨(R Z907 u20 20),Z4370,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),(R Z5093 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5654 u102 102),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z262,Z3591,(R (R Z7437 u16 16) u80 80),Z262⟩,⟨Z1106,(R (R Z4697 u60 60) u124 124),Z1106,Z1106⟩,⟨(R u103 Z1809 103),Z5217,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2549 113),Z5954,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z486,Z3795,Z7692,Z486⟩,⟨(R u93 Z1292 93),Z4827,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z5357 u20 20),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨(R Z2760 u62 62),Z6270,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z586 u16 16),Z4097,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1413,Z4973,Z1413,Z1413⟩,⟨Z2225,Z5495,Z2225,Z2225⟩,⟨(R (R Z2972 u60 60) u62 62),Z6638,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,Z7273,(R u65 Z128 65)⟩,⟨(R Z959 u20 20),Z4450,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1629 u16 16),Z5121,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2435,Z5693,Z2435,Z2435⟩⟩,⟨⟨(R Z296 u102 102),Z3639,(R (R Z7459 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R Z1143 u88 88),Z4751,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z1831 40),(R Z5249 u102 102),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2587 49),Z6022,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z507,Z3848,Z7781,Z507⟩,⟨Z1333,(R Z4859 u102 102),Z1333,Z1333⟩,⟨Z2107,(R Z5404 u20 20),Z2107,Z2107⟩,⟨(R u103 Z2816 103),Z6350,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z613 u80 80),Z4174,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1456,Z5006,Z1456,Z1456⟩,⟨Z2251,Z5535,Z2251,Z2251⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6791 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3273 63),(R (R Z6941 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z718 u80 80),(R Z4256 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5057 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u124 124),Z5577,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z180,Z3498,(R (R (R Z7399 u16 16) u80 80) u88 88),Z180⟩,⟨Z1023,Z4538,Z1023,Z1023⟩,⟨Z1723,(R Z5158 u102 102),Z1723,Z1723⟩,⟨(R u49 Z2502 49),(R (R Z5744 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z365,Z3710,Z7522,Z365⟩,⟨(R (R Z1195 u71 71) u88 88),(R Z4784 u20 20),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R Z1867 u104 104),Z5299,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6114 u71 71),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z545,Z3982,Z545,Z545⟩,⟨Z1362,(R Z4912 u102 102),Z1362,Z1362⟩,⟨Z2171,Z5439,Z2171,Z2171⟩,⟨Z2867,Z6442,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R (R (R Z7076 u16 16) u71 71) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4318,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5076 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),(R Z5619 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3547,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z206 1)⟩,⟨(R u29 Z1051 29),(R Z4608 u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1786 u39 39),(R Z5195 u20 20),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2521 113),(R Z5807 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3758,(R Z7636 u88 88),(R u65 Z447 65)⟩,⟨(R Z1224 u20 20),Z4808,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z1936 40),(R Z5330 u20 20),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2693 49),Z6194,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z564,(R (R Z4040 u60 60) u124 124),Z564,Z564⟩,⟨Z1394,(R Z4948 u20 20),Z1394,Z1394⟩,⟨Z2197,Z5468,Z2197,Z2197⟩,⟨(R u113 Z2927 113),Z6546,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u1 Z91 1)⟩,⟨Z922,(R Z4386 u102 102),Z922,Z922⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5099 u60 60) u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2383 45),Z5659,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z267,Z3613,(R (R Z7443 u16 16) u80 80),Z267⟩,⟨Z1114,(R (R Z4710 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u40 Z1819 40),Z5225,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2553 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z492,Z3813,Z7703,Z492⟩,⟨Z1307,(R (R Z4835 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u40 Z2044 40),(R Z5368 u20 20),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 Z2771 126),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4111 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1425,Z4981,Z1425,Z1425⟩,⟨Z2236,(R (R Z5503 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u126 Z2989 126),(R (R Z6716 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨Z141,Z3454,(R (R Z7297 u16 16) u80 80),Z141⟩,⟨Z968,Z4470,Z968,Z968⟩,⟨Z1639,Z5127,Z1639,Z1639⟩,⟨(R u40 Z2452 40),(R (R Z5699 u60 60) u124 124),(R u40 Z2452 40),(R u40 Z2452 40)⟩⟩,⟨⟨Z302,Z3645,(R (R Z7470 u16 16) u80 80),Z302⟩,⟨(R Z1147 u88 88),Z4755,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z1835 40),Z5254,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2591 49),(R (R Z6041 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z511,Z3854,Z511,Z511⟩,⟨Z1341,(R (R Z4865 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u109 Z2121 109),(R (R (R Z5412 u20 20) u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2823 103),Z6366,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z617 u80 80),Z4194,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1465 u124 124),Z5015,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2260,(R (R Z5539 u60 60) u124 124),Z2260,Z2260⟩,⟨(R (R Z3050 u124 124) u127 127),Z6839,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40766 ok40766)
