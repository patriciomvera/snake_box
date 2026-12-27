import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s35753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 8707908128071660404772) (lf 57349)) (node (lf 99517413499013) (lf 109962102440008) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091037) (lf 7822284265248361283614) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 123159664394326) (lf 1827031) (lf 1827031))) (node (node (lf 4899020807) (lf 3539287) (lf 4899020807) (lf 4899020807)) (node (lf 59926403915789) (lf 6346391613663047041048) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 783720898397323308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 101164197019656) (lf 6912794663) (lf 6912794663))) (node (node (lf 18253725704) (lf 89620802142238) (lf 18253725704) (lf 18253725704)) (node (lf 64325255864357) (lf 7896161310237346398232) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028197523471) (lf 123156980039726) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 108861181181966) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558569) (lf 1008911880117026880) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430150857) (lf 109964048269376) (lf 14430150857) (lf 14430150857)) (node (lf 1139544861982818492) (lf 129753378816036) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1335443) (lf 3391797) (lf 9445777892120896274470) (lf 1335443)) (node (lf 96218610196615) (lf 1135019264605519939) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819226783) (lf 86868935426078) (lf 12819226783) (lf 12819226783)) (node (lf 876647) (lf 114359612309516) (lf 876647) (lf 876647))) (node (node (lf 900812293645844612) (lf 3309923) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906349229) (lf 756688307798474776) (lf 15906349229) (lf 15906349229)) (node (lf 15638012103) (lf 105564659515436) (lf 15638012103) (lf 15638012103)) (node (lf 13282128667113555558440) (lf 8560036922513145774088) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108257235091) (lf 116558702215235) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 810734804814692382) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839151123) (lf 109963242962996) (lf 5839151123) (lf 5839151123)) (node (lf 16309182643) (lf 1071971070053826574) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094446217) (lf 1135014320024813612) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703145) (lf 1278030) (lf 106115288703145) (lf 106115288703145)) (node (lf 761939) (lf 9298113881832055013440) (lf 761939) (lf 761939)) (node (lf 70926889394241) (lf 13960151096) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 1098992671441977412) (lf 13221568645)) (node (lf 31338833174537) (lf 14362632278) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 774711500119310376) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1704091) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 3162487) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819226791) (lf 783709905562746904) (lf 12819226791) (lf 12819226791)) (node (lf 15772262603) (lf 963864885774172204) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1098992667415445512) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 810734798842003486) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508503) (lf 1134999475544096808) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295916741) (lf 123157382692916) (lf 14295916741) (lf 14295916741)) (node (lf 1135041812513980628) (lf 936849887495389204) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414155484147122316) (lf 954862082686738484) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516139) (lf 8264898036627138740254) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 13690847308) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 129755660517446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 3457357) (lf 1099008065410072684) (lf 4764917767)) (node (lf 15637749925) (lf 16912769148) (lf 15637749925) (lf 15637749925)) (node (lf 125908377247941) (lf 864783494948585512) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1044926383417786406) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154370575) (lf 85772108062744) (lf 3154370575) (lf 3154370575)) (node (lf 11678351528) (lf 9297978751853001097240) (lf 11678351528) (lf 11678351528)) (node (lf 121510062301381) (lf 8265006131814288850990) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590605) (lf 134149814779916) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118208171548823) (lf 107212987826206) (lf 118208171548823) (lf 118208171548823)) (node (lf 100617327796375) (lf 963869286773473332) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248672326) (lf 112162400469046) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007731) (lf 135249997512726) (lf 1007731) (lf 1007731))) (node (node (lf 319523) (lf 918841539252813888) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 95668115193886) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1008923970718318670) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 134156257230956) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 8707691956389057855526) (lf 1106053)) (node (lf 8412526040113757855906) (lf 13422362691) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 105563719991326) (lf 4362592303) (lf 4362592303)) (node (lf 1585337444088922204) (lf 1135030259722092640) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 4899282953) (lf 3473755) (lf 4899282953) (lf 4899282953)) (node (lf 11068532865973856059404) (lf 7084261376612771282968) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259987013) (lf 7527082324569524437036) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 107213927710764) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 963853890657894424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879339945998) (lf 7084369478396991160372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926084186217) (lf 130851414065166) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 31337759301641) (lf 864785690951942188) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 13423050824) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430052505) (lf 8265060184905422045248) (lf 14430052505) (lf 14430052505)) (node (lf 17248936159) (lf 101166210285606) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 1062963873617641528) (lf 1409359877)) (node (lf 100617059360903) (lf 123151745400899) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 116558836432926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 114358739755022) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3260777) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 6715389545532692463640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 8265060173910305767468) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 8560117987306438590472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 86321931657349) (lf 10469900355) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702859460757) (lf 1008893188419354654) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309215443) (lf 8265060178308352278580) (lf 16309215443) (lf 16309215443)) (node (lf 64329148440629) (lf 9445795893325266255886) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 828746454143238280) (lf 107214061289518) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7084382990303170461848) (lf 1135023664799907924) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778323) (lf 1008911877164236864) (lf 778323) (lf 778323)) (node (lf 17248821441) (lf 134152767569976) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 9445777908613570691140) (lf 11074183301)) (node (lf 57728185999397) (lf 123156241973344) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 95668786282536) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 15973179502) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093893) (lf 3449251) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 7084360455804573614104) (lf 16040583343) (lf 16040583343)) (node (lf 59928551661581) (lf 9298167914032467279916) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662957) (lf 9003074032256896827400) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1237015) (lf 864777994370547742) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 94568469610540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832804037) (lf 138550545711156) (lf 14832804037) (lf 14832804037)) (node (lf 9298262528114529304756) (lf 1062963871201722388) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960965571011592206) (lf 12080144436) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558540946620442) (lf 6715389548831227346974) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 999920077649821850) (lf 9298113888429124780108) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3211529) (lf 140750776959046) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 1153055658985128052) (lf 11208302727)) (node (lf 15637749897) (lf 756690509506084888) (lf 15637749897) (lf 15637749897)) (node (lf 8412634141899923931268) (lf 918826690477129768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 76974940848136) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 819744752580083736) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 864774698855563288) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 918829986730311726) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 1044949472155336716) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 100615985488019) (lf 1134993975838007326) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 1135006072613863476) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248573974) (lf 12214452278) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419772) (lf 9445561710542689075222) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1466531) (lf 107215269527616) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 810734799580200990) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 15033172046) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 135255903092846) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 936857585284857894) (lf 1597573)) (node (lf 1368103) (lf 112155421147203) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 918821190637289502) (lf 4228243487) (lf 4228243487)) (node (lf 193522637217886) (lf 738675560167014408) (lf 193522637217886) (lf 193522637217886))) (node (node (lf 110511187370119) (lf 3408225) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218155) (lf 8264852997332330070040) (lf 15906218155) (lf 15906218155)) (node (lf 1477220814650114056) (lf 9297969755648862617644) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577781959) (lf 140746616209416) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 105564056289344) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 123155503644696) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027423944) (lf 864790089736650804) (lf 14027423944) (lf 14027423944)) (node (lf 1990771) (lf 9445471634152094990350) (lf 1990771) (lf 1990771))) (node (node (lf 1261038683667218452) (lf 94568939372588) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11511056563710617518104) (lf 1008918477186793548) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 15101141145) (lf 954868679756595264) (lf 15101141145) (lf 15101141145)) (node (lf 140753999085790) (lf 127554489745446) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 1153035866165215288) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 1597518) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441222253865320504) (lf 117658348077086) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1990887) (lf 11141341222) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 8264916047727113371672) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15638077641) (lf 1008900880974069804) (lf 15638077641) (lf 15638077641)) (node (lf 7449976939) (lf 936856483759947784) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235077) (lf 1597596) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 774711505353801768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1008905279020580916) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 107762072190996) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269907) (lf 11678277678) (lf 1269907) (lf 1269907)) (node (lf 864792845495894168) (lf 123155772211296) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 680011) (lf 138551351017536) (lf 680011) (lf 680011)) (node (lf 3187075) (lf 13960249412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3293511) (lf 1098992671576195142) (lf 1105927)) (node (lf 101716168335525) (lf 15033172035) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412161093) (lf 98967321215016) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 16510050422) (lf 7852564549) (lf 7852564549))) (node (node (lf 918820095354028164) (lf 3391869) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403384971407) (lf 810731503327019032) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285601153036) (lf 98967723868206) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792429613) (lf 90169349013516) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 47830836371475) (lf 918821190502998046) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957927) (lf 11544002604) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295802005) (lf 8265006136212335362102) (lf 14295802005) (lf 14295802005)) (node (lf 13798700558169410289718) (lf 101165136543766) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 105014031999119) (lf 954863182198366262) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548443) (lf 8264916051025648255006) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1008918474234003532) (lf 8389402717) (lf 8389402717)) (node (lf 3408145) (lf 16376266868) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 819740904289386520) (lf 11745468587) (lf 11745468587)) (node (lf 47834058006599) (lf 11274928168) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 8559928836122088685576) (lf 7986815079) (lf 7986815079))) (node (node (lf 86871016292486) (lf 1008913529116033048) (lf 86871016292486) (lf 86871016292486)) (node (lf 12148170899) (lf 7822338305145354944536) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 963865983540903982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413527748780) (lf 82472901722126) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118208171532423) (lf 878297596123529256) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 963870386285101110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038151) (lf 117659958689846) (lf 14967038151) (lf 14967038151)) (node (lf 141304224719085) (lf 1107999867609726998) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88253503491431971867082756) (lf 13087801408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559213) (lf 9297969747952281223198) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 16912449614) (lf 6510338127) (lf 6510338127)) (node (lf 3490079) (lf 140753998184566) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 1098992669428711462) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1008918479804039244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581247) (lf 112160789856286) (lf 1581247) (lf 1581247)) (node (lf 15101305041) (lf 1044920334828765192) (lf 15101305041) (lf 15101305041))) (node (node (lf 110512261111941) (lf 3514795) (lf 110512261111941) (lf 110512261111941)) (node (lf 12684992677) (lf 6641584554839210524696) (lf 12684992677) (lf 12684992677)) (node (lf 110514274869385) (lf 9297978762848117375020) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 8707601867903835865096) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801155093) (lf 112160655638595) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 138548666662936) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 105565196386356) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 936849887092736014) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462613) (lf 107213927350316) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 116558702215246) (lf 101717107974297) (lf 101717107974297)) (node (lf 117661972889752) (lf 1135012667535769664) (lf 117661972889752) (lf 117661972889752)) (node (lf 135255903944894) (lf 135251071254566) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 936857587298123844) (lf 4630814725)) (node (lf 1384489) (lf 14228414548) (lf 1384489) (lf 1384489)) (node (lf 12953559225) (lf 10604118046) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 13154345028) (lf 1925315) (lf 1925315))) (node (node (lf 3020005387) (lf 3457393) (lf 3020005387) (lf 3020005387)) (node (lf 11142328850567594819598) (lf 6715398552731947221016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560226109437932765320) (lf 8265096202707324796972) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 9445624753240890982408) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136348821) (lf 756694358199435294) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 963862689703706664) (lf 1499191) (lf 1499191)) (node (lf 12544200348022960848916) (lf 8265096207105371308084) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664461525) (lf 129752305074196) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 846763051944411276) (lf 878301994975412276) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499755) (lf 138548935098480) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 13422690376) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 135253084520516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 1062977069367787624) (lf 4764803079)) (node (lf 15637749927) (lf 1335408) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115943859833552900) (lf 100066832859176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 828752501791981604) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828892453707908) (lf 3506557) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953444525) (lf 7527091320773662916632) (lf 12953444525) (lf 12953444525)) (node (lf 114912724082829) (lf 100067235512366) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824868412175078228012) (lf 108861046964236) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 100615582834835) (lf 963877533244899358) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505339063) (lf 1135002774078980142) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 109963377180726) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 127553416003606) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581552459926) (lf 12214362166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466539) (lf 7084333437505344225310) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1135019264605814860) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 134155988795496) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 1008892088639291416) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 1008898683024703528) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 936831194992132104) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 10201096216) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 9298077831044803428376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 1135002771931119662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856700463) (lf 90169483231246) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7895918115861830975622) (lf 1008913530189774888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 918839887569453120) (lf 1515577) (lf 1515577)) (node (lf 16577650839) (lf 12214730806) (lf 16577650839) (lf 16577650839)) (node (lf 1153060609204256988) (lf 107763145932836) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88255274414894044026257412) (lf 918844288233209928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 819742001116659742) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 14227996756) (lf 6375989279) (lf 6375989279)) (node (lf 3227941) (lf 9445480653445977653284) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286727) (lf 3211559) (lf 9003074047650059616292) (lf 286727)) (node (lf 125906229502117) (lf 109964249923656) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808193998979228) (lf 7896071241543333707806) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14967038111) (lf 14362214486) (lf 14967038111) (lf 14967038111))) (node (node (lf 1677795333) (lf 3359067) (lf 1677795333) (lf 1677795333)) (node (lf 11068316684945203691532) (lf 6420178589958019465240) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8486466154191170060422) (lf 7895990184446622285868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 107761266884616) (lf 16040927463) (lf 16040927463))) (node (node (lf 18253709320) (lf 107212988186654) (lf 18253709320) (lf 18253709320)) (node (lf 64325255864341) (lf 8265096191712208519192) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879339946054) (lf 9298167915131978907694) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856946281) (lf 13959806990) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 810742501865848876) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 105563586166848) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430150809) (lf 918839882334961728) (lf 14430150809) (lf 14430150809)) (node (lf 17249001711) (lf 134151425392676) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1597587) (lf 3424565) (lf 936856486981173304) (lf 1597587)) (node (lf 127005338443943) (lf 1135019269370642508) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564847) (lf 10603839518) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 675618017685717006) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 3342691) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906218125) (lf 92369177608216) (lf 15906218125) (lf 15906218125)) (node (lf 13490512009) (lf 8265042159511796252716) (lf 13490512009) (lf 13490512009)) (node (lf 128108474212521) (lf 8707610875103090622472) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516339626131) (lf 117658684194902) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 864778000343236638) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 918833285265195060) (lf 14430150867) (lf 14430150867)) (node (lf 1108019665060905138) (lf 1107999867072856078) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10268876937) (lf 864786796906020910) (lf 10268876937) (lf 10268876937)) (node (lf 106115288703129) (lf 138548935098446) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 8265105220901695832128) (lf 761931) (lf 761931)) (node (lf 70926084087873) (lf 127555697705016) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 1107999870696734788) (lf 10000375941)) (node (lf 57728185999399) (lf 14362001475) (lf 57728185999399) (lf 57728185999399)) (node (lf 581699) (lf 7895981175048344272936) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1704059) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093899) (lf 3252619) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745419407) (lf 95667712540696) (lf 11745419407) (lf 11745419407)) (node (lf 13758980235) (lf 117659287601196) (lf 13758980235) (lf 13758980235)) (node (lf 62129722712141) (lf 1107999866670202888) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7822230218758660702340) (lf 878300893987373086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 810742501396086828) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443416787) (lf 9298167918430513791028) (lf 16443416787) (lf 16443416787)) (node (lf 1135041812513980596) (lf 9445561709443177447444) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302559) (lf 1008905279020490804) (lf 1302559) (lf 1302559)) (node (lf 516123) (lf 92369580261406) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 1135019264605536332) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 130855172161606) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 1153051260938616940) (lf 4765048839)) (node (lf 128104447385737) (lf 16912449603) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 105564391079976) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1044936279022436408) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301854223) (lf 774708756306296856) (lf 5301854223) (lf 5301854223)) (node (lf 12886327468) (lf 864774696573861912) (lf 12886327468) (lf 12886327468)) (node (lf 130306155323589) (lf 864786793483468846) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 135249326424076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615582834823) (lf 10940039198) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968418983) (lf 1008905283047260212) (lf 135801968418983) (lf 135801968418983)) (node (lf 12617996332616565440534) (lf 9298077847537477845046) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2072701) (lf 140747555733526) (lf 2072701) (lf 2072701))) (node (node (lf 1351843) (lf 105558351306816) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 9297942726354516951070) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 117655261069390) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 135255768875116) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 9002839861568947552294) (lf 1138821)) (node (lf 8412490009117514285188) (lf 13423370312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 9298023791147809767454) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818524) (lf 138553498501216) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 40134926082057) (lf 3539291) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865973856010252) (lf 7526983234382605828120) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 40136939708425) (lf 810742496161595436) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 129751499767816) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 95668451639342) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 117657945423896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879339913230) (lf 819754093462863924) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723052) (lf 134149948997646) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 31337759285257) (lf 878307491996762156) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 112160655654988) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101239497) (lf 918839884616663104) (lf 15101239497) (lf 15101239497)) (node (lf 17248936127) (lf 107763280150566) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 1071971072872398904) (lf 2483101701)) (node (lf 127005875364007) (lf 123158389325902) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664705601592) (lf 9298113863140357341214) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876163) (lf 10403086356) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 7084324427007554584600) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 112161729380396) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 8707691939896383438856) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516339658901) (lf 13087506544) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322458773) (lf 86871888494622) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 918833287546896436) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 9445804900524521013262) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 253979) (lf 954858784151855150) (lf 253979) (lf 253979)) (node (lf 864792845495992488) (lf 1008923974744932438) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778315) (lf 123158187999296) (lf 778315) (lf 778315)) (node (lf 141304224555201) (lf 135252279214136) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 1044949476047650886) (lf 13221666949)) (node (lf 57727112224777) (lf 123152819290179) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 6715425583125804515368) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 16375513115) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452239) (lf 7527082313574408159256) (lf 16040452239) (lf 16040452239)) (node (lf 12249124504285601153092) (lf 11543642156) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930637) (lf 9445840926023005159432) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 30238650343447) (lf 900806791725080606) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 954857689472204844) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482325) (lf 7527136373262611120182) (lf 16443482325) (lf 16443482325)) (node (lf 1135041811574325428) (lf 1153035863749296148) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10551960982613777399830) (lf 1135006073083625524) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564861) (lf 7084324430306089467934) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 963882477960216652) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 15570960488) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 774704908015599640) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670170696942895236) (lf 112161460944936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 8707493781512778776584) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911371) (lf 864780748853870616) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 105563317338136) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 7896125293534955274286) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930598572) (lf 1062963870664851468) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118208171532435) (lf 1135014319085289502) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 864791194482769974) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134471) (lf 1135007169977630774) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658288700) (lf 936856484699471894) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351717) (lf 12885426211) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 8264952079822667284510) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 1135030259721961550) (lf 16980353181) (lf 16980353181)) (node (lf 3408159) (lf 140753461313646) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 1044949473900167206) (lf 1138823)) (node (lf 30239724216359) (lf 954875282128011340) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 7896125284738862252062) (lf 12953575607) (lf 12953575607)) (node (lf 193522637217884) (lf 747682759421771784) (lf 193522637217884) (lf 193522637217884))) (node (node (lf 110512261111943) (lf 3440993) (lf 110512261111943) (lf 110512261111943)) (node (lf 95119232770189) (lf 711652311524687896) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 819749695416352812) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 6125057697579801018376) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161436819) (lf 105563585798208) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025331) (lf 9298167903037351002136) (lf 134702591025331) (lf 134702591025331)) (node (lf 15034097868) (lf 7896071253637961613364) (lf 15034097868) (lf 15034097868)) (node (lf 7986913395) (lf 936839991487938574) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261038683667218440) (lf 963877534184423468) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11511056563710483300376) (lf 112160655933516) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 123159665344712) (lf 1008911876090347584) (lf 123159665344712) (lf 123159665344712)) (node (lf 140753999085758) (lf 129753513033766) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 8707908139066776682552) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 138546787237955) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441222253865304120) (lf 1008893185466564638) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1892547) (lf 12349300792) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3309935) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 774702706307989528) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027399305) (lf 94565516820524) (lf 14027399305) (lf 14027399305)) (node (lf 7449960491) (lf 8707745983091911983112) (lf 7449960491) (lf 7449960491))) (node (node (lf 117110136316053) (lf 138549405122684) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 864783497901375528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158341) (lf 98963563331636) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 108861583835156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269899) (lf 13087653934) (lf 1269899) (lf 1269899)) (node (lf 864792845361676440) (lf 15033663584) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 104576584825608356753915930) (lf 112163608428616) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3219847) (lf 127556503011396) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1107999870830952518) (lf 1006706695)) (node (lf 92919941079177) (lf 15033983072) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115943860034904130) (lf 7084369471799921393704) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 16509788278) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 98966247473176) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601103884) (lf 819750794927980590) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 59930162339885) (lf 91268860657676) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 47832447049751) (lf 89620801503262) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 1135001674567352364) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443416725) (lf 864791191529979958) (lf 16443416725) (lf 16443416725)) (node (lf 16577880279) (lf 107762206408726) (lf 16577880279) (lf 16577880279))) (node (node (lf 122606218043535) (lf 963877534855512118) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564851) (lf 774706004842872862) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 123158993305676) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 16510484598) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 918820096091717656) (lf 11611234443) (lf 11611234443)) (node (lf 56630687948871) (lf 1134999473396236328) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 81372987424776) (lf 7047274567) (lf 7047274567))) (node (node (lf 95667109314694) (lf 89620399128600) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308936883) (lf 7896125281440327368728) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 1008901980485697582) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 6051207674188580175886) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 900812295390167080) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 1008906382558887990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038103) (lf 1008906379606097974) (lf 14967038103) (lf 14967038103)) (node (lf 141304224719069) (lf 1153035863883513878) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274414894044227608610) (lf 1135012670153392192) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559197) (lf 7527091324072197799966) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 117661971955796) (lf 6510338079) (lf 6510338079)) (node (lf 3522847) (lf 6789149506826970382372) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 1107999868683468838) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 112163273179212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292335) (lf 9298077834343338311710) (lf 12819292335) (lf 12819292335)) (node (lf 17248821469) (lf 1098963530357309448) (lf 17248821469) (lf 17248821469))) (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611185293) (lf 6715371531134182948888) (lf 11611185293) (lf 11611185293)) (node (lf 14027399367) (lf 864785691690139692) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960349040712) (lf 9445471630853560107016) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980840614172431630340) (lf 112163273539660) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 756691609286148126) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 9298023803242437673012) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 936857583674245134) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893333) (lf 11544059948) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719529) (lf 117658213859406) (lf 106115288719529) (lf 106115288719529)) (node (lf 123159665246360) (lf 7896161332227578953792) (lf 123159665246360) (lf 123159665246360)) (node (lf 2105473) (lf 140748629475366) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9445624786226239815748) (lf 9463472261)) (node (lf 31338833174565) (lf 14227767363) (lf 31338833174565) (lf 31338833174565)) (node (lf 17248559293) (lf 1134993975838375966) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 13288128539) (lf 1925283) (lf 1925283))) (node (node (lf 5167489035) (lf 3482023) (lf 5167489035) (lf 5167489035)) (node (lf 11745452199) (lf 7084333434206809341976) (lf 11745452199) (lf 11745452199)) (node (lf 1663051) (lf 116559775957036) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1044949471886901256) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 774708756708950046) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796967) (lf 1008898685977493544) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262509879316) (lf 954862084565925940) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664461493) (lf 134150351650836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990878240020267148) (lf 864790095440904244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499739) (lf 16912711804) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 138551887888456) (lf 1810587) (lf 1810587)) (node (lf 3416479) (lf 140750642741316) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617368583) (lf 3375437) (lf 1071984268622545000) (lf 2617368583)) (node (lf 101716168335497) (lf 917571) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747322053) (lf 9297978760649094119464) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1044925283906158628) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 12953444521) (lf 819738700300075032) (lf 12953444521) (lf 12953444521)) (node (lf 130305886871749) (lf 7527136368864564609070) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 13959790604) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118207768879251) (lf 1008895937332641822) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 819754098697355316) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 918834384776822838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 129752439291926) (lf 16577650871) (lf 16577650871))) (node (node (lf 999903581552459918) (lf 1135007169977540662) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466523) (lf 7895990176750040891422) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 138552156323916) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 135255500439656) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 85772108431384) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 123156577386536) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 8707538817509052563464) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739465) (lf 1134996726496591896) (lf 1006739465) (lf 1006739465)) (node (lf 1482805) (lf 83570400542744) (lf 1482805) (lf 1482805)) (node (lf 61028197556295) (lf 116559910174766) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503521126143666995246) (lf 91268994875406) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7896026205551489900690) (lf 107213658914856) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558581) (lf 105563585888320) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 138550679928886) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609204256956) (lf 108862657576996) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 99517413531813) (lf 109962102161480) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091061) (lf 100066161770526) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1135023662652325972) (lf 15101321431) (lf 15101321431)) (node (lf 3260709) (lf 8560118002699601379364) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548871) (lf 3260711) (lf 936849888703348774) (lf 548871)) (node (lf 125906229436549) (lf 13422362659) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 8265006123018195828766) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 138552827412566) (lf 1826975) (lf 1826975))) (node (node (lf 2751668233) (lf 3391835) (lf 2751668233) (lf 2751668233)) (node (lf 11068532865973856059428) (lf 6641539518842936737816) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1035945575395639430) (lf 95669054717996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 108860778528776) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 92369916756008) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 954846691403137048) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322848423038629232654) (lf 11677859886) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 70926084202605) (lf 127552879132686) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 13745439023113) (lf 810742495423397932) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 12886179904) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101255881) (lf 7822338327135587500096) (lf 15101255881) (lf 15101255881)) (node (lf 17249001695) (lf 135250937036836) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 936857586492817464) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 117653516173379) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564831) (lf 1134993975838097438) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 10403037198) (lf 1892581) (lf 1892581))) (node (node (lf 900812294652502150) (lf 3178857) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304812884133) (lf 6420241640352802766872) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399365) (lf 109962706092076) (lf 14027399365) (lf 14027399365)) (node (lf 128108541542600) (lf 9445480638052814864392) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108525670547) (lf 123156242333792) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996881045) (lf 86871888216094) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 7822338320538517733428) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 1153035863346642958) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 918829992434565166) (lf 12416393365) (lf 12416393365)) (node (lf 101716973658265) (lf 1008922875233304660) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007709) (lf 963875880890449984) (lf 1007709) (lf 1007709)) (node (lf 17249050849) (lf 129754720993336) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 1153035866970521668) (lf 11074117765)) (node (lf 57727112241161) (lf 1135024766928781398) (lf 57727112241161) (lf 57727112241161)) (node (lf 614467) (lf 94569274638376) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 15570526312) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835723) (lf 3277175) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040452263) (lf 9297942723055982067736) (lf 16040452263) (lf 16040452263)) (node (lf 1053954476615417994) (lf 1008900882047959084) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 59930564993069) (lf 8707908112678497615880) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7822230220957683957892) (lf 878301993499017246) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 819749700650844204) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916693) (lf 12080513076) (lf 14295916693) (lf 14295916693)) (node (lf 1135041812513849524) (lf 936857584076898324) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 34636696838159) (lf 98963563241524) (lf 34636696838159) (lf 34636696838159)) (node (lf 1007679) (lf 9297915704756752678942) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 8265096220299510841420) (lf 1728667) (lf 1728667)) (node (lf 3383707) (lf 134153707094086) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3539277) (lf 1108016364176457838) (lf 9597689991)) (node (lf 12416524425) (lf 16913031292) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172896167502018) (lf 109962437656616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 140751448268928) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301985295) (lf 878296495538143256) (lf 5301985295) (lf 5301985295)) (node (lf 12886327464) (lf 7896071238244798824472) (lf 12886327464) (lf 12886327464)) (node (lf 114912724033677) (lf 105564793733166) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 140746884644876) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118207768879239) (lf 10603749406) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968418967) (lf 98966516400180) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104422856248672278) (lf 1008906378532208694) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889558125) (lf 936839992024809494) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1368227) (lf 954868679756505152) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 7084360459103108497438) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 14362001486) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 140753327095916) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 9445561719338782097446) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1135017068199903304) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 8265042151815214858270) (lf 4228309039) (lf 4228309039)) (node (lf 1585337444088922204) (lf 16912449648) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234469) (lf 711652309242986520) (lf 11611234469) (lf 11611234469)) (node (lf 57729259986953) (lf 810742498443296812) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 134149546344456) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 98966986522676) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 9298122867041077215256) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100949364644899552838074382) (lf 8264961099116549947444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657395039200723048) (lf 135249460641806) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10330428896601853558792) (lf 900827139401121836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 954875281658249292) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101239449) (lf 112163071557696) (lf 15101239449) (lf 15101239449)) (node (lf 16577847519) (lf 108862791794726) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 1098992670636671032) (lf 4630585349)) (node (lf 127005338427527) (lf 1335374) (lf 127005338427527) (lf 127005338427527)) (node (lf 11806492703664705601592) (lf 8265105202209998159902) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 10403102742) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 7527046284777389129752) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490495625) (lf 9298077842039919706156) (lf 13490495625) (lf 13490495625)) (node (lf 128108541313192) (lf 9002839845076273135624) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 117108525703317) (lf 1335452) (lf 117108525703317) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 10604478494) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 112162266251316) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 936831195797438484) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286299) (lf 1008901984982138926) (lf 1286299) (lf 1286299)) (node (lf 864792845495992472) (lf 117658214072406) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007711) (lf 9298167925027583557696) (lf 1007711) (lf 1007711)) (node (lf 141304157438144) (lf 140749837434936) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 1062963874557165638) (lf 13221798021)) (node (lf 57728185999369) (lf 123158389456992) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663171) (lf 7084360464600666636328) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 16375832692) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218744414351) (lf 810731501045317656) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052438445024641036) (lf 138550008840236) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930605) (lf 81373255860236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47830836387863) (lf 900827138461597726) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 963864888726962220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832803989) (lf 864791189248278582) (lf 14832803989) (lf 14832803989)) (node (lf 2023543) (lf 90170020102166) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 1135006070465912884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548467) (lf 774706002561171486) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 117661435084876) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 15839395948) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 783712107270357016) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 954855485617061928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 78074452492296) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 918823944382414872) (lf 96217938911367) (lf 96217938911367)) (node (lf 7717953587) (lf 9298023787849274884120) (lf 7717953587) (lf 7717953587)) (node (lf 130305886822541) (lf 112161863598126) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 1153035863212425228) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782145171) (lf 878296496611885096) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 918834390011314230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650899) (lf 8265096208204882935862) (lf 16577650899) (lf 16577650899)) (node (lf 114852675792889672121417788) (lf 936857584211116054) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29140078370853) (lf 12886237248) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107757) (lf 810734801861902366) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 917582) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 135256305746036) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 1062963872409681958) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 954875276826345539) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575599) (lf 8265060166213724373022) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 828747552714588168) (lf 15101321425) (lf 15101321425))) (node (node (lf 92919001325701) (lf 3473761) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739125925) (lf 86871619387416) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490512069) (lf 8264961094718503436332) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 6789140484234552836104) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 107215269888064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 10201464856) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034097864) (lf 8265006135112823734324) (lf 15034097864) (lf 15034097864)) (node (lf 111830139851395719213236274) (lf 8707610878401625505806) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1261038683667202056) (lf 1008900885470511148) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 106115288719541) (lf 13691486284) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008923978503880856) (lf 105560633098304) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 140753998954686) (lf 130853024677926) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 9003056044246666379320) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 1008922871206674499) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575609) (lf 123155906297886) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 13153894427) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328842320922066958) (lf 94568200896536) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035209) (lf 11543363628) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 9445615746041636225032) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 138548935098435) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 92369446354984) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 12080234548) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 13959856148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 103914386137229) (lf 1135002771931029550) (lf 103914386137229) (lf 103914386137229)) (node (lf 516157) (lf 1135030261869674592) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 13422411848) (lf 1827037) (lf 1827037)) (node (lf 3285391) (lf 129755526299716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3375433) (lf 1153035867104739398) (lf 1543577607)) (node (lf 12416524455) (lf 1135030259721961539) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 819747496393097256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 17181139072) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828892453707914) (lf 3441021) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781505959233624260750) (lf 9297969744653746339864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 7896026214343152943150) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 101164465455116) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517546404981246148614) (lf 107212987547678) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669491) (lf 963865988238589998) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 105565330604086) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 108861718052886) (lf 16577880247) (lf 16577880247))) (node (node (lf 855771350710796430) (lf 1008913531129298998) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 94568603549726) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 9298167931624653324364) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 17181573248) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 85772108152856) (lf 15772000427) (lf 15772000427)) (node (lf 47834057990151) (lf 116559507521576) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 936830095480487944) (lf 7047274535) (lf 7047274535))) (node (node (lf 95668115988618) (lf 107212585173016) (lf 95668115988618) (lf 95668115988618)) (node (lf 12282388627) (lf 918817894384107544) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 95665028448302) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929871) (lf 6789077437138304417806) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 118209782145159) (lf 900812289283219496) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 12215091254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650887) (lf 123157516910646) (lf 16577650887) (lf 16577650887)) (node (lf 141304224653533) (lf 91270471270436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274378863047984037892) (lf 1135012667535679552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 7896026205547059920926) (lf 16980123837) (lf 16980123837)) (node (lf 6376054863) (lf 1008922872280514644) (lf 6376054863) (lf 6376054863)) (node (lf 3178789) (lf 8560036937906308562980) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3506479) (lf 1153035864957255718) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 13690830915) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 963857187447881758) (lf 12819292319) (lf 12819292319)) (node (lf 17248821457) (lf 1153006725885853704) (lf 17248821457) (lf 17248821457))) (node (node (lf 756688309476966532) (lf 3162467) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906218149) (lf 7084306412609045069848) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035271) (lf 7896071249239915102252) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040680) (lf 6789149491433807593480) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 86321931657363) (lf 10940022862) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 774706007795662878) (lf 103916265447573) (lf 103916265447573)) (node (lf 7718215763) (lf 8265042163909842763828) (lf 7718215763) (lf 7718215763)) (node (lf 16577880275) (lf 1044949472289554446) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893321) (lf 13087637548) (lf 10268893321) (lf 10268893321)) (node (lf 106115288719513) (lf 123155772080206) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159531028632) (lf 8265096213702441074752) (lf 123159531028632) (lf 123159531028632)) (node (lf 70926889525345) (lf 107764488110136) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 1044949475913433156) (lf 10000343173)) (node (lf 22542605918217) (lf 1135023662652096579) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559289) (lf 138549069316126) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 13288824902) (lf 1990851) (lf 1990851))) (node (node (lf 3020005381) (lf 3539315) (lf 3020005381) (lf 3020005381)) (node (lf 11745452175) (lf 783709903281045528) (lf 11745452175) (lf 11745452175)) (node (lf 5302231115) (lf 9298113870836938735660) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 1062963870396416008) (lf 16040943787) (lf 16040943787))) (node (node (lf 6641530511650192507012) (lf 878296495940796446) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 92369446633512) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308434414017740820) (lf 116560312827956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104664330421) (lf 135249863294996) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990895282651873428) (lf 864790088998453300) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1007677) (lf 6346436652957855711262) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 963882476215320652) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 13960265798) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3391821) (lf 1099005866386817128) (lf 4764852231)) (node (lf 12416524453) (lf 1597552) (lf 12416524453) (lf 12416524453)) (node (lf 125907840344261) (lf 7822284270745919422504) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 828753601303609382) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301723147) (lf 3383707) (lf 5301723147) (lf 5301723147)) (node (lf 12953428137) (lf 819738702581776408) (lf 12953428137) (lf 12953428137)) (node (lf 112713566560397) (lf 864786791201767470) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 127552744914956) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87421443301511) (lf 1008893184392585246) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669479) (lf 864790094971142196) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 7896125297933001785398) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 130851950936086) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8191210140077751713934) (lf 918839888039215168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1400987) (lf 8264925058224903012382) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 14227767374) (lf 16980386013) (lf 16980386013)) (node (lf 3211543) (lf 140753058660456) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1677795335) (lf 3424599) (lf 1677795335) (lf 1677795335)) (node (lf 1417261) (lf 10470227992) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 11275206696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 90169080578056) (lf 7986798663) (lf 7986798663))) (node (node (lf 149534520999944) (lf 1134990677303123992) (lf 149534520999944) (lf 149534520999944)) (node (lf 64324987412517) (lf 10201186328) (lf 64324987412517) (lf 64324987412517)) (node (lf 43435743043599) (lf 963865985285799982) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 101164599672846) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026202252887867526) (lf 11275624488) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813353) (lf 954868684588482624) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 8265042170506912530496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204125884) (lf 13959987236) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 99517145063557) (lf 109956397858883) (lf 99517145063557) (lf 99517145063557)) (node (lf 12684992669) (lf 7527136360068471586846) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 138552693194836) (lf 1843423) (lf 1843423)) (node (lf 3309861) (lf 9002839860469435924516) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 8560118003799113007142) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 13423108168) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 864777997390446622) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 15033303136) (lf 1843297) (lf 1843297))) (node (node (lf 4899151881) (lf 3440987) (lf 4899151881) (lf 4899151881)) (node (lf 11068532857727317475340) (lf 6715326495137909162008) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1646665) (lf 7084360466799689891884) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 13959757832) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 94568940011564) (lf 1543675923) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 116558433779736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920480632667160590) (lf 138550143057966) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 70926084202601) (lf 129751902421006) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 31337759301653) (lf 864785697394393132) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542185) (lf 1135012669683630144) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101255833) (lf 7896125303430559924288) (lf 15101255833) (lf 15101255833)) (node (lf 17249001663) (lf 140748495257636) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1044949475108126776) (lf 1089541)) (node (lf 127005875314855) (lf 123156241842254) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581121) (lf 8265096195010743402526) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 114359612325902) (lf 1925349) (lf 1925349))) (node (node (lf 900812294652502148) (lf 3211625) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130303739076749) (lf 6641602569237720039448) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 7896125292435443646508) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542568) (lf 936849886690082824) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117110136283283) (lf 10940022896) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460773) (lf 954849992890810398) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 7896125296833490157620) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415221) (lf 9003074035555431710734) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12416393353) (lf 95668451000366) (lf 12416393353) (lf 12416393353)) (node (lf 106115288604825) (lf 14228357204) (lf 106115288604825) (lf 106115288604825)) (node (lf 761883) (lf 117660629778496) (lf 761883) (lf 761883)) (node (lf 17249050817) (lf 130854232637496) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 8707908145663846449220) (lf 13221601413)) (node (lf 31338833158153) (lf 123152819290147) (lf 31338833158153) (lf 31338833158153)) (node (lf 680003) (lf 8264925063722461151272) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 15838961772) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3342711) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226767) (lf 6715425574329711493144) (lf 12819226767) (lf 12819226767)) (node (lf 1679437) (lf 123156845821996) (lf 1679437) (lf 1679437)) (node (lf 68727060930661) (lf 9445777875628221857800) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230220957885309060) (lf 864780749256523806) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93694038668630720082395158) (lf 864785696924631084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 1135006070466281524) (lf 117112149942421) (lf 117112149942421)) (node (lf 1103514964915290292) (lf 1044949472692207636) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551816850382935736334) (lf 12080930868) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 417835) (lf 6641602572536254922782) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 116561923440716) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 135253218738246) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 1153052360450244718) (lf 10134560903)) (node (lf 15637881001) (lf 711654513232298008) (lf 15637881001) (lf 15637881001)) (node (lf 7822338331541218279556) (lf 8265060171711282511912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1099008059235991579) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863536647) (lf 810737553325326360) (lf 43433863536647) (lf 43433863536647)) (node (lf 12886311080) (lf 8265006119719660945432) (lf 12886311080) (lf 12886311080)) (node (lf 130306155323533) (lf 109962840309806) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 936849886958518284) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782161559) (lf 13087522846) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 12080873524) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419007622332438) (lf 100063074959414) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 114852675792889672658419804) (lf 936849887629606934) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1400995) (lf 105560633008192) (lf 1400995) (lf 1400995)) (node (lf 8389140541) (lf 7527082316872943042590) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 123152819290190) (lf 16980353229) (lf 16980353229)) (node (lf 3522841) (lf 134156391448686) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 936856485773213734) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1135017065582231619) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 109961766567966) (lf 4228309023) (lf 4228309023)) (node (lf 1585337444088922204) (lf 10402988040) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 92919001325703) (lf 3375457) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611234445) (lf 7895918115857467949080) (lf 11611234445) (lf 11611234445)) (node (lf 57729259970569) (lf 98967589650476) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 135249057988616) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 100066498150454) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 1008889886931681304) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 100067638165556) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657395039200706664) (lf 140747018862606) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1261021641035644936) (lf 918841537910636588) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11511025036863824265240) (lf 963882480913006668) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14295834777) (lf 9298077853035035983936) (lf 14295834777) (lf 14295834777)) (node (lf 16577847487) (lf 13960003622) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1107999869891428408) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 639043) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441222253865320508) (lf 963857189192777758) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1925351) (lf 11007123492) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 7895981166252251250712) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 963864884029276204) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108407095464) (lf 9445561702846107680776) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 99516071190661) (lf 1278019) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 1134993977985957918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 9298077846437966217268) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 64328208916533) (lf 101165002326036) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1302683) (lf 1008913530592428078) (lf 1302683) (lf 1302683)) (node (lf 833265998702641304) (lf 14362574934) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778267) (lf 12885819456) (lf 778267) (lf 778267)) (node (lf 3162371) (lf 108864805060676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 1071971073811923014) (lf 7231862348606289805445)) (node (lf 11342766245) (lf 15033720928) (lf 11342766245) (lf 11342766245)) (node (lf 1728707) (lf 8264952085320225423400) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 16509747227) (lf 7315693605) (lf 7315693605))) (node (node (lf 774704907278172292) (lf 3375485) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384971431) (lf 8264952076524132401176) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124496039062568972) (lf 7896017207143898185774) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722466349) (lf 7231790286609372577804) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447000599) (lf 918823944785068062) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 1008900885000749100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416773) (lf 7896071254737473241142) (lf 16443416773) (lf 16443416773)) (node (lf 13798700558169410289718) (lf 91269531746326) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 86441664369572064459407374) (lf 864791194952532022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548459) (lf 7895981169550786134046) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 9298122895628379537484) (lf 6510321741) (lf 6510321741)) (node (lf 3375377) (lf 15973613678) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 810733705034629144) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 1008898681950814248) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 6124958618387998687240) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206178758790) (lf 954846689523949592) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 109961363914776) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 9298077843139431333934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930401964) (lf 9003074034455920082956) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 100615985488007) (lf 783718705078321192) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 954863187030343734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134423) (lf 116560447045686) (lf 14430134423) (lf 14430134423)) (node (lf 114852565098911132447113276) (lf 1062963871335940118) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528894341157) (lf 12885450816) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559221) (lf 98966650126366) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 138546787516494) (lf 6510338135) (lf 6510338135)) (node (lf 3473695) (lf 140753863966836) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 1071971071664439334) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 1008918473160097859) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575583) (lf 918821192918990878) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 114359612276744) (lf 17248821471) (lf 17248821471))) (node (node (lf 110511187370117) (lf 3490145) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 9297870665461944008728) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 100067101294636) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 8560027915313891016712) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 112161126056012) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 1134990677303492632) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329734856) (lf 864790092018352180) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896691) (lf 9002758783581515202574) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122774184073) (lf 1008913530458210348) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974313) (lf 1135019266753396812) (lf 101717107974313) (lf 101717107974313)) (node (lf 123159665344664) (lf 12885540928) (lf 123159665344664) (lf 123159665344664)) (node (lf 140753462083774) (lf 134151559610406) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 9445777902016500924472) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 116555749425219) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17248559295) (lf 9298167906335885885470) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 13154607172) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 9297933715856727310360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15638012041) (lf 1135001672419491884) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 936857583271591944) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 138551552606332) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 954855490448949288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509879364) (lf 1135006070466002996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 134706483601589) (lf 127553281785876) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 121506572181645) (lf 819754099167117364) (lf 121506572181645) (lf 121506572181645)) (node (lf 499763) (lf 1278064) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 123158724870216) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 134153572876356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3408201) (lf 9445777909713082318918) (lf 2617319431)) (node (lf 11342766217) (lf 1135030264486920288) (lf 11342766217) (lf 11342766217)) (node (lf 97926681115941660810297348) (lf 8264961092519480180776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 747687708499165220) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745468585) (lf 7084369463003828371480) (lf 11745468585) (lf 11745468585)) (node (lf 130306155323595) (lf 8264961095818015064110) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016382146554406048989228) (lf 107761535320076) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87421443301523) (lf 954849988058832926) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091751) (lf 11678220334) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206549) (lf 9298023804341949300790) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781975) (lf 13959872534) (lf 16577781975) (lf 16577781975))) (node (node (lf 999886538786652302) (lf 12215148598) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564827) (lf 9297933719155262193694) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 13691125836) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 129757942218856) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 963856092365504536) (lf 11745452171) (lf 11745452171)) (node (lf 98531217785703672605851654) (lf 117659019165736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 82472499068936) (lf 7986864231) (lf 7986864231))) (node (node (lf 95668115988614) (lf 10939990040) (lf 95668115988614) (lf 95668115988614)) (node (lf 16308953267) (lf 112160387203096) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 11677581358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856897103) (lf 936831195394785294) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 6715326495144419672198) (lf 918826693899681832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 1135007172125491254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430036119) (lf 9298167919530025418806) (lf 14430036119) (lf 14430036119)) (node (lf 141304224653501) (lf 101166076067876) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274414891845003001860) (lf 1135014321366990912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 8264961087021922041886) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 123159530176596) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 8707610890496253411364) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597579) (lf 3522863) (lf 8707908129171172032550) (lf 1597579)) (node (lf 100617059377319) (lf 13691805772) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564855) (lf 1008893184392675358) (lf 1564855) (lf 1564855)) (node (lf 1153045214564942032) (lf 10403020812) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900803497552822404) (lf 3195235) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12684992653) (lf 7379454317788934766616) (lf 12684992653) (lf 12684992653)) (node (lf 114912455614601) (lf 8265006130714777223212) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 936839991085285384) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516071190675) (lf 116559172567124) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 783713207050420254) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718232147) (lf 900818889037381684) (lf 7718232147) (lf 7718232147)) (node (lf 16577880243) (lf 1062963870799069198) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393367) (lf 1135001672419401772) (lf 12416393367) (lf 12416393367)) (node (lf 101717107875993) (lf 10469900366) (lf 101717107875993) (lf 101717107875993)) (node (lf 778333) (lf 116561118134336) (lf 778333) (lf 778333)) (node (lf 70926889525313) (lf 108863999754296) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 1062963874422947908) (lf 11074084997)) (node (lf 57727112241189) (lf 117660831318102) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231151800) (lf 6715389554328785485864) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 1703963) (lf 1990819) (lf 1990819))) (node (node (lf 5167751181) (lf 3277173) (lf 5167751181) (lf 5167751181)) (node (lf 16040452267) (lf 7895990173451506008088) (lf 16040452267) (lf 16040452267)) (node (lf 7181295691) (lf 8265105209906579554348) (lf 7181295691) (lf 7181295691)) (node (lf 1071986469458493610) (lf 1071971069651173384) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7822122132367603810436) (lf 783715955963707422) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424767508519) (lf 11275567144) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509764628) (lf 117659824472116) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 134705544077493) (lf 140747421515796) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 990895282651873420) (lf 918833290969448500) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516147) (lf 7527028273677414498334) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1008918473160114252) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 127556637229126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 3440973) (lf 1071986467645800556) (lf 2617434119)) (node (lf 11342749833) (lf 138551552344176) (lf 11342749833) (lf 11342749833)) (node (lf 112713432342661) (lf 8265006128515753967656) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 114360350629926) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154239495) (lf 89620667891736) (lf 3154239495) (lf 3154239495)) (node (lf 105564794618024) (lf 100065759117336) (lf 105564794618024) (lf 105564794618024)) (node (lf 130305886871693) (lf 7896071250339426730030) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 129751768203276) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985504407) (lf 1008913529518686238) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669463) (lf 98966516121652) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 8265060179407863906358) (lf 65426780905495) (lf 65426780905495)) (node (lf 1024123) (lf 134150485868566) (lf 1024123) (lf 1024123))) (node (node (lf 303139) (lf 918839882200670272) (lf 303139) (lf 303139)) (node (lf 855787295240175770) (lf 783713204097630238) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101304989) (lf 1135023662652096590) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 130857722298476) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2751537159) (lf 3473751) (lf 2751537159) (lf 2751537159)) (node (lf 24741897609229) (lf 1134992878205894680) (lf 24741897609229) (lf 24741897609229)) (node (lf 963880284776317062) (lf 138549740404776) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 91268592222216) (lf 7986798631) (lf 7986798631))) (node (node (lf 18253725708) (lf 1135014318682636312) (lf 18253725708) (lf 18253725708)) (node (lf 31339638464533) (lf 1134990677303214104) (lf 31339638464533) (lf 31339638464533)) (node (lf 61029271330887) (lf 117659421818926) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040911023) (lf 107761669537806) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551489900678) (lf 1135014319756378152) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772813337) (lf 963875883843240000) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101255893) (lf 900825486107148352) (lf 15101255893) (lf 15101255893)) (node (lf 1153060608667254972) (lf 127554355527716) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 125906229469349) (lf 109964249645128) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091053) (lf 864777995108745246) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 1008923971792142422) (lf 15101321375) (lf 15101321375)) (node (lf 3326245) (lf 9445561718239270469668) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p35753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7a38cc7190b91455617f864b006a07da414c38f1002232c41451538e7a1df28a8c109027d453e0b0860303b9036630284250f2d035606a800b01b1427620e909ca29b18043ad8794a29706ac207814b039544d60d5841101d20732895c4092269434e39c87330c813f0e1f686d50ed93e561f385d10bde2c4e3078ae7885e22a644b8899107d07660d781d88fc710642fe87a90f2a1a2c1fa85dd0efe1ad40a044d38bfa1f8a267c4cf0b46134a416c5d70d9642223f1c7a90f6b10643cb47b38bee06ac0a681c90ce31594242c7bd0fd911fe5878b130f3e2b9a0a3c5e70efd05063be877f0e2e197c32040a7828200340a340a5814e002405243918096119a0e9c6bb0989020605784d901a5014e03a805280ff23243f14053889615ec3488484800b108c3cc40038cb61192000c05500ae0164029808100fa01fc7e180051e023d547c680510586079423f866d0d261a3c000822f06ce000a07bc64b03e9000e07b81d30f31000602891431f7e000c000824f04aa3dec7cf864b072111fe02891431f7e0794001800108fe08cc11b8f9f049e0dac7bd8fc70c9619c41c8c6a1114e22a43d987b50fee20b40fa839104fa3d3e21382e2800b015402b805300a2112c0028e2d1de23d3c161869501ee12148788603083a076223fc1e522950016225805700a60144002847f1e063e3c7ca8695229a43c27cad0d31df60b2c7ca50d3858a0b0c7844005889601fc04080b700ae014c0288003000211fc7818f8f1c820b0c0f28695228643c41198fcb06b6093c3378fa11efa192c00286a11f62229c3d987f703ee07d417d82ff06020a0479a8fd11f9a04240258559028a199489590d30e95453607b81730909452e12a835b0469452620f8792a28f154c2cb51458aea120a8a1c1e50d120964119514181620b34077513f8cb21a9a89ec71706be1d7289dc2f707bd44e6177836ea26f012c0a1513587ce10ba415d123105544b646588a4a2172e54880c0bf16a13f0e02a805700a6014419c8fc322163bc47a782c321e13f0e19c807f0102015c02c805300a2000c0008fbd1e023e3416181e5046e08bc312862f0cda1a3c344824f1f863efc7bd864b000a1a8488088a70f661fdc0fa827d050244b47e0447f80a211fa885d10b00ae01447c7847f889611fa885c33900a60144878910b05863c0a885c051067243c434a805700a644d48858493222944d619c805103ca1a5411a90f100fe020402982c5058609641278f091e0a001477c51338892078c0268024a263138c289512f8a461722896c4e30dd944ae33084e908d944a62718510a24f1a8489188a6a24b19a40268468909322344245123919a1fda890c7170eb92a661bd8a9888ff15dc24d847ea23f127488ec687222922b608583de8fff01241958142800b19bc32480030002001435080bf115a07d43dcc7b90ffd02d60d980b4a2370b0415d83dea23302cc0785117889611fa88ac44b090144162259104a2270c5c333871b0e911f0e3f9860f0f86226a87dc5f30bf232c23f4d0fb0fd14446282910f8f7e1fba886c6630dd9442e77f82c31f154426161826aa20f08dc34786930f31441634a8480a2071a4c11a51019f5e43c47c550ff821205da83bc5df20ed43f61fe81bc90cf219c87dc8dd111d43e609b8125004943de0908131004906f62f281bca1eb112c24250e3a1c6183a879c44b0d2a1212870c1ad21c143c60f28695046d43be2ed850f09e143b6291855a800b19bc00250eb8c92193438750e98f4e376a86fc1ad21bd230e46e88668fb322c43ec48af918622ba873c7170e8143962ed84f0908f233442348798d2a08d2436c8dd10f11efe3df886c901b234c40650e3a10a22423dec7bd10f9436e0d690daa1c317a486fc3f3037d4376424888d0ff941e62f49078a1b717ac8694005800a0004324845521b31a8486bc847119a229a86ac1af036603c2869c401037d434641188c911a9433e26b85c8a19b1a1435246af8cb21d0c31886a48d5b1ab431286ae91731efc45c50cb86ee43261ec82d4a18f03240df50c583ce07a41ef50c39002232c42250c1879e0b5285fc4c30b9142f61ff86e70f0142ee11f8f84a17301b4078509f880e427a85bc7c5085542d641f87d581fe1f063e087d4a16703b40ed50b182220762857c8391043234c41050ad889a113c2e450ab8a361592854c0cb04020aa2843d0870e1d429e3668fa4a0fb1b3414448d185de22de13883f707bd1f1684288388f771d7c1f686cd0e1622d445b87c50f76219c468876d0b3e41f2852c3f9025610ca851c1bf03760fe40a150a1856e0f1c1a5509f85d60d2a84ec1af02be076284dc6590d494266332846aa12f1fd444ec8cb100103d607a801301ed21063e18840903f1f0c40f47b18f622274311481b9176206a84acd5906f63482849c2b7116a205e46e8816a1230424012508f85b203ca846c1af03b5422e0fe826aa1131c2c3b69087916e421646988d0a10706ac205842f039a420641b907f91ba1fa23f8c8990fe141f62d18508a0f7188c45288cb113941e60d680cd20ef0ff40df50758be217cc61150738be2183a0dec1ad025a06f2838c6370c5e06bc0ec816102be1d72219c1ad037910c621983b5086141be0d585f30816072a309c6f90e191846309859f0c2141b61c18407086141ae35f83dd0b91) (ReplayFast.packedGroup 6 0x1124001514180de450283bc1ad20ed04560d8811484f7079c13d423383ca08ca118c1e50461131622684c4837306b40dc41bb835a06ea0e0c1ad0381083e0f1820e841b078c106420983c60822105c1e3041508be0f2822e88cf1124233446d889211b2241c44b09050be60f482f88a5f113c297420783c6081a0ebc1af03ad07760d781dc83ab06bc0ea4469889211a2232c44908c9440e03991028af71a442bd522783ce489a917c06f245d453620f914ca1e301dc87851258892449285ec5e721794a362728468a5170f641ea836ea513055c012528784ae028210dc67503c249b410d528580d64a0e3469114a25b1ad437448018ce6200489691b8a4531984914528185ca22dc173527f85ce234620d88d0a4fb0bec0a152399122182a404c835101121361219238900307842218801109a086c23c83390aba05f293dc4c309e949e61a883dea4ef095c04e4455806602fc22a527584ca02721bac041095a0dd2939c06702fa003404e52718d161ad43204829848620a243ec5b310fa1592937c243230e49b68ba86a0a4d70274934c00b01e5440e0f2836b22050d760f2835d0d2608c211ac1e5046a08cc1a8911a8de317a437851db8d22476a933c89110e7234c439487984aa21e2932c7190b920444297526385864682879c07721e5155608685c88a8f15542a3526183c20abc10c44578882115a92fc6470d4149760f0821aa473078433a9238a44f1ae4913525b87f60f7a11bc07303ca0dac11b487983ca21e292cc5b310fb21f4464888690f30d6c43c525780da05f292ac7651c19493e0d0924ea3cb01d48f245458a8a17222bdc44b00ea15ec2414481889601ac2405253803603e2928c1a3249f00f4051524d8a9e1662905c65b2415492e2fe861ea4171544905482f91ba20bc1e452498c5e1a9a923c6790a0211da922c6370e01490e19e920ca483068c01e809ea47f079443c48c78e9e231c404446b889211aa91ec5e5037548ee31387008fb7232c3ed5239867a086a914c449008e48a291bc2bd07bd48d618e831107bd461e0f09186a4671c7c1ef5231820e05528f2c687089612848f2522f8586450a916c6330c6a0092915c2ab01e547be221834523de48348fcd1f910a148a6276846889d713ac26e85c8a28b112c34284a12289489e15e8291016209ea912c199075d233638d83de86d30d8c1b483de918f20d4463489f919a227c31151678ee2459c3a0522383ca08d2460c8cb1181125e34384970cb61aaa910c1e100ae461e33f9186a43f1ad4376521d88460f7a90dc441005a115a90cc6b50e01485e3418700a41f1a2432b920ea4171124905521584f20f7a2abc5570ee61d02909c1e10cfe0d1410d520b8096482a908c689241f0964353520d83c21a0410d520b895611aa904c1a7240f09940525205884a480e30281d8a3bb22ac3504829867a0c0c41491dca403002400c86650a9e11aa14fc551027d0a3e14f828f07bd47fe423884ea3fb002400a85530646050a8fdc75d0d16134a8fcc88d100d15ce2df84ee8adf15cc2b785c8a3ef1a848af88a4a3eb1ddc1ef51f3809606a2882c077220947c6332854f22d942662249098a3df19f42af8478a3db46e402c88ab23d702343e5c88d0f950dd60ce806701450dce1b983d306e947a632c86aaa2ab077c8aa51e78e820bcc3a251dd83c247728f2c5770905478e006800902ed47860048178a3bf0784120821922f602328eec67500be086a23ec44b08f91f7e45887de866f01c42404333866e0f34199487980ee21e28edc57508f94766253865b0d49475e1f383e307ca32428eac5b502ff107c3ca417b82fe00540bd51d3870e47128e7d1cf23a23dfc1238fa2a3a3092c1268f76a39f3a2474082491cf947367398e8d060a39f28e5c1e3008a081a8e4c40b0be62c4a8e3c38b06fa0e1c56b51c595a60e3468c51c3821204f23a5c72d174d1d163a586290e891bc600d80c321451bbe37886270ddd4706259861ea37f143c2ed84f8a37b1d7c2eb80bf1f861b5414491bb91ae204645d8810902b210c40a51b98ce61a828dbc26f056d46d6334820e8a8f151c2e451b38156033a8d8c7170e85076e1e883cb0bfe076a1acc359235f0d541ef51ad817e3baa8d5c41b06d946a60848178a34f409c8158703205121a642e88d310d1469607286f91e4107d60ef8031050207d28d1c1090285468605580f2a33f02ac077519d8156034a8cdd0c507be1c7c17c51998e2e1d1a858c1af216217228cac1af0b6a465211bc693046d465e079827301560aa2419c3c9108620ca413c8c9104d465607981da837f06b40df5193815603428c8c1b3035a03428c7c5250e45463605580f0a3170c4409e518983ce09cc0125187867e086a8c2c0170c81460e3408476a3031a3c3804477888611da45fc44300c611e2398c65303f21cc43fd88b1117d45fe17783dea2fb012c09f517b913a1f1a8bcc1110ade14ba8bbc3d10b911fde3fb88cd0f9145d644e88a4a2e703d403c5171802a006c078516f8a6e235443ac8c910e942263af9088a2db1124256804108d545ae34186a6a2d3077c86e81f8a2cf162c3d65165881210aa8b1c8910c191d9e2e88766a2c3110422a4ecf806200e4767515f919621328aec1df03e91da63af8768a2b7019c04f47678ebe1d9a8acc75f07d61da28abc70104e2)) (q (ReplayFast.packedGroup 6 0x20729e0c817056d4efe33386630f014ef61378288a77710043bf53b98bae225a9dbc4010379203e411880ea76b1cb486853b3897a134290fc65f243d4ec62fe8798a75f21d429d53ad845246aa9d5c7b7110d4ea61f5872d0ed54e462ee83ff0bfa1e9420f877f0f2a1e5c36e9390a74f1efc28453a58cc211aa9d1c22506d94e86215939f8f8a1db29cec83509954e6e25e84caa72f177c9cb53998d96132a9cbd0770866010c060811d004943461f590d10ed54e563478230a727177c21953918d1605029c7c52702294e361f887a72717436c2f582a30efd4e260958330a70f07ec1975385897a14229c1c13306614e068878508a6ff17fc84e537d8d2211f2868d0d106154dee2d584d0a48b47ec3459244a6f304e421953778daa2ee29bac8750a6d4dce2a185c8a6e3177c94b536f85d620ba40fc81f10dd20d641a88d8a6db199c104536b898a17229b4c8d710c213429b3c049040d4d963df8504a6c7197410453618bbe437a9afc5df037d4d7603a9116a6b7104c1ce843ea6b302fc9abc0e126ab07349a9c0ff26a31f4c3f751a9832e46a29a7c65d269b00fc105438fa6020c041c7534b8e02189c352509180da42429a4c6810431496e3a3874105de496a9a3c10b05f11ffe2a987fea4a701b49298180a68b000404653438792206415b53418bfa1e5299fc07125054cf632e86a6a6771efc44150c780de431a99cc65d22d54cde33a86a0a66b18dc3a3533384ce4bf2998c63124894cbe022820aa65b125423553138cd24c4a93ec65524f94cae301908ca6531c6c17c52e38cd2013497153278092199c195820ca64b011c23353238052062c7e153218cd20134236531f815e074a98ec6bd04f54c6e016808ca63318dc3138746a62f15dc24a90b2a62b0974190820ca6270134235531189aa1384987c5710ad6172208dc11b03ed47763e591dca61b0abc27c530b8aa20e42984c65b094e22f284cc04b213122f602388bca60f13444308882863f0c7c106530186024c02982c07522394c0e32a9160893b1a1c24e53018ca607da415c4c10d7d1f661778370871f20ac1c7411b8fb2046a97fc67b04314bf625886ac893b127419b52fba5f208d4312820d04160c3c146911b07be0d5c11752f985320c6c10352f7851a0f7a051c06901454bd60ce915aa5e700dc17f81f6a5e3017c19e925ca5df21d444252d3a5a6229a976c62504154bae0ad8114a5d3197410547b990961ee40fb439385fe45544158392a2cf459c23c52e78d061a92972c65522ba437422b52e3a44608cc10688d104154b86334820ca5bf010425480a0a5bb19a410552db8536082a96cc675224d4b5e01f8206a5ab45543259126a4ef01a493b52d3a24607da3fdc4c70a211f663ec87faa5a3010425780a0a59f04ac1fc92cd8bd210ca965c2cb01e54b2632586a0a4fb00e422b81f70a6249f227cc675048a0862279c4f30b7213e2950c89d2456483400d92a0a4571a04031889d24560862863c2d3218d14b6296871f022915162a68544852f0a5c95fc6b9257d4b1e30692c58f5e2242961c2ef06594b0613c8640a4231964908405da3fe01722acc55908d94afe056827aa57b435c34d52bb8a62165a95cc5e9252d4ade20f83dea56b0aac17052b3887a0b9a958c5dd0ef14abe1a9817c909b017c42652ad80760272955c68d21e947de33984770c9247da954c425254f181484652a58c921a82951c5db09dd4a8619c817ca53f049c08a529d829e11e294dc5bf0c3d4a6613486aca50f01a4943529787e610ca94ac41703a94a4e2f481baa523170c278528f84ae01a4883528d80b6234a93ac5ff03ad42662ac9098a4df01ac88b5265898602d2865c41b2195490e3db8806a3f341fc0e551ef8ce611da8f6c6490d3d477e8fc920ca3a710748dec5ff2119462e2ef81baa2cf214c4048218a20f0b14863c68f046542ce34a8482a14742b4932509f8cbe459a11ac255046941f602b91de9f8712348f6473183be1cc2416c75f10593e563d08f9491bb06b4851445588821152469c67524dd232e1f691bc9193079488348c587da41f245ec449251922ee03292749163018c8f748a380c6490a450c42723a52266085918a81ef077c07b48978ebe3f0a3f1c7e309a5071e0d581c6839b06ac0e6488d8bd2431a3b7c75f0edd07ce0ef81f283f3077c0fc41f183be07c20fbc1df03ed114e220845288b3110422c488b86f6427a0e7c1ab039d072e0d581ca839306ac0e4421d83c2087210ac1e1042911e622184788433078410c421783c2085a421c42121651dae3af876a8edb1d7c3b647f390861fca3f3c8430fcd1f5e42187d690c7226444b48359132218a3f2c8990fc91f3641a87cc8f6f22343db4851911a2142430c8bb10c1216645d88588fa722ec3e948239192208a3d7c8d30f5d0f2646983c890bb234c42e483191ba20c2412c8dd1049222645888c4800f232c0034715917a1c52311c8a30c45221e45086228b67222c2d94885910e16ca441c8890b6520c644185b28f5f22142d943c990620f22003c7af000d1ede3db8006a47b06b491e52478d1a11f202ec05d248d47f60d291fca41b018c906433788960cda8dac1e3236907d632781f4a2f3113c8bc518380c6460a767c0351d9d453e0d7914e83a711340e951358bf244d28aac24922a90e4622483908007) (q (ReplayFast.packedGroup 6 0x15663328558a5bb013496e53cd87ea4f329a7c5eb2815098e131934ea16701dc85951b5809a46d2938c4190f6a49c43ca54a98c0a0364a45909d0d161d728bbc4e309aa45dc3bf54a7882e5092a09c1c12132504aa52c5cf0c1d528e0df940501a5528621981bf015643e2a4fc137038152761fd81330e7a0cc2a4dc21f235505fe2fe817ea9330f9421446d38d9e1b4aa0bc4650bd2505a9cbc3fd272d525e177815f0732522427482d3292b1eb406c46718ce2072aa49c381086152460e693510201523e1fc81bca91b17dc0a681caa91718142128794a913057c20e836ca90f12eca3f54858096151c9d254838bd206faa40c6e7028d51fe2fc87950f221014379947da7020732274c42503a90cee1e3840708520cec15844db807e097c9e7434f89b613a42e4434d869e0efc1a6547b8bf244440e454298bea146ca1485629f8700ac3258fc2a653042c99444f980ae13e22acc04b0ab151e601c865508ad51de0a6814f17f551ae70f80fb1c49515618281f6a89f1984a2a543b84ba50ea979c27d01ed437619e821a93ff195486e49fb836206cc4fd89ff0049437601c90dca2bb00e432a915c92e306c40d9896f12e200928c2c019230943768b090dd22b947ae924818b23d61ff2924c65525e5483e3fa87db02a9398e84b80f69cc304640fb4e5f8c92458272ec493289d396e3ce90e30ed90a9e02282a69caf38bc11e8e309c5b01349e74e179c8e385690782390b8e16ec7168e5f1cae198c9e7829d008a01342788e5b1c26389c70b4e139cba386470982431c29385e7168e5704724f3c022920f1c2d395e72f920f047238447308e1528ee395c70c4e618472483c72f8e111cc2395c7314e618472483c72f8e111cc2395e32b94569c23395c7088e130476385272fce2d241e08e4a3592490cae1a9c3448e5f1c1d51ae11c85c707a216ec33193cf053a0114a1d804d09e24acc3be86eea49351ac7074e5f9efa08f472f4e5ba49251ca14fc04b053d396672d947b1c3138b69078e0f047206c42dd85c5035e396433193cf053a0124004804d04120b9ca3c943b072a0e8c2ad8e371c9a38ac0bb85351c5a0614583547984724bf4a2ece33049a391272ed47928f9396611c946b266612c4a2e8e579cb2091c1208e569cb3397411e8e58a8d738bc1258e449cc7398c1258e589cc30934a354e5ba8fe398411e8e5aa8ff09141258e56a8fb398c1228e5ca8f7384c11f8e10a8f309341208e60a8ef09241268e10a8d738641238e5aa8bb1a24a2e42a78cc60a9c105520fa8f251ac9078e30a8d751ac7198239047651daa3cd46b047238cc722824928ed51ae0d3946aa8ef38bc01f93cea8eb12dc35654738cae1bb2a25c1b10366512aa38c1b1036618e431d8024a8d751ac720546f9c6208fc722546d8d161c02a35c239096602929e7c29d279d4c5633393148237194c182811a8d53197413086a88fef1fdc8aa54538cca514aa34d09722b911de2458476a8cf153c3a35465859603d2a31c5c7035a16ec0d980d5019e011c2774e278586389aa2cc1b1036651621adc35b045d51862c8858708f9517e32282450d3d389e0d981af00de03e2710d0810859385e7138e2101f6385a14fc1b1035a0a7a92fd0d724bd517632b86a8a89718ac31680248953198402084a928955116a228e36a8b743748b052178d6a485aa2cc1e3007e0092a2bc6890d4d514e25294528657012419552a58f9622ac9525455894a138ca29c54f08c9514602c8478a89f1984a25544d8cc21294a25c4e308d148b60d881b32459512632b84b10d491a76381869ca68b4d140fa544789364a0aa22ce3d091239129a2c7fd0f964d128ecc68323b122ce42888b2a88717cc14554418aba0ce4918c055030a48c2a1fc40b085950f60a681c8a2a7178c1fd9152a5c71a5403b92e2a8770c841045439904e20eaa1bc6bb0b91501686d804327dd05c60b5817100490cae1959404a86b173c9d954338e6a1cec320507b810a040a369c6d30d8a41eaa18c41d0c0605cc0ec542f8c6218943a3542d883a057c0ea542b8c0605840eb54298a0a509e3df887ea84b180c0b081d8a84710740b781d4a843038c0e6941f8fd21842a0ec61101fe506e3eb889aa833022408154178cca4264235941581920702145c7c303990a1e14583b9050d504e28a84f2a82340f475d848b2095503e1128372a0f741ec34f540d8d6e1312a05c4010ef950262b685c8a80f146c29d53bb8bd64eea9f7c5eb27dd400609583329fef3a6480082451fed5016333820ea7e717ac9f954038c021e52a00c12d24794f461fc93d0912f173c8718896a7ff146c41853fd843e0dca9ebc75b27ad4fee20f875ca7f3108c3cb53f78e9a00129fac5df21494fce09593eea7e317742fe87a50c3d4fbe2008432a7db100486d84e7028d4fae43087eea79b17749e653e98d2608c29f3c0b703714f9613788caa7c7105417053e187ea1dfa9efc5df07e610cc20c87a9034a10fa9eec3ef074610fa9edc06f045d4f662bd90b306dd4ebe9d788d4a7af059c1b853d588321e9c21f53d38c021ed2141c0b705054f4609581b8a79f198c105481f856e207c28453358cbe4cd437653cd8f561dfa9e5c5d70ed94f2608693c78e3a14ba9e1c3ef087d492e3d4924a901f4f0c15b430783da0c1c407828aa78b198c10453c38fe2) (ReplayFast.packedGroup 6 0x1bcc05d84871456256c321865928ca0b147d68f9b1fba3fc49468f0e92b71bac4ad4a2b8e4a0f9c1798737058a0dbca96842f106e20e483f90850a3e1da43b586cd0baa32e2513c32f0662265e024820a8fcb1f9441f4995992a0e0c558495f9ae60e0c587495b87ce256c0d7860512be1e7c4ca8641132e42b436685cb2111265686283f91249257e5248a4d0c81256e8c284750c8200744ad8a49132a289c07880e30f3e1b3479444738de602ec37787ad0a2611cc3cf8dd1198a1b547e6447387ce11cc41690630d671b3465444739ba2532466240bbaa8a02ec3d684728a3f379ca678c3288eb257caa985f9145511ce138842307ce4fe406c87930b8217b430088d12aa654b423986df0dca551ca79869305aa10bc06d883720fe546a239c0d927f217b4aa984230b821e4c13894d12aae551ca7982d70d0a1a4c7f28feb1f5a3f747cd87032a9102eeaa295550f5a1b0421183e70ebe4fe406c85130b8217b430088d1116e54b4174954d1bce374461980bb097a038c0d581cd0fd61fbc1e487bf0d66142205dc75f1496291c6f38dd11ae630cc6ff84bd01c6175c0a981ab039a51ec3f5847308ea217484287af2766132c3b785210a3e00cc05d865127555556aa295550f5a555e312862908464fe43c985c10c0223443ae5555aa8a1eb49fc85c10846234413883e727f203643c985bf0bda54b435f95532a8e1a4ca7982d5085e036c41b883920fe42140e68c3327963052aa9c3e7145629344af879f29a555461788024aa8b1eb4aa24c6f98de038c5e0497988461bf437f82d705960b14846897907b638cc7188e251ca20dbc19f8bf692f32344aa38a2b13aa25e44af83812a97038c77e5545aa8a09f4aa58203058a553e22e84c7090e53cc7d68f9b1f0e3eec11d89feaa971bf437f82d70846552ca798e54aa972344aa38a4d13aa25e43cf954aaa8b1eb4aa2554d8f3e3f52aa5c3811f5955261218c78aa8f0fdc45b90c505e61902aa2c51329e63f52aa1d1350822203a1a1c2b10686071aaa0c85d0fa154fe3638d40aa7b17a40e054e58eb253929bcc5e907f24de4446843310861bc4a9dc123004954e63e0883eaa6f0fe40d682ef2a6554d60a981caa8c716ec2e3946309e954ce21187590eaa4b02a98cfcb1efa08fc7c7552f9df63be411f8f04aa4710cca9181bea583431496083de97ef35940718bf6aa5b102c2038bf6aa57011497455298c0a07641af8798a36701148d94cd78812335aa93c40b299d54960379222aa47010c0695521837e10cc021919caa3f3be4782824b047e39b45c88efaaa2f3404a8b8c7a99af101c66b551d85e60f7aa8dcc351aea3804a8cc153038d545e1098d74aa2b18a4312875ca96f52dc19a5511906e41fca88551380e62322a86d50d19e6038c5ee55119a0237a489a8c34aa1f31ec0428b10aa1b03840728c1eaa1738848a5550983b2423403680f2aa0f027425c5505a10210a2a7fc3f7061e4bdaa7cc04708d9532e00d817ca5b317a47ea84e7037d425e84b81f69beb1c743204ba580ca13a2363c6c71b552e46034822e8d8f0de41f386c70d821eb4a798b91086220dc41c883d20fe421445c876d0b3e17541738397074a2c0e58194c314f22ec45b9914b174a2ca2581cdf5160635b48a58c27174b532c3854b91a9e61b041f38379090e09f42188839210a1da43b687250b3e175c2ea92d904720e5c1d281fb162253e45c894ff174953e61bc8431106e41fc1fb90791abe37148a58139182a0cd4a4580d905e61a2c2c0875ca5b3395417288d10762374c83c94f88d8f1eb496c82e32a0a08e4a7982ab04ca0954133825d1c0e3e6c7f28e911f0e3f7427c86cd0d8e425c0f95505a5b20b9aa81c0b104f553a607185f903994b66a79848704fa53a4172823903f609541338e071f363f947c38fdd0d8e4b640f95501a91651b406c54ff88b653f67dd89ff1f0d53ee16b83b0a9d3108ca7b94e9176553e62c78ba4a9ef144c7ea54f5861e0f7aa79c79f1c0d53c630284250f3153be2ea86cd0ed953b609c81c0a9d71bfc32054e984e20fdc0d680cd116e539e18782a8a9cb1d5432054a18bca5282a71c0bf276552c636a94b0a9c309d441554df880e42daa6ec1f7212e4972a6dc5f70399536620581cca9af1bcc38554d58bf2534e0719082a9a31bf441554cf81c60732a66c8370851532e37980d8a9930f9c9dc88cb11b60f04a63c841085d531620e83dea5b7011496d54c387f24de2a60c1530bee072a843c6cb210e4f2aa5fc5c309dd52f61fb8139019a07029e5c6cb279552ee22e866aa9730e3421854b787b20aa2a5ac315055152ce154827105c952c605f8288a95f205c41b535987f210ca83dc0bf20f54bee208935884a3094497d54a9a94e52a28bbc5e722ed517e33a945ea84317c4a10534580624d128fbc48923ed1bc600586f0a82f1994a0b54558bde42aaa1ec65328a911de02c8476a7af107c9eb538b8bee50f29c4c3f927114e1e1ff938aa61b0fdc9c352e580ae4c32957c03925c91d8608792ae8e2b1d8438a4829830e20a2931c06f24c550ee333943aa60700e4981534980c64d229d4c5d527514f561fa93d4a353019c8d453798bca4de297cc25d25f14c5e03a9316a3b7112c8ed54ad882e46f2a55d0b722b122360d6888c908706bc421540b87e606f2994c3192651)))) (q (q (ReplayFast.packedGroup 6 0x10c47cd8fdd19ae3a4441b864b0cea015c40b882503e61fd444e821924ba1094850c60501b2522c0ec908d0de61d340a480db21414a9e3d68e5507ee3eb487f8d0105de107420483df04da4a9c8958bb4a54f20dc40b80d9254e1bcc06d82b6ab470f9c3b555a18eb61e62acfc0f52b3b5434787559b96220e3463d5599906e10c2acbc0f52a3f5434a8f5595877210a2ac9c5c70d7d564696e8332ab1f04cc199558da1aa3892ac5c5151e05551e37f86fd2a8d562621783e5198d561ea7480e326a511ce5d9812b08e64fbc7054343a0fe03841a185ad0399561670b8b3a859b106c0d7815f29120f7c16684e89bc334046f08c34ab0742b40a0558183fa0cb2abbc1fd0665558634294f0aab31a4ca7854bb88461814856864114561bfc16a54978a263e8211bc605272a08dca78514f81c2420a794d499169d311e379874d29e111cea798473074a1d8c3d682e707ee0b941388e5507320f9c21183df05e6453c7944bc1988e03845e050fb884a32e630294ce88eb067c0ec4473a9e61d8c5d9847305de4e241fc812b065a199c3929561083652eca4b84751972087ca9b836e997355dc105840b008a2f440e094c90bd23052239cbb302560fe4a5d95610ec60bec05d8cb90f3e33146b984071bce43ec61994e901c61fac3f7885d0fa611cc07f95591ba132e63b182fb01762ecca5d956107ce43eca96842f106e20e483f908519624ee49678cb8aaff41fcabec40b29d155ee1f3840b085e55e641b907f29d22e72abbc3e7041610bc0228839038242142e5876aa1f71084a6194250b2532c65e890fb196155d62db85c309ed555e09982f12aad52eea7994baaae707a4aa8557198f24f2c633556f8992408aab6c423292a0b2c95354bbaac21d8ca5d956b91a21eb472a54bb8ec6558416b87ad2975453e30284230f5a4fe4a4586ff0596453c3ae55698b964292a9cc27507bd0d0e0d5907f102e0d0c4175289aa7204020aec15d2511559e03280a0a97752ec7d655658d9a09bc142553d819a54f2ab1c79f0bf2420aab0d56107ce53cc7945561884a1814a678bb2aabf109406d92a6aabb0fdc1ef832d04024622141c2830381556e07f87c11025556605b953c9bc3536c89a8de0985b303460f84711859555e0ab938eaaab11c4282555388220732aa7c5d5210a1db2aa6c1b105e222da515c0ed145555263ad8370aa8b146c3d9553fa77220d42395535826a5052a6dc0e10822536aa93c0bb1b55546e77e93db1f11544607a950d1df9533e9d593d0a97731ec1c08d74a8f70a34197519fa33e00248ce53aba11a02aca84528d8c0a427291dd08d016254228d4c741066136fe0918135004932e660a8dbf0bf232e287fcd7507062c42858d081038d3ca661a94d51bd132fea44815f058613a265ccc152a4e36fa658cbd12a4e32c228fd081039911ce2eb86d529c502ee1f3953f1a8202ec3d694f308e60364654851f0f2e0f4c1e5841f197e0b8a654c40908162f72239c7ad08e63ca4171878f29e639541fb8ca90d160bcc3ae858919713cae0b881d89e5311cc3c787ad05c60bbca798e5507ee32a61ef827528d911ce3d694f31caa0f9ca458473195132fe17281fb065a32e40958bb2997353cc5888fad070635d2654ccd72a2210ba239c2ef083e0dbc347847305c523262619508846f08dc464806f09d12fde464806f254d147e217883720fe03642f6851f2a1a03d48418f2b17ba1be460f4b038c4a48ea4afc26d07bd11ce1fb82ef083e0c9e1ef82750e0102eea9f8d41017611cc3d6832712be1a8c173495f8c4a108c3c993f90c0218a43ae82ef12be2ecc1fc832f03fe0b9a4afc62508461e4c9fc86010c521d74333873f05ce087c135809b0b2d0c9e3d693f90c02036423a84230f2653cc1f38487064e1a14353895f2a5a1d742178717106e41fc1308259148e0b5406d951a92bf108c3c9868527f2180406c82ab05de1d5410f949b14960b547f58fad1f360984134806d0cf63e1c74880f10056006c83e818302f10c9e3d693f90c0217b406c847508461e4ca7980bb07ce0c9c5d995372a5a10bc41b907f12be147c3ae862f0dd60ca24afc63705e61bac9c48fad12be0ca67f58fdd0e063f92193d3f90c0217b406c847508461e4ca7983e70e4a0c9c3ac952d085e20dc41c907f210a147c3b486cd192a32fca9a8bd0864f108c3c9871727f2180472a82ab0eba292c19c82ef07be0c9c1948feb1f5a3f747c38f3f05ce19bc8aa8249043e1fd47cd8a4d913a085a525c3d9079e0f749604a4787b20f3c1974a2b81d600924adc1d9216205f2239cd412a7e02ec21184730f5a53cc4ad878d148e28ac5258a4d0cc6195c19982e705960b1413580930136423487f8fad1f363c3c7b1833d17ed293617381ff0d4652ea525c7ad08460bbc8a68a4b0cc6195c19982e705960b14953826b2352526a525ce0729e61eb41628fe50d9a0b9c0ff954e945753cc32f8a2a948f1eb4a7986fd01761bac515ce071fca1b34663495ba9e61eb423986fd0dfe1bcc05d842307ce522c3ca85bd0b6a16fc2f68a2b0e46256c22e8a472a5a10bc41b8839107a41fc84287d31172147c52586c10cc6195c3b685d505ce0b14581809b04d5292e27b80b701fe1c2c3668a499962038c5e84a4785de0b141b7472385e61c8a515c4230f2a17b4a4586fd0dfe) (ReplayFast.packedGroup 6 0x4eb60f982e2a4e30bbcad45191882e4232863c5e109dd328e0438ca29d43180c0b981dc9d3b1be4aa14e9383e6331a4bcce9d1d2609247504227aac23a047c482451f4507e615181c083e707e45d981f307ee56920fcc1f905ae07cc5d9867112f207cc5d981ad03f20fdc20f90c514a6089a715c605215925e69d6927103e643fc5d981ad27de436c18c828f084a5442113c2ef07ee089c20f953891771a0c45d47c181ca03fa338c32327dd18862bc8798844f107c177873b2866539411344358a2e3f52190c5f70ce107e621a81f30f820c840fc86c105ca561446889d507610c861fb93ef064656920fcc7c1086a07cc3b183f704fa0becacb82ab04e249c41d8833911a216ec723878106461cec1908e2b055238bc327803503f21fd43fc889d115e25e426386d90c421ac472482c522d638c4a37821692f3464401d8b3b218e29e23e0c1f3086a565c93887c11c661d8c1fb827d05f64eb4ad984c7290242f4373873b1f4a108c45b831706323ddc797864f006a07e43fc88af0db21ac47d387890f0625e2ad9d271086a1f04a4b55a58bd6436c1518780ab37103ca485597886a0b92a8fc23f1f1108b611682d4a75b10d46d55271886a27562398daa935f058c9d648f1a9160364302868b2b051f06acd8daa886b0b7416c8c7b2b4a0e540f98435087a53ec3e093db045e515c03981d511e20a74a8f48f1ab4a10d41ca87c127b608bc03981d503e610f4a7d945707ee1dec190951e8f8307ccad2843d29f610d41ca83a307ee23c436082911c2e0f7c86282f306261df42da9271002200643e048f1ab4a0e8c1ca8435087a565c0f994fb07ee1dec9f08735062616d42dd95390f2a43143458641230a00443e0c9af13aa23c404e87c0ab2f569421a81f3087a53ecae483950f6a03642e094ff2b2d56c619181c0ab4b4f540f95593882e10faaaed5bf1ae9546ea358e0ea9f70fdc39d86e30ef552f61e9843e846716fc06080b483e707cc11984191b55516630087ad27f148b688194f0a4231f4c8a14233846656ca8a1c0e3020145062448eb684670b64119513f85de0db25d2c0671749431e0428e0e9c4f0764036908c9c230fdc09a80c70371319e04e92ad007a06e25e0d16b0d4e22ee34287988aaf00ec04f42338466155c0f98dab04aa0d741ca843d272a1e4a2abc1f30466155c1ca8daa8aaf56c463d82331c1607cc6d583a3087a319c2ab950d1c2222ec5e04e119c4a53fca9795c90cae196478387651e1522ee03280ef001622ea2abc43d1caa155a633c43d07ee06bc302948b01b253fc0ec908d0d1601b48cb4bc19a0235d458887c1810a084c73f4557887a3e6ca7f8f87047e08f47ee8e910d5a12d47ea42378bca52f2119ce0b2b6256cc2ab82370f820bbc0f283f7087e2f041b886930f0608cc00c806918ce0cbc90891ce98cf0bbc1fb8203051a0a74a72959307bd2f0617783f700e60dac8a1910704661e642e083df051a2f04adc91ce98af51747074bc18c660bbc1fb8bc1239e0804146922d07bd2f061fb8197065a0a34a2c83de8f830bbc3e08bc118f20fdc71383df0522450478386cb18ce41e459d47c18c0a0764846836b218e53c211bd5b10aae08449f493db045e01cc11b87c104621a245c895112a1a39b41268f048f832f0462b951b1de20d0478642378aae56c411b4557ab6656c41fb87c12b7a570c21f82ef06de1e143c187551c22155c6804e1185de0dbc3ac836d29f644fcad28e108aaf0bbc1b683f702c60564ae5955d07be18ac856828d148e155c19655cb836638c472480ef055e3892ae4c6a722d61a143c955bdab861f046ba8d01186a084c07095bcab8f14bc2e455c5ab8a091c1208f74ab8b39fc11d8e7caac3558412182411d1155867c8824d1cfd1f06ad881af0f820bbc1b6948929f644fe1fb82ef06de1d641ef828d065e31ec89f91ce8f8356c4ae18d751a0210341098f890c0a423406d87c11cfe09341238f911eea080c8b595610d4d1f06703807b1bd21be415c81010f822072ae1d5b118f5570618a83dea32f48648cb55bf870a2c42935c06524d556f607a8efaa9f70fdc03394fb01393fe68068ea5048e3fe2addc2491ee956e61fb927729f70804a7d55b787ee080409a832c9c4f389c71255b580de01cc77855b383e636aaad8c1f305ba36aaad7c06702f9569670982030d4d55c620c843eaabb0fdc1ef955d025e4622aa3d39527d21e4aa79c79b087d504e006817ca74701a49114227844e0dba986c16f274507ce21381f31c15335e211954683e753cc0f94769a98e236a0f9c76905ae335c239876903e606b446883b099af1da416b847319ae236c420959b0861335e23982fb017607cc05283e70f5a566c588859d1d5e1794a5e80852ae11da60f983f705f602ec17281fb19ae0bbc1cb930d065a04e4a7983e72b4a1c943b587690b96175c2ea86c11b8a0334a094cd7a9e60b9423982fb0176335c1328b112b5e1eb474855af810e36daad6c421116d56ae0a481dcab5305cc1b855a782960d2aad2c8db108244ac68054ed8bca53b2acfc407070610b20f9d2a703e555ae07185f9292153ee01e832ca54f53cc70541f383e655ac0f9847329f607ccab58cd788e643fc3d68fac97ef18142128bf683e71eb4acf87ad08e60b940fd8f87047209f417d92a706f20954133839704ca)) (q (ReplayFast.packedGroup 6 0x4fcc338949b043e0dbc1958773065e07fc4ca477388360bbc10f836f0ee6526a195d3ef024650142f583fb269e0cac5298141004a1a14033826a96534f541734b0faa3e3e8a4eac395072e0b9a4cac78513291dce17783fb0e6a1cec3b887730f0a1d6c3ac8783132a06bc2e281b10b8e05e48359184932b42b4a99467181764f545874323808a010c196431181760fec1a18311035e10848628bb30bd64fbca0281230c0a3254954431183e602ec18890db13aa26545e88b291702102cabc8f28862302ec1fd834303e602dc5d981ad0bd64fbc21186710f364cbc19183110f020f7c360826d1bce54b4ac48837107241fc4068d7d19614cbea0984c70ce21e6c1a180bb132a2ecc4ea8bd1084607cc9f794c30bd606b49978239016e0fec17d94590f023ea436084ed0b3a379c7ce84872a5a56243288837107241fc4068cb1050e00e4a2d545987f60aac17d831906561dc488d83df1eee3e947c482bd057e193c77e8fa700b619ec10c8803224607dc01c8fa109ca3e72a09c1f3132a27545e88bb301764fbc1a18423035a0feca0280d304ee0f7c18894968ce30d0c05d8995176627545e8842303e64fbc0d683fb0ce24eec9a7873b06324854af786ec9bcf26546028de71aa14cbe58789958686275416d899493ab275405d92a787464f5291bc3e50509478e37e94eaa2b730cca0980d2a1ff06b42f58605215a0fec21082ef242a431439d94332a6e1bfca784d7d87ca0a22513c3fb144e1e026b9d1512bb1328e1988049065d32568568a2a9867004c00480d29433007c00880ce88ff0fec39e85e30f0102ee1a180bb2552286405d834308fe10f4616c6c725512e76043810095630d7ca784a918bc213dc2e1855a88ff382c1a180bb08fe55b250cc2cb29291b1e16580d888ff0d0c05d8421035e0fbc23f82ef246e4aa223fc34301760b6c0d781f30c0a4aa423f955d198e2ecc50c8e070dde429a23fc343017610840d783ef25520af41ef82f1059653c4a8e90c5284a1d74319862514562ecca6187412b7911ceaec803f065902ee705847f0d8e02ec1cb8b0e81771b1c1a1847f08360bbc17d84731522087ca4d836f0eb6014c3d695cb1f922ac460280bb18592ac65588b73a986165a558d57b17012a463638b0e88e71b1c1a1847f03e6106c17782fb08e64f5ca938c051b4635f428a8d9301c611c41738f031f7a526c03693d88d8f0d0c23f841b05de0fbc1ca86c7176606b4a61911b06de1d6c2cb46c787de11fc1ca834305b60bbc0f98bb302564cbc9e8447f95220bec23f86c71766530c558859c961f07cc1734ab193aa2a4623f83a307422656a8795e688ff07cc587847f192a35446b983ed2a5a1b343cf8b73085e530c41c954f1ad911fe58795f7132a0fb455894c308fe30145488c33184e54b41c186cd0f3e17549d0447f961e57dc1a187ad17a23eb423f814b1ea205eca2c92a70596552c6c94ab1932a2c3cafb8b29081e2ac4ae78b9c932b57dc58781f305f6327c05d899497a343fc6d54ab1a0fe20dc53c8b81070652624cac99515622f44651814b1d023d448f1915aabef2c3c0f982fb08e6549c64f8da90d9a2e0496786ef0a2e3f326f3d5d51b252c3e6ba8de706860b6caae81f31766331c58786cd1f4a1bbc87095ef89ce3e82aaed55d18f5379e6ba8c3517664f4405b95ee961f2c3c6f34ea584863a926e8c6d51ba157d62d08564943310841fc82bd14320f7aaf9c2770186499263cc40708512c3e587808518f1379e61995e51bcd57c632b95c8abdf57546f455ed8cba196419955eb81c637a2af4c6990e1d328e6518ab0abcf35d461a8de92bcb17e4071959aabc718dc317875cabc301fc3f64a1985e207a426393ad143228aaaefc20506651a4e349875cabbb18043cc55db87f253b409c932eabb30cb4adf820aabaf198c37555d581c64d4cae755d3a0fe573aae8c16f02d20092ae7c40f29d1573602180450665516ea2d81f6868707cc1a182e2ab974a9c6d5512f8bc244ba1a1c1f306860e8417055c39d1239fc11f8e7cab57002407955a98c0a5422338c671269d4c76058931cab03002ca845549a55a00ec00980ceaa7717ac0d693bb11e21ad406c55358bce051c36d88f0a77b036cad54ba5974a027a9d6c5e907f254d274ec3f9026a56024cac995193d0d0e0f9834305c53a4e1f2842e86870d0c3d393ac94af08441b64343a75a1eb40f98bb307f206b420c90c50686295c6648e091d261814713880b0dde375405f86cf27563b7a749c3431a0207cc7048c37199209bc0708e9d1bd537863f688cb80fe06421a1cbb3035a0fe420c90c5275a34043cd8e9304de232c1a186051432389c6e9880ba9860fe40d685e9259e2234378953a86873a4c1f68d0104de1d7c20c93ad0f362ecc1fc8e070d9a0d0c40588cf277a1db405b85d529da37da1a1cc35082206aca86907f068620bc0e38de11aea0ba40a49548aa7754ec9ac4a19835a42b42f48a18a65f56fc997832ca75b56a49d655bf865a199c19847d78fae040aadec3f9026a0ccc02281b8a61b107498654c585de5312adcc07d010e086aad9c26f1d3956a65d983f92ae1289e1978663144d4e269c483d327b91dbe2cf876e901f1bcc40752bfa57e0f7aacbc03d027d5616108836eaaef04bcabb556180da05daa88c5f5118621b428485b10ac9) (q (ReplayFast.packedGroup 6 0x19943a055178c6214baa86c5d10b9e306aa65c5d10b9e363a98ed07f22954a261fc81ad243f4314aa883dea3ab1f1421851af8c6218943a0476987ce1da4ad151a98be6102c145519b87022fea8cbc411288537262e885cf0b9a37228b8c3310e2e3c4eadf91a89e13218c3084c6fa51210c2524c5ef0ac120be00994ca875718f4319875c821710440d5810a868f18f4315874686871094a9a4307a69e487c9dd42ad8b764c7470b41f98bc6434c3be410ba0fe209441781c7055a0d1a05dc1f30176042c0fc842305c907e608580bb149231bc1a18bb3060e0ff40d682e504e20f7c0fc83ab2b963eb20fcd34f265207e2637c10b14922ecc1838c6f270e2ecc0d683fd021602ec172827107be572c7d6835520f24524379959c98df58246a04a49817631ea183c0bb02160b9a0ccc16304520dca085c1f3060e10645d983f30176465c0d68a4902160b6483c950d2a8e144ca8b8f1282172ecc8cb830701760b8408586012bd60662085c41907e606b43da8795057e0f7cb0a801b001a042c21981b90bd2034a0cccbb3232e02ec20c83072c6e06b41f98a4917d60ebc63d8c351aea380463781531efa3bcc2898199259931beb0f8d4097d7472c9b381b8949303d4a3282bd22e2466c3c94307a32e02ecb1b83791c0e588c20c8bb307e606b416c91af2c761b049e295f11e120afc16283df05d20d548ea81bf086602dc08b952f17d6292463783e9060d54bea978c7a9e1357ac784563b976606b48cb83f3083258dcb1191af05b2381c9dd95eb1c16331c3668f06a35f519415e91af2291588e8cb80bb1766588c17055a7835a569ab18c12d038157ee0de8746ab4f17acac152bf881e569a05dd2bf176602ec8cb90db016e36ac61a95e7ac3a37a295fcbb301764d3c9dd8401083210fc16d82dd080206b41cd93ef21b64ca495f556388324f0a698c3e72bcd1dbe37f875c817702ec8cb876f2bd6558a5f5cd3117d557aeaf58c34aac70b6c16b91971c0e36ac61a8de91c16475cab151eb805a47aaaced5cb1c0e36ac70595fb1ba51dbe8cb96310ede572cace56398bca06fa3b7c2dd2c6e0e848cb950d232e1dba784cf0f1e0a1c1c7845637976658d61f995708edf381c6f48d010df21dbab19c39b07420be28c2ca57230a19023b7ce071a82331c61a8d011c1610443b75631a32e03d2b14d61307bd07e61fe85eb03f24eeaab0d6292ac1588e07a950d2ab9585e7ae87071eb1557683c955caa7710940d68401218a54ea8cbd1972c2e588ab10c0c7025206e2b0bd48b01b21a2c2128605176606b4b0b83fd05ae4aa471381d92c62584c1ef80b12595585e8cb9620ac270d94b0b4cb1880e32c28cbd48b01b21a2c2128605176606b41f995932552389c61692250742584ca7f9196a44b522c1f99593084a18140ec835f255203640d6961707be0b4416e828f244a06e2b18c1fb232d56ae00595aaac5f002c00480f0ac5b00fc04e562b8c021e5ab14c01b002a03ba6fad0ad1bea1722b13c23b1ef958961be8d74a30b461400f80eeac4730b41725621985a0b8ab0fc1ed198d58762059586aa6b06bc8629534ac3718049fc561988320fd4ae486590cae1deab0bc10f2c2b1c7c17c4eeb8a263baab09cc2d05c1584611c82e6abff4fbc08e95ff2859583e1178b9100e606a2b06c1ed18f5582e238821aac0317a409496009bcf05646f353c387424f0a795c6031e5554f61fe953cac130e1c6d5549f8bca0ff4063949eac0f0384a4853e3a7c610fab02d36d278a1deab01c0b721b5580606481baabff501451555fd85460b8aafdc3e7105957e61f3876c919316fc46455a78fda209cad355f784de0fa41e455a785d60dfcad355ef89664902ac2d38705c54d0e1378cc69c13002c00d81429ba3062ca034819a7de50140a147f1a7764d3c20081ad082e564c86d93ef07364ca416d82dd257d0bf6209839b087d0a1640683c905fa0a12158c39b05611dbe366826f07da1d7c0d59343056e206440e880d210a1fc4ab281cd05fa1dba158c7eb0fde0f2440d82e92b0a0ac2662c6b31baa33243678e088d67331436586b2998b374466255e78f3e420aa40c3ff29010d261758407192a50e41a455a186f65412ac4c3ff07bd55ee10f839f291155e6260946c99630dec658552d8bc213dca9684f4aabb144c781554f81c2389252bc01d002e03ba478c425035e4314478877e878f0f1c1748a570561552e00d801501e554b622d8514aa4f20d49d948f18dba23c2a8fc5e10b9213742ad536f881a4dbaa87c7210a560be2a2ccdab28b235d2698c0e31a6153ae17b836ea9830bac18454978e5a175408c90d08ee70bac1bd8772a8b70fac9e5437185ea0dc2a2cc37b1a8141ae221906aa16b42d42185413859653c2794d07f1e514cbe071938aa63b1b049f052e1883e5682945d58719e53a8620e8ea0a48742045c050af843e432a835c06324864d22794c8372931379e17a949a9aa30b2c1714d0d880e5262168c2d126390ae615d928a856b0ae41e082b49963222ca1c8428992b101c2164bd1807a04f25c0c40f298127560ab82f8932b01349704773885242bc184467180ca03ca1a1c3431a1a0e1c6a8434386fa0e0468a432b801a005404e4311803a003c06841f383e60c444ea81f301760fec5d985eb06860c4420d82ef035a0f7c13b9215218a) (ReplayFast.packedGroup 6 0x598a522c8ff2cc62912b91c7e913655c861f391c8ae3f22a4216570ba13a5c2a715c1af1c5526ce5188967226a26cab8ec6f30a115c6e30083aaae3317c42f98954ae2f04646f057158fd2182ab89c1ad0bd242b2b88c395087d5c3e2e7891a8fe326ccb879481133a5c3cb8887f112ce2974ad98a30ac0f1044b035711a9020b82b87d3bb0c7218ac9c386ec935303844d4554381d2550ab86c5131f99070620081c0adf70fbcb7d570b8c6618f43ae9709884a5092b83c3fb06615c162458e88ae071094a8450b787d642dc9d457018f8a4ea2b7fc1ad0bd642b2b7ed04509923bb2b7dc2ef072a0cc2b7ccf0911b1567e1f3959eadef0bbc1ca841306d95bd6748823d1f355bceae29694ade310649ee56ef912242149d456e98bba113422796e8adaf1774b6b56ed8c6618ac353551ba1aa546ab6fc1ad2dbd5ba60d796e894375bb450d86d513315bb636586cd131d4cae20b932aadd7144428a85db2dad5ba62ff85c8adcf16d421956e58cf64bc24acc14b029e2562b71c6010b91116601c8458adc31db448456ddadba177c49856ddadba5b5a068c5db01a12536071894cadbf177cb6b56dd835a24c2b6dc6330c561a928a0c48f22815a8e20896a2adb317c451856d78bfa42b2863c5c3218d4c6e247864926355b563459218ad8712d4356527986ae49e294ec6250c5e1bb2927c069249d45ee44e915f253a497234fc64b0d3d00a60148241244245ecb6156d38e7a4e0a3b6c3ed0d9a17443b656d187e65282b67c65f0ee246c2b59c64d2d655b362fe8514ad9731ec70386991b6d5b2601c8456ad071774b4152558e124952b63c49f256d5b0e02c96c2ad6700ccb59531b914e2294455884722be1f2c339802d24364c6ca28847722c2146c2fa887d897a174c43e56c580b200a4b61c18b01195b061958142ad7f018c46956bd834e029218fc049063d48861209220a0d7078483556bb80ee511a36bc6b10e061b5ab5cc1e10e260d14311880904394c6e02a818926355ade324848f24355ad66ac83831b01425684a8d80a3bf477c45f44798cea015c45288ab113a457c3e5920d08f2053c98d56b38992458298dc48f26351a76322869cad63161c93756af8aee4d72990d3130a1e4c82b41c3f52d05094e034803f04a60282b56c6cb1cb55aae324848923715aa61f981b8ad4f0c549a352918bc24a442ad42df887a0b7ab52d5c3049609147ba410b88160f8c1758429021620dab51c0e1051556ce07495b2ad430fb43668e5a851717cc2e8879d05155a7e2f98e5a9feb106c7fa569d81c646a2b4dc5ff082e07626f0c14b22960dfc6f05699805a193422b44598caa1162193c3f7116e0c9a7fcc3db07ae0db274dcff9048208ec74d569780ca027aa95c261053654aa45fc681117d4e8e19c93a28f6319e43d856959eee3e2411e8e80ad270a04745569184763a7a36cc6b10db15a3e1f99638a2d3104407085f3292111668b48458a0d33df4834830120615a3616c8700ad170fbcb2e843e8ef70fd43bd56898b9a17bca039267a4ce182a795c4171e5552ae1f186cd29555a1e0a59685881e3feab41c7ab0ef95a062ef81c0a96f0fdc0fd94b6a9cf0fdc1ec94e6a7070bbc1cc9382acff108430292a903b2055c515567d87ce1b349cf8e92acf71c2c45c8894acf3108c3c956778d0e11f2415c6db105559d637087390f014e060749380ace71e9c8a653afa7521cb49d75671840e08240048625244556961ff95a4a7130e8c9c44fc384963f0a378c1ad0de1546620795189bcf0e7c6f35577874a55dab37c3f32b25534613c94d0a87b00d4a1e566d80563df2400c06310014a8603692a09cb7174472d53d980ea4f62b35c3f91b7e55cc19a5669865e4264196566787da1daa975c11f25d55996332846ca32f03848cb566388165232aa9c0e12aa559860098009019d53e627694f8ac7b58f42ad565f87f61e02b2ec3d307960cbab2dc6112cb322a4218565780360034069565585e6463ab29c10d027d57662f58780ab9b12e4224845d0c810bc605883de824f003417881272bb153b61fc94eca53f149c94f537385e64dcaa62c1af298947b6ae6919ca1af47b486b8e5ea5d714ac97555eda33610c28f3d5ed23cd594689284650722199419954a38bd6436c05594a2ac9f196432e832eac9b196c2354da18ba217346d0564b87ca2d425c6c5cf0b9a2e32b24c3fb28661e028f3c20b23cd591e2f384eeac8b0bc417995c6ac870fe4ab98331065e078c6df56418bd213ba8f3d5d923ce0ccab1fc1e303ca09aab1ed12506651f0e2f987c30391013e0fe804eac770bbc20f836ca53f0bc494f534d8cc64d32975c2f125d558de205842eac471cfc197561f8ba2173c5cb53738e6e463a587cb0f1eed152e2a59372ac1353c4212857b03b12ea62e885cd175155beab79028abe30f9c5dd55eb9eee0a047d2559d8cc21192a7cc66129f1466e604919b1785554620f875529d5551e097804e96a70f941f38b52a9eb3c0c76d80fb1d0d4ade035803f0141401e3f481ca9ff717cc3e181ca8a3f102c28f4ff5a9ca1e627f9c31b29e93aa617792b69d2f54548734e958bde18324bcce971d523a5411f824b12f13aa674b824d048625e274ace95048a3fca74bce971d5208ec12389789d53401c11e8ea89d2f3fec7fa82411d2d54d62bc81d8aa5f))))) (q (q (q (ReplayFast.packedGroup 6 0x35a31cc395227118ce7cc8fe9055e3c32315c7a70f690046008893081af0e543ec4011802218e448a80d72e2618042cb40d7922a144c06b432987da1b34b4f4011802217941f9801f2a45008e042949080230ca401183f30bca10cc08b80d721be139ca6181ad0e0e5bb400c863900220274315820f215a17b448a8a5312361e6c2f68a5306f21fc4308889300fe065404288b086530044011862b2986083c2f280d721be139c1f993e30efe006431c8011013a06b448a8a530c660b8420a823506511136b7a8f868653034431595c92e563f7419496a512f50d1e3b083de80470fcc01182fd0899008e008862b2986083c1f985e50866045c06b90df09ce06b485685ed0c72245452980d10046006431e879b0e0e1d0c71586010f0a46340bc8611111e224c83f807f0fe20d1c85789b2868f0d1c4a296eb1ebe0c047a647f191ca23d4b5088fe8e0f154c3c046ab9db23dec1408fc08c73035c48a86390e0e294c35585132e2617b43f8491ba39e22c64b6897b2d4225fa3f8ca5d133a5a845324707a7aa1e9c1ce844c8d57259c49585f3126d18e606894f10c0a5c2a277c79b2c69113606884190f2e5c6c224c4190f250eae871876c81af13bc35580d70c7218ac22684491432590437583f301a210643d383ab0f251c163d38fd489df035c2779713143113be06b86ab0c7218ac22684490b6a13bc3758a192a0e1e9c16d87f08d57282c35596db20711aae06b80191432490495c40d781ae18cc31588b10d5622c413484490e0a246c81f844b209a035c75e848b0e0d246e31c9473116318e431586ed0e0a035c2258449209a40fc82c84890e0f27e44c68011003e034c8d6470581ae24f44ac898d13f21b3c50140d78c56112c0088449127a12e406b8f7d04be082a06bc93d0c7218ac37680d11162250c9dd80d70e0a417c82c870712551c164a188b10c7218ac37680d7127a1c143848a5c8e0b034482d891b0e0a266248dc011003e0a040698ee89163245452988b10f36299450f899d2db2225a06bc0110892007c9dd906301ae5bf448d8eec927b18e431586ed122a18cc4a188b127764f8435382db127922c631c862b0dda22c452949438c7218ac37687a7144522c6458972b20c524f648a8a530032007c49e8417232924f6b8797192e46182a48dc281131d245606884d2921314044d489549207175428d8119275d186e20e81d8889f496485543479286452c4dc40d18c362534b468011003e0344b6f8347019e286a1a3c5dd2dae0f443bf40d181a225341a3968d0de6294c49e899d2822184444d88411122421448489031236179c2274903922a240c4d0896188163a4a49eca53068e50443088891210a223c83f80d10c362534b46844d08924eec49e85e909de5c4c2f686012d9a12c42598961030618ac22580111f923f7474890a5041e3f0c7c3496194a6264c51f8fe50eda25ac52289f6927b4eec52994111279034630d894d068e5a3430280d114a6504449897132dfe24f64588fe492135b8449540d19c565a34008801f2dbe5ba40688a1a8c3725341a3968d0de61e24484861b14a65c9c3d685e7133a246e4958a5f2cf524263cd8e2b215a06b472389fb11621e9452986111136210448489e913161b3c4f04909923624244b086cf127924262058e93121127ee0d6844e929b0d1cb4686f30c7218ac36086ed0dd625343c487a52e26294cb3d892a929b0d1cb4686390c561bacb9086ed1c56253452994110032007c72a8fd5215a139cb668ee5096603c474880fb1e1d2536319844b00320044224801f2dae4fc4a2492cb0a1e5114712894d13f55c8631c862b2e421bb2a1fc5f10c15297e49586cf1235286e31c862b0dd617f450d85db0c32288e4588fcc943718e431586eb089a112485684f71162391a1a3c347126125ae49e86cd12d522c650d8a5f13421b3c511444f80221134224801f019e13da1a3d68d0c7218ac22684492dbe22c422796412e261bac3008789269e5cb42cb92cf068d113eb6f83f308325a342258011089e007ca1f97310b3a164c30080d30372066c0d2857d0f0610fab98d6df035a1794a0590ad0c02166ab75c945032150fe458968d0022007c069943f07e618cc315844b08921a9ca8384b9034606e2a1fc6390c6650fa458d6df11625c4c28948b18c7218cc38096df14a60fcc0d684192d1a18ac01180110c7a180430287890f1a0b1416d82bf2dd6144c10583df090e12cc4588597259e4d6c17c48b18c6618ac35380230032502c0bc844b21c2139c9dd88b12e575cacb998a5e91633f747b18ff11f923e6cb5288b0ad1b18e4319968d2e615cce3ce8a5c875716249ad83aaae6324c4b9896df20f2144ab98c9312dbe5c9c52994111fa95cbe9a7972d8aa64fbab95c79d14c95ca6204842eaa0f18cc315844b003200442249506acf750448bad67b0c21085e99b9175042d541e3539506ae4f1e24b7f87ac943318e4315844d0892286427884f32e43179c375543f85b61c02a08c9f10f4629728b3cf8f0d02018c8b349d3acc64204a1f4959889611247d88fbd09123f2a4a2c95913a605344a249939316239449e89a12822264a51fc8f512c227a451f8a5f28231744b92493792125a8449b504b8ba25c8281cc44b089240e4a088489091a3ac281cc44b089240e48a0904aa58b4b143055725ae2a) (ReplayFast.packedGroup 6 0xa0478346d191c625f2355c2db120a0fcc4bb451f8a3e10c227fc99b06f2238c0f281e906721d24a19836f06da520c0f186d128d202f405b800f03ce005c0f483df29ca13fc04f857b0d5623b41408e7d11e6021c4a648f391e61b3447d48ed86f218d40f281e31f023e4c745920d1006448c9808fe1213658fc7eb848d12e513fe0f381e903c61b4427f83de8da338bc1408e4689ff121c05f80b703ca005c0f1801d07c2539447684ff07f20fcc4df845b00a61aac49282811eea3be47bc922b12661b444228454926723ec4e5838913e524960f2801703c600747c08f071f263ed49158845260513fe00b81e3003a249c49986cd1e0e3f34965850f1fbe014c48e89250d5613fc72d49bf801e00842f488dc91db245c47683f907e626fc1c489dca9071d24a1994690c7618b400b86eb29ca56348625473ad2639f2a34c0fb28d218ec31681e703d20f7ca7286eb001e005c0f19483050239f4a398f7ca9cb0fec20083f5121a237c1c48910a907003c00b8e8b1f9a51ce259809ea8d306bc0d694499202038c48e4977816e2414a418976a867106c20982e29427106c1714749925a238c05b90db0e92298405b940127a20de40f281e92912060c05e80bf002e078c00e8339071e284ca0a8e7d01f603c477c4a13937e1cb4509541583ca07a42f49293037e065c4c3c3cb06d91d2605b93d10c5a18fc86d94010e9218ec0f18f8305021bac7f048e3a892238a4c1c41307e64312471c8e3286608e44c1839d05cd260e05f8239001e005c04e898328e6104c21c8987010a383c8624987816e237c87088ec93070e54b0848e38472003c00b9469127650cc4c1809d11c6021470794a1282a261aa50c41308724312a39c2390765260e1cc839d1306261c20583e3085220dc83f94e9132151a611c81e5001e005c0f481e328d25a54a44809ca8d310740d78239218a10e417354498472003c00b81e303ca571405094490472003c00b81e303ca5714050823b04923e4425a8f8ea8933dd41218f7f096a3df2a22c41b05a950ce11c81e5001e005c0f18b0f2d2a028425a8fa0a82b109cb08514993f645227a0c21f22713cb67a08e791ece062c7964f41a82a39d40c48f40a82b061c0c28ea6a8230404a0d860ea75f105c2ff8e272d3652b40d783f5279a1eac21f9227068d388671081caa73f0bbc1cc8330a72f1d7c2ea87aea72310848de53818bea4de6238850a905709e441552e38b9e4722969c14d1ff54b063029702a5731bfcb3c529f884243da944d081226949b632c90e6a4b3021c0ca524da836040290fc1410f2947ae37984d2a32b0fcc2ef935f232a10ca4f8d08d1c4e27c28f1c5ef200d47863ab87530c814776454860ca35b56bc00692f4a32b5a6c85694aca3130f9c9cf842ea26710042f5813728291f962fe87a908321e52216c1950fca10b287cc0b720ed43de2ff91bd00220762869d07f226942be2fe85dd0f2a05043cb48c1a70244d2152c02b047a015ca34925c852b0a5415283de8e9f1a1438f8640812f4c0438987f511821d3a048c09701220092856c0ab00860042848c5dd0bfe1004219935f280a46f40ec80ab00210506345877f0d6a0502847c035108e448c73096c892d706144b5505b80e2445a81cc28b076a396a803c5cd0c193fd622f80c909e13f0e28d85ef0ac53cae2f990070c153ba6328844122ba07dc39486d29c571a3c1629279046136fe754875c99af011ca7c846d0cca1e02648c6b7015e1312008c0112121323600896d0991300447fa4a65802259fa52fc0111e552976008964294a70044b354a4b80225922522c0112ae528fe008921e9463004494441f9802207e2515c0111b7d288e00895d082bb00440ae4a1f802257fa50dc01123c5202e008880a943300449bc4a0d802228aa505c01119ad280e00892c09403004452549fb802253924fcc0112a6527de008953693e30044a5049e980224e5a0b8c01102e1278600890f693a70044a1949b9802243e24d9c011272126a600891889343004486947e380221f8a0a0c011028119060088640804b004401247b188861ec24cec67500ae192c123802b133a49744d0808d06fe4b4c99b49a18c9647724cec6750c96091c9364375a24a130c26a9313132a26841ba929f133a44ca4d0d313224a130c26a84dd132a3ef4b57929f226601c4a7a499d80d63ef24ccc19b0aee12542a885989327093c971498f84be5b1a4c6c19f094a514c92684e109aa15ba4c5c551226d25fe034825724a125ee2ea93ae92db0104233496b80560154046496786f632524acc2d7014125564aa895919121b2c64649598daa1b3469549559a5e32443678d46929b28043668a0c928b195c375435b85860d6a4a1c03d00ce065c04f41a18342029249ec38913a524de20c95dc92630f641e7832c925707b4143491b95462456628838918c5242600691e091ff0044aa891e291cb0e1c2184011adba294c472801091eb21d442f40d188165082008c01113e2181c49880d112ce102ca108a3091cb0044a0848b187c60e24216444b8bfa1e42068c0d1089603623f8c24723d51c1e20f8796889700443d686052dfd007e23a95928033181431540118022112c49840118022006400f908f255118f6042810088970344008801f003203c416c8915089641e42898f031f9e24247de40d78826)) (q (ReplayFast.packedGroup 6 0x17f43d286ab0c6a003c010863f0f160ffc0f7875d0afe161c0a2857b042e0eb4797478b939617f43d286ab0f16177431a862d0c7e1df43a389330afe4fea4e5c5fd0f4a1aac9f8878b0bba18d40f3863f07f61dfc49983d71b7e16142b690cf0a2124ce00b801d01e2079c0f483df28923892475c1e503ce51123c5d3f111d618d431f861d11be522c1ff857903de1d723c3c1af12651cae7d891411f9503be3c5843707961e6c00b801d0f5a108c3c3841f01de258c52785f303ce078c39589a312e61c9c83f80b7111e0aa4a5286e713b91cae4e5890b21b602dc39549cb8be6079431980e10e4e147c77d80b7067e436c487472b93621c9e4b980e126a5188e39587270c4526fe1fb832c937723dc1c189d6934b1e6c8a6494f934a03844a749b7a9e20b2c27449a78f3e59f24c1c3971e81194e32983bf292d25de2f9914a91bf06bc46f491f8f4a4d3a46fc425218915ee46f857b123d23a62bc859a838317ac0e04217842e26dc4e7838911d125ce2f99552927f29844e3872d147124ce20b83f52189248e7c083051fc123b646b88db102221046be83c1085523ae2ff8017003a49d40ec842101e51aae31d86350f2a1aac3c848e7ad4a570c7c8823d1efd238e228903c8f8b038c07f46ab88461c02329d3a90f8a22c22bdc11912190a960d585f9054913fe48380bf122d0c46007801d019e5204188436f9e5253a2152c4bd260d085e10b837f06f623aa10bc8e7070626ea0f7c1e5001e005c0f481e3003a0ce427f88e3047207bc15287250d56107c1b6836f065e297419983ef019e065c7688ed3013e194c243826905c63b741558675042d0dbe4e386ab054a07bc47184ff03c60bec499809b127e23b40f2800f004207a42c081430af60f2c1b7857906d923b6007801d03c613fc0f782a5127e033c01080170d56238c499809b11da05e420e8923129b06b420090c491db07bc15281e303ca07a41b691ab083a23b249fced106023b52499c6ab03de0794007801703d2007404f948901e207bc0f481e5054a1aac0078017013e52240f1893312c6038c51648ed94ae24cc47681e303de0a940f281e92356295c499894d127d24ce77e83011df11aae0f188e303ca07bc13582a5047213fc00b83390d563b447698ed51cd2194c180802b03ee1fd444e920d24423b648a28ee28d5707bc1528725001e005c00e80cf14ba1aac49189c68d5706b420086ab12e5248e52c899b0c7618b40f186eb14c21b347d283011f0123ce0728f02854b50cc152457b801e007406792cd01a50a9615281ef11c608e427f862d03ca003c0f3863f03d2078c00e833906de0db447980cf1da23b4c70f8ed524b614c42a9854f1d9a3b5c767865524921fd43fe889d1092483422b8ed9090e15ea479c1e503de07a41b781ad0c5a003c0f3801703d2007451883df080246c2152c01d001e07bc27f8ee1019e107c00e800f002e29740f18f831f5239340f381e905490e6e41b859f23f10a961ef81b51e760bfc4e341ef91c608e427f862d03ca003c31f801d06720e5c1cf81ef01a624cc4bb87431f2e0a94a18841d04ce09947ec8e8d0cea015c92e8803113a211c452839b237a165c2988982873707947cb863b0c6a18b400b8923059643d43758fe71f8a3f84246870328bd0a96471862d0c7e0e5c4bb87431266007419c84ff07360e7c0f7801705c6106c07881e31f06003c00e80cf03ce06b40f483df036a3cec01a82ab03ca3e5c06982390c7618b4785805b04ce099410a8fd91d1a1bac401864b0cea3f844239123054a23cc73089839fa2099c2728fd92d6e3eda4bbc00f003a0ce427f88e3072e0e7c0f780cf035a100420f90c49267003c00e833909fe238c1cb839b073e07bc06781ad126610044b9ca13218924ce392800f003a0ce427f88e3072e0e6c1cf81ef019e23dc4cd8a61138e27b41f6872d14720de4499800f002e078c04f8a07010e47340d68117036a065403f90c51076101421449338b1616045278a410f4217bc2e888fba3ba10c20f7c1ef21b618b431f87431dc223dc0f18ed10ca60794769823904ce099476e95b91cd107be0f18ed1001e008409e8ecd006a241c47d81ef11bd23ee0f28ed303c63b4411c826704ca3b74734864b0cea015ca6e41ef83ca3b4c0f18ed1047207bc18281191dc2247c13382651dba39a433a8057010e4974401854f211e3b5a471c97d11f613fc007801d11c607940f18ed11da608ec76a48fb89fe23ec70f94a105cd23ee007801d11c7033c17386ab835a260a27fc8e312fa1aac4cd84ff016e107c47d90c51266242c1f989a312464aa449f840b293220dc83f94e9134d24ce27f86ab133602fc491893307360b8a4a6c0e512a524ce954841f016e079400b802103d20dbc1b68efd0eb603ec07081791d022404a0a894e9247005c00e80f291f706bc52b874891db03844d847499c6651ac1328e0e8da303ec74846ab933602fc27f88e3016e18ec31681e30d561b4406d80fb25520b9ca2490db0dd657ac13294728da3106c4cd84ff0c7618b400b801d0e921b44a18914d01e2389447686ea8da313fc4cd8749083602dc31d862d002e008436886eb21b6248c47d8efd25520e7c0bc890111be24960a68ef091f7005c00e80f121aa30b4476c77721891d2620d801703c60074af5874901e20b2ca9447499df2) (q (ReplayFast.packedGroup 6 0xdd42b8ce8f04ca3dd21bac48702363f6c11f821100ae12347e38fd306ea002c0048047288e3b8c24987f5113a086415580f30c65124e79e943d03ea3fb4a278fe286eb394472e8fe306ea09f41408ee3117a13943129325186602042a4930f09050dd672e8fe302363f6c11f8f3d006a084472880f70fea1fe444e88af04320aac1ba8fe90c661b5c24984c70c4a11a21bac68d0e0211f431385711c91074608d8fdb1ca219a412e92db1dc6074424393130a923dd4747848d1f8e0dd4987905b1f2703ec7864f75890e5af20e8c11b1fb607441228f7483a30134334825d0416394410694ff25b63b8c98a8fed02363f6c79e81d11eeb3a3c7a0c4ad241107463238057005e1a8410d88a511560ce444e87cb0432023407d82ab030606147868f6103a25582794c6750cde3e647f4807704aa441a784c24925a93bee8828f9885e303cc0e882f08927124c19b4ee18a9e4c4a24ed1051f8d046e255811b25323a3a08dc11b1e1a03ec77193091fa5046e24e806f1f32046c7704ef989561ab224ec49d1dc33e147e98261094e1ab224ec49d245e3e6224ecee11f8e12747e94ee19dc23a3c11e865b1ca23f4c98484a71dc63be47f181f50fea22749a482ab0a2a03cc30a800b1c913be6253912882373b84747823d0056196c004806d1ec212ac905920108d63cf47f68531030a041c08d4ef5a87a3fb2770c06504d24b4276bc55108653b461268e8e9d9f12cc7e94ecd8012445a0e9c0af09b2074a73ed3ef0aa6247a726c5e31c99398620095d89c9b196432b87789c9311a42358e3389c21354717c5410b9116562e4930f0c2a165270fc00d001205f26bec03f014532c634186a88737102c3cf8e930736269a454c8a91d253246126932286930f8c1a4477387c61dca516c05f145931b62f48ff4927b0f8c49e4c5d835e56b236bc6450dad1a76337869c966f17cc97d474f83d21d3a4a6c94d212118e6209863896670fecb69425b84b6493a52bc2692d85293e2f3967494030f545004a4189be324251cc6df29c1127e24f92848edb1e743b64a19835e52ea4adc40d21410a161f48284878f389c4ad43bf877e0f1a1dbd2cf14310cee1db833a86930dec1a44773880e1dca516c24321b9284e417915a93e70f6cb2249d78bea55524e7c3ed2961272e1f6956492e31814b0448f187fe23c249cc601000a20ac8f049278c0247843ca4915923a172c0108939122a25c44d88939123a24543cd85cb124e25c49f086db290217342d08c7d18ea0fd43be8021134231dc6228c7101c656cc3d98c490e9a4ae24b8c91d0f36520417349159272249c4b8891513962ccc59c941f2cc5272e83c82e6922b18042e6891d127225c449389cb0a462cfc0c1891d0b9606b489990792986436c2e48081076624547d049cb966e317463690db081626ee05b9586936318044c8c3f5083224ea4b8c91d07ea172c493802112e21064300893a92e331c463b80e3283e4e2a49dc7a7243e18aa493c93b124d254e20090bd0dce0334a9e9327296524ee2e68c75167e2a8ca058c630f4631f249cc5cf18d5249e2e78c6b0b9a31d4551892728162cfa493c927167e24ce096953c924f247459f812d038202dc4938c6312c23112493c83d0fa61f14638491d8ba231fa437c4090b3e168c284881f10de0ee4a634917a9864892488d71f0c19243e869888e921b1e94857490783ce07a4482c41907bd03e648281c303ca3e6c155863b0c6a005c00e870101f23fac1578f0e920b0aac31d86350e023fac37c80d912a51aae0f38e5503d20f7c1f9890a855b108c4d841ef8f3e27b20bbd07905c5051620595a11701008615681ef21b600843cd8145129a108cafe4021855a27b4010893281df42ec7cc402183de253448283e5004205dc0f7402183de436c05b894d080a100401089072b0e1aac077893a920f07bc4a68021132203bc9c34905880a240621784ff9e1220fa0f7c2ad03ce07a4499893909fe06bc21083df07c20ffc1fd81ef1222249c48e890d121e1e8c2f8837b080e10c458992a90c0a480c41b85a301b60524461850919621bcc9fb48eb880e17c458947878f3630b227fc933137625c44dd8933120217cc4e584ff0f0e512484144ff816e24cc2f989271272079c0f184ff122e0ffc2e794a5055246a444a889b0d820b5c06d88b910821c2c48286f3292623ac487478793760f9448383e11272008431a862d03ca078ca4080ef05ae1e1c86249cb937624042059587123926ee15689ec92730ab44888933127225c63d18926927324cc49c8021055a242c4808a5703ce07a42f980e1229e389478783e107be03bc171493991be0ab41ff82e292670084527478b834e0272355d0db0c7618b40a2938725b21bb2156c6ab055a0b6c1fa8415218a18d431681e503c61e1e71789050d4e51ba2bdc7a701750ab620c87a705590c467188e25055e3922156c3f5218a1e1c52b800f002e0c44156843f28d6383c13289712a9e24e20a2d3bb062100860a2894d0846051401081778802237a010c57b11ee00842bd8017028a253420f81770f1626ec3d293bb14ae24cc21384010bba275c4b189b10296038477a83ad2bfa56c2499c78b084e0514ad282e28af70514200857b123d1e2e4f681450d5710644a6457b8c5a18fc9fa95fa842f17f43cb4145828a0fd43c541459396) (ReplayFast.packedGroup 6 0x3eac01c831d1006211c72f84c70a223f4a18ec11b1fb6483442683391ec2096e0ce91ac8343018c0268fb90072046c7ed823f00f6393c7298fd3034247bc45f825b10064d2415582e1063a4bca12dc5f50072192442391231cbe51e407b84bd0ba6146c22a87d70b65068601c823f109e214c891880901ee4d2413e92b480bb01747f4411b8236068474741d185460b8208dc11b1f564ccc7e9411b82363e6402b804d1f7200b47278e530482096c7c2837503a2200c40388470f96214404681830316062479e8f61021247943ff8fc71fda22fc8c186510bea458490d84bd0ba614cc227437584b63e140268fb9090e122c7e386870d51074608d8f990482015c0268fb9005a0744422884b22be1f3404681830312120c7b091e51f8e22fc2ae92a083a307447e383751ec201d488f8fd286eb096c7c2811b1f32090402b804d1f720cf497882150cf60aac7f492171fc65acca958ee283a3096c7c2811b1f32090402b804d1f7200b472888a3269248347b082ab06720dd442987cd03a2023479e8183009204243ff8fed0ca2486c2988143062a0c94178848384b63e1408d8f990482015c7e9831f096232c2178c06d05e255821bac11b1f320904906833926920aac4518f61117e460c2ae83751fc6485c31994f124a50dd62fa804d1f7200b47278e530c9a5a648b0851b10f90c7e7cc8fe90c664bfa12dc11b1f32015c0268fb904b61fc479e8241005a3f4c0268fb90caa12c418e81f726020bec7f6909b0aa650ba18ec7fd10921fec981425b82363e64120804d1f7200b4243848b1f8e1a1c8f28f612136062419e838f1fd9046e12c811a83a3122cb6241a194ae3f4a08dc6ad09623f4a026c04d0236482c7ed411b9cba046a09fc239220d046e026804b21323fb432381d1023604fc0d08e8f04b63e1401593012246229c18e93a51fc61a747f4831f23723f1c03b9282863f12347e396bb1fa50c762a8804c84b701342a89312834304fc4bf804c827f013484c8fed0236191c7cc855126263e1409f8a2d133a3d847478197034104fe026855126263e147cc811b03a242647f6813f1d1e12340158fc7260226643fa8f61113a213209fcf99009a154408d81a303423d844268803224604fa0d0c04b08d618b4084806704b6009209fc04d0aa24c4c7c2804b274a3f8c1c881d103ea1b5c771411b809a3eac09f8f8504ba046a09fcfab034204fc12a8f9884b7012c1c886f122a104fe7d581a104ca3a3c02b867504b60744026804b1ca206942a88391274a3f8c7e9813f09ca1354270810d02123b8c2ca8f6103ea4d147e3917b0fe9096e0d0804d1ca20994747848d1f8e3f4c0d28551027e0e4408684d509c216520d0c1a11d1e096c7cc831d091a127218ec1d118c9096e02681a504b60684747804d009639442a8839108d6189418e848d1f8e3f4c9888482863b01340258551274a3f8c1c881a11d1e015c33a81d11ca22a7c7e9813f09ca1354270810d1dc616540fa8fc70fea45ec0848f6084b7013400a8fd3027f012c2a8898b072204fc18e84e509c206fa0d0c1a100990746026823906ea3eac08d8f85049608fc747825b1f31046e334831e809b046c7ed804d1f5639740e883758472093412482431d1e3e147cc804123e235f4334931304160834034829912b24e0c5c841d183a23f1c72e83751ec2124c0268fab02363f6c79e868d1fda32444148e8f1f320104943468d9cba07447e3804d1f56046c7ed8f3d23e2153c7479313091a5b143fb8f8486eb0dd4249c11b1fb6192c3238f851dc23fb21bac04d1f56046c7ed8f3d03a23f1c6488e8f00824bd20e8c04d1f56046c7ed8f3d1ca212540e88f8513264c4c7cc854f1fda20a41add6af1ec1074624a804d1f56046c7ed8f3d006a09240e88e8f008247c47f692f51ec220a40c38f99071e1a5412b93a283a307440268fab02363f6c1ad8f9906ea26721adc495220907460268fab02363f6c79e8e510ce619d43378fc71f323fa424a8993262e42cc94782c51f0a3d842ae8e8f21e2455402a8185020e0ce4907404d82363f6c02680a38ce63ca47e3404d9ca207447cc825501463a3c1ad8f85009a19a412892db00de3e4c771435b83a23e6412a80a31d1e046c7ed824b06b63b8c3468e5d09251a3608d8fdb04aa028c747824b1e7a21e43ee8fd322461394a1e94531fd9124e0e88f9904aa028c7478493220e3fa408d8fdb04960d6c77192291fc61ac4381864b1e7a00d40ef89750d3e229c891889f287a07dc3888fed05f61994a33449382363f6c1258f3d00ee01cc7e38f61091a25ac7e987c9094a448c9008ef48147010425681a701450d6e0e88f9904aa3cf43468fed23e23a3c2498f9712d603ec7b08f0d2b6a0d6a249c11b1fb63cf443c84930fb91a360e88f9904aa046c7ed8f3d287a1fd43ed868d10f23dd47474879890e09542468fc710f248fc85994411ec11a3679e943d2246229c08d92c91fb5074608d8fdb1e7a07447c2823f1e823a3c02b88bd001600240238ee30d1a3fb4a1e87f5113a086407d82ab01e63c32346c8bd008e3b8c0e88f8502363f6c11f868d1e823a3c79e8e511f2e25ac7e9898d1ec13e5e3e48493a246124c7e948bd83a23e1434688bd1fda19942a7846b1cbb12947e948bd82363f6c11f864b1e7a449ca1e46d789ca3f4a346c1d11f0a)))) (q (q (ReplayFast.packedGroup 6 0x1aa62ea837d05d64ed2350c27105a91a7e1e990c8801f003c49d469d801e264234dc00f13611a5600789268d1b003c49c4675801e42b2339c00f2291024600780908cd3003c8f04141801e0502328c00f253d193600790f68c8f003c4864641801e27c231fc00f232918ee00788fe8023003c0084635801e3232319c00f191118be0078a648c5b003c52f45b3801e294a2cac00f149515c600795cc8993003c6fa41f9801e07e224fc00f1455127600795a68937003c511415d801e0572249c00f143d120e0078a1a88f3003c40543b7801e0eda22ac00f1419113e00789fa86eb003cac14367801e28620b8c00f02e10d8600789e086b7003c4e94357801e26e21a8c00f13650c7e00789e88637003c4d0430f801e1f8a176c00f0c810096007802485bf51e432a87b8855b017c909427b919a1df2128c5b503b108d62149081229508c62ec8598845f3fdc117901f047a3b12117c24b047e3a8a10bd2892255082e37c80e910de46a2104d14b210241b20a2c3e30289081e1eb85c10f2d07be74d900d1ffe08f475741e98ba2079e366908883cb41b40a590b083c71e8482541e18be6453a0dac5d120e506862fc813f81c634c208dc5d101f3438c9d4402187ee3aa2007ca59001e0084530400f801e24b207bd1790b91003e007811b004218ec31a862d0c7e06b41fe90790dd203dc4ee86cb218a237c2118947230a268c0708f0681ef008400780f90c5a18ec83c86e901ee02dc1fe81ad0f3604fc1f388df218a10142178839107a42143e993cb129e03fa09fc00f07fa06b421190c481f324b408d800f03de06b41fe80f9055a4312007c11b0042003c4f6879f027e18b431d86eb1fc900762118216801f046c01087ad001e266a00bc5d50ed1003e496811b05c60084316863b0dd6003c0f380170c7e0074366842314621d0c0d0918b1fc2003c00b893f025a162c47b809f140e021c74541a18c5a046c496863f0042079c00e82e30846005c0078a310e8607a431a81ad14061b3431d86eb03c606d479c8923138d046e08d83f31259046e483811b035e258a08dc0210c5a18ec08d82d90dd610648628e47027f1b344cd411b8386106408d80210c7618d4316863f230a04fc0708e25218904fe31d862d03ca079c0f186ab087a04fc4d685d10be6183cb50889513021f4c16e896f2de601ec08180b705521ba483c890a827f1ea4355411b8f361e7405d9571001e00741bc890711be134c0d6811b28ca0b740678748823718d431681e5001e005c0f1897d0d4e1e2c72c40f783ce078c1fe82a881df1084ac440a39e1e1b4477240778bce1e0202ec201148901361b3836107bd00fe0268fb902363f6c01f84870912123c7e38fd31d1e0174882898f01dd017608d8fdb009a3ee401f848f1d1e3f4c2448fc700ba263c7c2405d80ba3eac01f8487009a3ee408d8fdb09123f1c07b848f1d1e01ac8828f9924823cf48aa87f5113a4bc41ad405d82363f6c0268fb9007e123c2b8403f9fa601347dc805d02363f6c324803f1f8e19cc86c80771d1e00fc7e3805900ba01347dc802d014602340c1811b1fb619cc3248e4f1ca65adc72f85d30d4247dc452931b097a457c7d594510aba146c2fa88850f7a15940a48479029a053c7cc8255257618545e1861b18b1028e08d8fdb007e3f1c339804d1f720174952403f893600fa037d6e703b1017602e8fe300de01dc747406f80de3e6411c811b1fb63944126824b1f5607847c240779d9e00fa037c11b1fb6091411f8e8f09b63e1202ec03f02363f6c02e8f99048a01ba02ec03f02363f6c02e8f85049601be7678e8e80bb00fc0378239009a3ee408d8fdb0c92394402e91071fd219bc3818251008a3b8c95e96b280df046c7ed8fab1d9e3b4202ec23902363f6c0268fb91ca2004c004806f00d201dc7868e8f1f8e09347d592f901460a6c1468ee31c560174b5940a3a5f2081c105830f0c4a189c88d823104f649e201fc04d1f72046c7ed86491ca200fc747802d034208e4126824504963eac7cc8f85014607847f1813f0d36229c4238e5f2d66131c7718045053630cc128413f9ca208e408d8fdb049a3eac1228f9904963e140f08fe30e121c0c7f88fe9027e0b149ca800905be0d441ab92f925ed0786331829d279e0824005800906360c3c11a911b0c5e09ec93c822e83433f4c0d0804d1f72046c7ed864923721a8407b8fc6834300fc747804d1f72046c7ed802d114e211c3fd8e5e81ef046c7ed86751df5028e08d80a31fb500fe08d8fdb007e3e6407b8fc704a63e1412b867300d2494479e81a11e123eaa0d0c03f1f32095cb5e40f79df600fe08d8fdb007e090c9048faa807f03dc7c2803f09b63f8a01fc0f71f0a00fc08d8fdb009a3ee47e9825f131e0294ab38fc701423c340d088472d663b8c14d8c332cc24b3c10341a180c6200c427934901ca47ba07bc11b1fb608fc07b88a706e903de0d08fc7009a3ee401c811b1fb608fc42391231cbe03dc263827d089e229444e81e11fc64a747e98211093e0cdc786805b063d078608d8fdb047e01347dc86490072448c0fb80f7108e51e472f867503c201ec22086d309923ba428e82ed0fae1c52227c11b1fb60dd60268fb90c924cda18ec6370dd906860268fb902363f6c11f81a110a222acb5541a1917e157408d8fdb047e01347dc81a104ca) (ReplayFast.packedGroup 6 0x26f247ac42108aa0752470c5d511ed21263af8441088e11142ea872d109123360e58491119a1e6c05d85ef11c223be4f787a314b523863cd93bb0882502c9f790db022e13b471a8e39105228ea466c1cb0882111c466940b27de045c43085ef1476173429c887322c520a62208447088a173441448cd892229444f781cb276e17bc4668447088a0f0c1e284070816102496385cd13a2255c24989aa919b17bc22384450c22223c44d8841085e0ef41dd88310b9a28ea0e5c1cb11f1220e433860a90ff111c22281ab258d0d2e2e883e710fd072e1a581ca91030f8c1c4887f888e111448883c3078a4b1a42cc25112ad0d2e0a4814d240a25920e5c86110b221fc1a5892f039625943f3c79b122e28ea1a5c87f10b2218449781cb0fcd0cee19d834a8fcf1e6c46687e72e5e27923f3c443088e17bc2b188810fce4fbc08b81910f460e2444148cd8886111c2f785630f7a224c466887d14c523362f78441088625244fa875f0ba221ec71d8e35092a244a43fc8610bde110c22385630f7a224c308487d8ba21e8430647f38bc61a72242c605001d072e22184470bde158c3de889311021f9c3f981ab090a072c1e2887b0b9624bc0e584050392038c4f1929707e6045c0c8837929e6184243cc357247915661f984170c8111b620085eb19ae0704025855908da19847304251882e094494b4877816e133442e92388ac31e7452d450d81b21bcca45874d0922111c2218445145217d42b0887f0f7e557c28648618922294242cc55d0a6212442cb4857a40a191e86d93ef0cea4aa2265c441088e111426544918c8e27bc2488a430fca1d3426986f3145e14f62238443088a17d428194270ac1133e30a85df252e4d840d684d303a61512265c5d3099a23d429c44918996287446689230b0e15fc22084450a7a23bc248885710ba24849b080b7099a133c2eb86c1279a28f229ec9230882111c2e9853d10ee14e408b9371125d14f646689230b0e1104222885910c2124426680b726c22382265c57f147624bc43c89230bb64a5c08b8441099614f4392968314c5132e4918587099621c443b88c310b221f43d58a0f092223f243ec9230c7e176c2fd861f27da28cc4b485f910f921e649185db252e045c31f85870882111c2ea853910ee216443c849111f121e62ea84cb129606ac43c89fc910b1d0ca29877890f3111c2218445110a038c2fc83c510f1248e32389ee90f7111c221887a923322ec3524913a5524cfc4b84907a7e21e949f648a787f6213242ac73d2179191e48389130c8e276421285ff099650c45048a2f11f2290c2fa88548c8f244c19c86470f3617fc21292a9240a0364a458e270af220bc9654647914e28742ff8913084a389c491883d12320f841f383e30c8e273423c893492474aa406d84cb0fa628245ce88f89233101c489842b070623e2489c4cb088e110c2228907141228bc95492052e12036c0a48a430bea275c43587bd0ac5241e4b28907145d21562238443088a124442a88c310da14149de8562921b11f488b8625001211a2453c8a714b5242e4b488851465241e205888491ff0ff483b80c10866031c32848f78882111c9d4872d22dd2216071888491bf1d342b044918882110c043849090534bbc29c44858bee20a42429662919b132c50448ab8d961e7c2eb9188914f229c26384cb0a224fc2450cecd08cd21be21186468997296c43788ab1142143c50e84cb114f229c53148bd8bbe0ff483b86750865229e1f385d70f3e229a450c8a110de298c455c965125e10944a648a18b0a162c2c884cb07ce21bc51d85d512ca290c47c892f0bfe10944508e270f36296c48188a7139211e450e48a788821114365939d27952296177839927ad21ee3ed887b0ac5132e26589ef2496177c49748a18bfe177c30f48698f560fd420b969b087e067c2c293ae899721bc45089ef145e143c43784cb12a218fc48c44cb89a61bcc265886f12c9132e2208443088a18fca5689351252036c2eb86cb0a0e21a426548a18f4a0c3c4a4953b1225227e2008646910b110c22285f922220732441ca370272271243ec443088a038c2824879a6ca220a437c59111f2161452185f7105222043f9966310de0c3c48985f7105222043f984010c8e1014a46486f8b0a162c4378a430bee20a444087f32cc621e451d85cb0356111c22293970ba627d4510850f249521e62fb882911021fcc0d587db078a5232437c58510de17e42fb8a2490df21ec4148a4290a31004426c41f0c8d21269ba88849053111c221814d0ac50656042838b032914fe1f7917e8a7b14f42d0853e9017202c07280e11841202e67a80e317bd201e07284090be221bc589907307724f0444747ff88aa0772149d4ed02720fe4aed829306591ff614980d28ff740dc763824120411fde2f283570ab51fc6450891a8fc70bbcb8347dd8f3e44aa2aac4d50aaa44da3edc445088e1eba3ebd3a912f623642d48863200d1f2e1f394df2b451f263e4837f070634623e4cad306f62baa3dccd411bee1cb4705478b8bfe126c0ec47699872038c6f647498bba1d0c3bf877907960fec332919926811d0e271959c85bf00e416f41e18f42078238ac40916251c463d68fd48daf02fc137955b139d1b4e20094a2801f10641fa85e7001d1b460f98d1c816b09dc05a46ab804a04f40a180c12c71)) (q (ReplayFast.packedGroup 6 0x3814618893911ed24ee1c1950a927317443d0969d1bc923de47b8da6926b17c460e492d880e2fd2491ccdf2d4636920f0c3e703c123de700892318620b642f98e0511ee381416d892d1c0524beb508bac924f561c6f249239c0a174461885f3124624d40d683f3125e33f43ce89270c1e41e4447889119d641fc84286cb2d5a452c3b383eb19aa1c94667839505de51ec754493596aa24be2e8892981c21044494492d8be617443ce96a10c1e310c6578895010a4842494c9172885249e2f996a32d42320a491cabf2d462c22490ce032d4633fa48bc79d1c05242e0a58f2a91fb0384208802291f306d46f248f7955e5a8458448ef979e5a8461748e1884a06bc1fa80190f4e52a41689233291523361778cbe910757cc01244cfa6e24d842ef81ad0bfa134c3f2924b03a6133c9e485c89103177c9af8433008610743c580ab237921fe70893d10156057243dc5f90df203a489a910f270921de95f914a84070fc47548395089e080c523401f8bfe105c1fa87ab003e4eba438c7a72a75219e101832e85171044074828a90c303d478747e785ae254a348c6910fcd217e26084c303bb19a40ee485b8eb6035a42cc6010a46178c3bc877f0e720f2c1e88695286e1e5a424c3f503f120a62f1831b0ef11f9e87a80530fb701c427447cb8bc61df43bc83cd0dc21b6c2278673231e120a391c3f50f4e1df2320c5290e4515f635b877e8a1b53c429186050a1a13a22b0c79f231114f63d680ba888b105c30184452655124604a8de7011e00921b7c38908160dba221c16521b6032606180c9004905063c181408883196432b8e60877b0dec3e5434ba1c219d494b41398a4617942c0873d08fe04e4a7692290ab506de43081b7125e0d2c2208a630bd61a6c4f784431476215c4b28a5b081617cc2e687a310fe0ef45894443925e110c42b8964888717ac300853d0d3627bc2f9858311f215844ec92e10de628bc24884428ac317cc104453d8bca1a6c47741dd8c02148c212817129e20774286c57d0b024cfa282c6032656105c86d93ef088b19d40ec4441836e290a1a5ca4310c20d2c2f9875f0ba206ac3ed434b90c20d2c30085d1088211144f7896507e610643208e27147614144e48479143a1584308889114b621749cc450585f623843cd9224869721842e887a112ca5c2447c834b13921414440434b86960de41c189d9084a1d6c938434b8f420d2c282c5f1145d132e9d590e08887110c22285028923219c30844478be214120e5c7a30c2106de4978861039620a40db849127de17bc2208447022e04b446688f7142912460e58829036e4fbc08b812d21b602dc2658a3a836f21dc0db849110c217bc47e8441088a14344ef87e7035614f430488971122262442e83fd27ce133229ec9490f36249c3a680d913c61bcc29e47e78bde1d7c3edc7db247114362f7875f088e11141f38920892321840db96a9281621dc47e875f092223f43af850d0bde111c22287e7124625423f3d2970b6a110c2228251082e42340a480db28522842286c5ef2d5202dc3af8441088e110c22284cd10b6217c42e886d106221d44488fc3035614dc30481490e4a1cb43cd825127122502248c5ef016e11042238443088a2854266885b10da20c42b181ab029221620dbc87711fa1d7c2208447088a045c094812d0256143448580b7036e12442f78849142a133442d885d106222440d586090fce255a424c4910bde109c48b4491892228d42658a168a1b04ac096849110e228d44e188e10f3614344ae81ab0bee2122438c12d025604a408b88fd0ebe11042238443088a17bc43d887113ca1e849638e35110638ea438c5ef0882111c221853910e221cc436889114921d3430489278f361e84a458948921721dc095812d0922242c51a89c311c21e6c05d490ba1be16d447e875f088e11142f7890b12ca248e0d592c49217105c0cd81d890ef12442208447144229542f785cf10ee045c09688f7147921de2488a550b9e17bc220844510ee182c448885d099a02fc4cf83fd037121de2488a550b9e17bc220844510ed23f624885d10bae285a466c491119a28d42e98a16919b17342e78a14910712542334849892228d442489c290f706ac3af85d1124623f2414c1cb119a21842f7882910f6242c44149238f4221fa485c1ab088a111c2e8875f0f5e2244a05887d258e1e744f3488390f6070c414940b13ea102c485487b9052220c43d8968910720a4a0588610bde21ec4a483e7124521eeb008927280120a643085ef105221ec2f4888312ae4b3cb0089c107d6248c4f290df124f030c0ae9204924717443af8447088a24863d092c707862c4a441c8610bde20a443d85ef0bd241e496796011106245e2e884410886245c424872d1c6a38ec72586652659245e2208447137a4a5c08b88f7a4ce14e2441c5d10ebe111c22287a110fa23dc963889b130a0f0c4208e9290f725a451e92cf0b9a41e4b0089cd133e0fa443d89db110627d4203837b162634343cd8837084a18bc40b882512b626d2441d6010b9a17a422084470886111494b90df022e030c519853902ba21c494a88c301b6141243dc5cd08861114a168a3301b6220c282482990c2298c0d585ef0bd21d7c2e8887b02a64b3c22284470ebe17443d7889110fa18343cd88fd07e64d6c94b89d1022e20a247ec9e51092) (q (ReplayFast.packedGroup 6 0x41fc1f18389299926c63d29386935b1bcc33949ab85ea0a3a36bc0d50dae3b924d1c0c70049249e3e987c08c8f2ebc6d382b70c8e436c05b8c310816249a432c4e92be6126a40ac3e50b9e02fc36789ab294a16ac2688865108220544d149ab87ca224444d880d1082268e14483c11d25268608c8190851302fc3678288933f1be48db499b810a0e2c0c949998dc61b741764985835e0e5c0fd82ef1d5224c498695b704e6048c01246478c0a109415b864703b125be2f880e511971be49c2469381ea3c2a1b4c3690e3e1a4a119c42104e20ff44c2806f11ea11540ae8233211901be0ab811d00dd188eaf1946c856f0adc70243b78c3a13ca15bcbaf056e188c9ef83b68c470adc1db88cb0c46369c7018de5034230c2311cda70c5e188cb008bae8c4737343118de52a7e2ebc47f8cc2899b114426648cb91962eba47bc5910a21232e46586231b4d232e17182b7076e4fd487e874511de3fbc30e8fd0856f232c21382b691df23bc69f48cb9c0223dc6d3899f119523deab688f691971e841f388cb085d23de7008da7076e23dc4b748f9884a533a47bc7a107ce181484e88f9081223da4c2c3fd2c4125be1f387a1130a10bc41b907f107e218c0da8c1d12e633c247cc42f107e218c3d088f8874f0e9c170494f819243822d7c92305f10ade15b85af1b4d23be3968df28b5f380416c894f05b225bc2d790e1016e23bc49ac5f3126923be48b85d111de183c44a87d30f8a37924c9d3c70b9116be16c85ae92df0edc2d785e921c2580494b80c3023a057447a45af8dde144c7e685af1b961b546604921a0e61fa4ae742b7856e369c4b7892093131d342244981849a3a924b7c41712de18149d590e1175525be1db81af082e4aa4302950901624eac870898107e20f7c902815701b64a345fb82dd12de0e8c21e96152915260648b8b9b13322d524b7c91712de01ec63b897fade6257c113496f82021f4c44a88f892530a3414c83de90ff16d4a9046d7971e02fc5a642b7856e37fc6d28cfd1b96174436b8929185d1b5e67e86d719822eb41f8887f076d1b5eaaf86d6856f0edc15b896f124330c44908e0092df105c1db8827251a18145fb85131faa3e3c21e843b1f4216bc16e887f167208ec1218f7d1f96257e32e8bc08b5f1bbc2d78fcc90ff48140ab84170c0a389c954928d035e0cec43f89a927560f7cb54934712af5854491c6310c6e1c04a7848278f361e7405d45af8d961b34653433b8252031cb5442b78ebe368c66f8d871246255c9f28c03193a2dfc21281af0c0a0ff487e909d211a07646cd8d4f01b621fc20689711a261bcc1f593a905d653c4b5688db2c2616bc4af8832838f0cec0e3874d0fde41fc225881b106e1bcc15b433b88160e0c0a581c70fde1fb483f881b104e20dc19d41e5881607921dbce05161625bc311896f076e0f9c4d088cb906e41fc618840b186253a46f243b7839626244c9897f12de2ebc66185ff035e176c1db8843240a05244c081690192462c08b899b0862232c41d4981a40a210c0d783b70842109c1e3817d13020eb4084929314823e943668e02931325bc311899312de26246e649a1933e10ba4cdc3891a7d264e4c9899a933b35c40a58c30933725fc4b781cb133617f44ce879b0f3e4fe46e58de3185e1bcc07185f9097a102ca3e499d933a267e2058c30933b0f9c2178837107241fc842899d2796267a496c40b1259267e6de94e9182526766f194e9185d266e0e5897f175e23fe2ef88fe92ff25fc7a7896e93332d342d38bac92ff25fc4c9d079175d2646a5b82e4931f539c19346238f3e380a0dbc1b70c4526360db96b8800f06dc0034887836e221a3dbc1b70f6d2626a648cc293030e0c6b8497f92de109c0e582e312fe380c4c08985881610245ed497f9c0625fc4c0c3e70f3e10bc41c9085279637324bfc409080e2d5466a888187fa22024bec0e50df225c24b7c96f175d25d636584d092e31b2c416870b07720ed4849496f8396133c6d3496b87da53ba4b1c65712310e4699283912315257630e8fba9297038407f87cf0fa241fc42e937b2aa524be1fc88808b4f1be407287ba885353c436094d68397072c700428587ce102421488390ebe269c366826f2956169c14241cb83962c2a47bc40719a9072e702894b11ee380c3b688d910c6072a47bce05129624bc47b8e0312c6330c4b785d107ce1e844ae90790f4236f44b58d2692bb06bc468895d1aba23ac6de496f87ce5ab44b2c5f11bc9258e3d083e70ba225944b18c83100e32ba4b1c5d107ce1e844b1896492d706d44b4c3892cb1258e4b1907919d6201c6de49659bc633f42f8871492c71e842e886cb2312102467f494b9296369a4aec4212a9a09c41fe81af2a3a00841ef8605019a54f42f48237275a5a9c4f984550552130c26084e90dca28fc039836692a71154af948078f461be440342b7ab2a0ada497ca771296381447b81af125e254a4add54d11a205f2497c9570ba22dfc5cd83e70be206d44978b1311362d34203884116e210c4468838916c1254e4a589531c09256622794f092af1e743d08da492a717445bf8b5507ce1e8438a85f11735254670f8a3e929f2e6c2f8892f169907a61f681e8929b17c4b50494b91ee18145d789498ab2165a4a3c4bb0a112506a8e8dbe927f223c40b82b492730facb5648f79c02) (ReplayFast.packedGroup 6 0x3df4123c2471d4e08f48024247848e5a4211dcb0f0476090cadd423b9efe08ec7c84981808259923fdc7fb13023abc122900c847f08fc124823b202508fe813823f200929664f48a328c5b105c30181af03b218b4059856e94833f2c7d082431f1d278e2e289e294433e8474382411f1d22b61238f7c836306c44564a1f8ba2173c57c4a0b81c203945464a078be65c544b949ef80ce319a4f1d50f07bd216607280e118450c5e20589ee8037006c3cd831706eb5204193ca210f461e84706431780361e6c3038317064e28842f1885911e21b7437186950846144c5254327862e148c00d879b0f461e8470686010bc6216447886dd0dc630e434a866907ae108c2e4880b290e37b218bc01b0f36181c2898327144218041ba94fb13c60c5c5258e4114164fe24f1c79b144253ec30081ad2a764eec36e8a070cd2287c6cb8d8d14b230221bac01b0f360c9c5108b8513c60ffc30081ad0bd64eec2e48a41037d0c9e00d879b0f461e846f68dd71c1a12f41ba8327176d0c5e0d780d914160c5a193ce0d29f618046f6832727761da461c86dd0cd251fa1bac3ff0c0237b425e89e3176e37b40d6953b0bd64d3c3b48c390b9250bc1ba947e94b7202c4824a59897a51fa510cdaf0f3a36c24f7d50512e50c9ea9d8e0c80bb28847ee401b80ba006c5c24317835e0fdc06c948b25521094a8087572b56464c19382750d6a0aa44f7831694ab338c4b98c0694a7181ca7b4a518c0605843ff490f921e41ca525c0f51e06287e5258a1f17fd292e07180e517b12926161844c94670fdc8544a1b8662328c8a84a078c021b743718a0b0cd200124c8c579282516de2db94be8e63281ca454317862e264202ec05d14361cc442a8a32947b11647c34a338b021c42398c05d0a4614c450d82fb04fa181c4f987630e7a11fc2f186dd0dc61804334803f0a2639047e885c90e26290476d829d1efa00c43984a2f880e1024669405d803628bc5248a1b0c0e28cc2108271035e0fdc95488b72a9a03b4075845500ba032c15482cb0dce5252519ca3d14652926519801b171a5a745968a3300362e348398a1b1136210451e86070a26317444a87d300364aa406d80ed01d601747be84310202091c523c2d7167d28f600d8bb7100e2d5a51acb5712e62cb22cac5e70b29286e00d8b850036286c51a83e31479290e241868c947b41d451bcb2d29a62e82517ca2f165928d65af80d1164115f63d6914c86eb15f41ba4a1b943616045198a3500362e9c2e69073113621044b38a37100e10c41bc8387167e2dd45ab821f02e628ee3ad8372946f259ca188d78946b006c5b34a3380362e8250dc01b170a006c50d85f3174228ac5b34a1b8036286c5964a2f97425a74516c5cd174d28ae1f194d294535a745d049d193a230f2512c5d1170d288e2e68b7c944312247e44a1f81c2337250ec5c32c8d278e1ff85b70a521df44f1877e9437181c28a9709143504e62ba8138943750c428e47118c0e145438840ef84e203ba506c5cf1729281e2bc920493e327c450384892e09281e7df848f1d0927c67d78fb3091a3a0a4d4c9a9018a009245bc27124391b0e3a986c305f254e433446c38c4a18a431382f922ad04e6a78933f09d1006e09c8583003507c675d8ebf0e063af200dca0d0272006c0b2815b13e1006e506813903e20c6486d80cd0bd60ff466b86070a2606b4300801b1346030426285c927de18047d88589034a15b42b581a31f423ef4743848b212a4b840cc918106e507c609c93f3141904e650685eb0c0206b40f885230272172483c90db0c02181c289931f25c214763e4847b875a3e820f8ca0d0bd618040d681f1063241e400d881886331b7498c8e6083e328340f893ef035a108c45b83192b4907c65068a070c0e41e428980f527de048c86d89a3016e045c23682fb04fa18447d88f03112222542ce880b10e622e4243847b1f7a279487595a505ca0a6c151807b005a1c9411c8f7d1f9a12e40f881df255e27fc34b87f50b9a14ec361870d0a3a1ec2503c85714191f2650387c91aa9283e2f9860f111e41fc5074a19ad3a37c250bd0750c1d2856a36879694235a7467b4a0f92e63392506d07913e5281e3e48a0682db05d40b6802493e7181c4f94a0999f2038c5f14a0795be0e2468749fd9bb634b457b87d71b8d27ee1c18d6893eb34646d8872d1b3d27ce3d694f693e3268c86d49ef87b252d24f6c2ef06ed27a637286df05d926a64d48024930326043fd44f18a2a13c4a4284f493cf49343084171818205c23ffc4210ffd1f5e08c87d693cb1844a0d81028a57270caa5852a935326a49324171818e05c2295d2690285006e00d852b26d5259e1f18966939f05944e749a38182268a4f1c6e30e8d27862e78d8c93bf17342e78dc693bb35344688cdc93b70f5471389a893b3180c210908d03b205ac22a49d3a72a4fa449b49d198521cb45f749cf82b600924e6cc3d0f3a30e24e4c9a907bd271e1be8aa293730a5c5d7490581ea3c0a14bc2b7138a191c4dc934f0bd64f8432f940b214a1d1c38b93ef07ea4d6c99490df035a0a5c20a827b057e112214bc29712090c7699493471cc218a418e49b98c8e0adc9f7830f1371271632387a7056d270e00a8009028527063a68876937b00f4b6049b9856e17ac32391470e4526d610f839f29d5147e071851e9367)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181c06a8eeb0d9e4dda5bfc5f116fd2f366ed8b978f3a375a5c9cccd0f3a332a295c5eb0d350c4e1898ced0a560c4c59085cb0d362db62e88dda91e7180c47949718b961a6cb0f48f38a0a15646e446218c4217ac6ec4705adf21db2295cb210626465c303851311e614ac38285051bb51c166e085f10c1e223c40b80e50e0a2e4c5cb86f92ce646dc2068b6c8e0b181c289801b0e0a32b2295cb210626006c8cb86070a2623cc3018417035e1d8c3778971232215649d595091db63f34b5480b10a560c947be8281195525c600d8b8b1956169c5c948f381ea23cc60846218d363762189c3130c4225c405f8d07177f173c5df49718c42006c642462196420c4c31080bf0b9e465ca0e80db01ca4cac6484621803633345e684170c06464406d81d9199625c43798620979b184444788c30b9e465c5e9896f1799327668393b919092c7677280bf163932469f28c24991b223c644c6f3191130ee61d93b917a532264618774990712c48e74c779bde4ee46594c018e7e04ecaef4ab395664ee458b4bd78d961b3c55b49c78d961b3c5eb49818d961b3c64c46bd81aa3b6a347c0bf16910c4e4e38b210c0e006c34d85eb01aa1a6c2dd86010f4e10643ca87b50d161fccb3983f50d1e144c90c86bd0ef6418c1ef857926320c4c99496fd13023cb24e3cb210c021e9c34d85eb0f6a1bcc308888f11862bf43ba80e514d926161fb8984931b1e8cb2d41e98f3a07a24bac5d712e9194e1c4865280bf017c4c6406180c230023b3c79f0ecd04e62bb8138864b0c94ae049b5883626d2221c37f138d056e0ad84428fe3109c3f8429387b20a4a29fc4130a7d1e2e20e878a98870c9cae549b9803626e2617c0652559260e20d898282170dec08548ed87ca23b260ec5f32071300e2058e20931b19fc4c64c018d0245ea5fac249071d2f962fb9724872709241c9449d880212725efc3831ac12f6e204840b17c12f661fd835b0ef91d9e36595f88a6709cc13a84c487771d7c25e860f1122421442e86cb279624e4a1a939b0ece0eec5918be5016e1ebca76853318012f3e2f885f317fd2efe44b93b90daa16ac9b44bab8f4634125bfc60b28362dfa5cec4091d252e463d18dd6971f15e42744b7f817e1f025b8c60325c23a843798b7096fb0f948b24b7181b61dd25b0c3f9026a06e25aac5cf0fa21f4c42e889509a216ac3054b399b32360c9f28c9a9643006c1714abf893e0702531c23912fd27fe1078049008a070204ec60125c21d6c04e450d82e61d6c28649c9887a290244cc4132e211b0e1f8841929fe10fa29ac0a71e7512d6b0a89c880531104352401b80360b64014427ba77617ac13d444d89ca19aa014c0290d8652042268549096a01ec29a9169139914d64ff84b580521b0ca40844d14c6083455f85350b1212d229ac02900360fc420b843f003600a4361948114c6113499595ab041a529c532808520f2105c30181af07e2181c9d5950903b250c405982f1075e44bc44c83131d0e539c21b8e731d1a44c429a8e82889b113455f802909663f524ffc01b14c6529c935932a889b2afc2c48abf14c600a4361844d01ea3f5424384c704fa3a44051829b09ca3e1c7dd89ff04964bf47ee444d957e121c00d8a6300521b0c26383f10c0e105c9958fd5087e105c30181af07e209f49d581d928624f6c17883af29ce53fc898844d29f92afe00d8a6300521b0ca4086070a2a2c842a48abf294e03d44e680e11e052afe0528abf1d0d2c86303851500523f5204cc09908bf117c25c4b0f81c22c260718cf68d87006c01486c327a5266642c8cf7131f038c5f0427b84f626623bac5f127091b0e3ba801b01ea105c30181af2a9600a41f8868f229a1e543ab86b50d86105c0d783f1087e4eac4c74abf94ca021c6dc879d1b75299658a879d163128d620c869493a7104c89d44b5896a27323bac01b05ba00a430385130c0210643ca868f2daa189c8b5932b1faa3f2c7e68f030e12202a347d46d280512d62f984b511fa1526683879d1a0912d65618b152d462c6221bcdfd0f3a37e2106cc7d0f3a31fa014c01b05b200a20bac7750dba4daa04ec2d306e500a600d817500520274303851320f21e9ca53879b0b022ea450b888f20fe41e451a4175813a00a4531801b14ca10dc21e85490c021d6c97084b5220e4a3c347800902ea1c043ec86270962083225ac75b0c0225fc1b981750969152621e89d30a912a7e14d823a94cb0274303851314c641e459f462d8eb618e2106c20d239d12d625a962d0475152625984b1044d0276014848714c6006c04e80f50c06105ca53926b03b250c49ed843d12fe15747d08f8f0aee15e47de803f067e477a04eca630036152404e45738b6a15ca2a4c43d1f4218b42a4860125c224dc5c8875704a64cf45204549a51e1522316d4f51d0e0a6c456409d94c6006c3cd932b14ca027483c85cf122a2efa2a6c60125c11526520933904a73e3cb138fa0813b245458d402994c6006c303843d086e1ab428a8fa104a603d4ad58603294e389c0ec9431013a4f6c7438f8f0c5a16742bb85790a9215347de803f0e5600a479a42538c0e006c28a8a630d5a3f2c21e879b26562afc54f8fcb1f42290412482531ef92afe21e8fa10f363a1c1268a9f8f4e2474532cc49232e2f0a531c2dd003503f6308941b01f929862e88bba94bf) (ReplayFast.packedGroup 6 0x3dcc9a793bb02f6197c37686b90d6a0f7c1b284488daf0c4c14b86d6938f263c37785cf06260adc2f7860b112242143038513161230ec4e38fcc9613173c2f7860b11224214406888f20fe4b4c99783c1076a31dc1448c928d1f035458e8ee5265e1a3a4c7c98f0c0e32fa06bc72501ad296e584938a931f2c7c189860716e62c7c4dc83130c0e144c2cb968f016e0b642e785ef0c16223c83f80f514b63c0c5c38cf501ca263a67acc2329b633e25c3c5cf0bde182c448908510ba516cb5686cb076a4ecc9698be8963f26e43038513173e3c0c16c8b8701ca038c58f4b9f85b203d25c3c5ef0b9e2e7c67a8b24968f173c2f7860d112242145a393b9170d33d61da92d299e3181c2cb4ceb822e04dc092819102921ffa1a3c605084a389c90292a9035e0fd400c93d505a20d1a5cfcb9f2d5a2e8a66fc82f12b6542252ec28d1261080e8028245204d035e20f83f705de06b41ef82732a720e54adb820314ba035c039913899af451c0e04cd589364812669c68b1281333e13b8cb099830e244c64cb7871210c2659c1ad11a22f844c28c4886630f641e7833099275ab465b4c89a2a6165a60dc2ef072e3a7424d949a97af328444b8db0828706c40a14bd39206367a310c14f0c412e4608c968895bb0b645f046d7938a26e436b49a188224b4a189cadd0b3a03f45b88b9101fa0c4c5ef8819931a375a189c3131342215c5e9431380362e4407e8bd7003626840d6831317a617ac20090db2a46595c13b80af1962206429196e297af32ac1f28c191ac217cc49dc40b12752f4e2ce86070af92e5e04289e69723167407e8d8c96e32e446c6459d8b3a2b7607e8af68c4302141c281928b3b03f45e983130c42180c20a82ab0aba181c4d085592322144c0ec80db0c2222542ce85790aee1f4c24380051f7a18f41699166934303f45ca462181fa268460c8b97003617cc5ca8add0c41268607e89a118312b7665596a10a56376a4d0c0fd0be6006c30385131faa375c87496a119551e1e3b682d9195518ae57587a3162903f6189862b0f0e03f235ec37f134103f607e862b17ae1af460d85f1294a223c44d88c310822dc440a8e93080e2b7260dc81515f51af65eb86070a26006c07e862b0b9e1af42f894a5112221748428c9318362ba436794e28d7b2f5c3038513003603f43158ae3017e2efc57f85050d79306e2828cb297af006c07e8ab4888f101c45540fd888e03f442b862a9167596483944478c56006c223943111662d42362c2cb0031111e31585cf183603f44388447017e365c2f894a5112221749d986cf1b5d111e4388bd681fb181c289801b0c560c4c155855d0dde4aa406d8c890dde181c2898fcd0d9e1b1436a80bf1bde03f404384469913006c301842103b23f3430885791982223c64480049837181c31585130036035460d80db0df6323676d80bf0b9e2d1c5a49073191a006237dc6fb16a1306e954862a91672e842f894a51136210460d8b748df72e842f88897177519e62038b12888f12f42f88611111e230c223938501fa19e4a2888b30df52f5e00d8ca091e70f9cb5647758de61532315c62b152a18ac18986070c02108c00d87750f36586c3ca8a6511e62ad23bac62b003617cc2e7860f113621043ba862b0c0e2f5c65fc7a729ed2f5e2e785f30c1e2244842801b0c0e1bbc5598bd72e1932ce3778ab317ae3f3264cc3e525c51dd655a896115d518ae315879b00360c4c30387750c02108cb0d879517aa2734479c6fd0dfe144c05f849d0d791dd6315879b0626181c30084232c361e5437e86ff0eea310c24e8c908eeb18ac3cd83130c0e144cb0d86f3229a006c47987750a56324e06a80bf1db51dd63ba907b13030b6c10647758be61f3c83f88c322961dd46b448f38c561e6c18986070a26586c00d8b930a5632fc07182cb1e050d5e1ab81c08c5718ac479801b17aa30e440a8c0891e718ac00d88f3130202fc60ecbbf1879260600d862b17a923ce29587a701aa2c72315c01b0b9e17cc307888f20fe230c8a5862b11e626042e785f30c1e226c42088951172224442e80bf12c21b3ca1a870b0de615346a6498199a6325a479c5cf0be6183c44d8841111e230c479854d0de61dd465989611b2918ae2f985cf0c1e223c83f914b112a22e4448885d0c02006c6678981017e1b3c44b94350e161bcc2a6862b1ad5260600d8ccf0be6173c307888f20fe452c4618cd3130214ac5a249818be6173c307888f20fe452c4c08c99183a038c6494cd38a9a1bcc3ba8cb4999f173c2f9860f111e230c479854d2ce61bcc3ba8cb3112e37ba3bac0e30ee9330665b86cb196532fe06a85130d1e3b6a658c41b22fd32be1c18bfa97b317ac9dd929d17b1329e6ca8d9912723442648cbb70f462e1260dc4071d2530461d8919b1f59246e48d838b23892dfe5ea8c230d9e50d24b8c5f32e2d23ce447907f229635e20f4c6f903d1167e20c860103b205ac99581af07ea1e9c9ea862b0f2a0b443a983df2c660b82189cb210b3e0c4c34d85eb16ad0c4e18985490b3f0c4c3cd8b2116fe168c2e5859f0b9e174430087b50d3625c437988f3183623046e14b7f86262c845bf8bd3979a1a6c2f58b9496ff2c845e9869b0bd630445bf8ba098231a6c2f5801b16a12f4e59083130f36006c5c98b37139a2f4c912956305c12f4e00d86ef017e)) (q (ReplayFast.packedGroup 6 0xd960738bcd026b0a3c09a80e706ca36341c1881886cb352c5ef83648777039c6b0428f865e0a3c1b1c7a722a60d4e1898cf0851f039c6ed86070626072c0738135051e35842e88e9511362104acf8d8c851f0cbc20c8313026a0eec0d786050b664aa49028e27105e387c0088a452d520a3c509432f86a60c4c2d9813501ce0d8c1978d8c86cb0d946a54363852e21c43d3817b06c50d4e07386d7062616cc14b80e709a218142ac8352877704d40738c191ac22db4b4343b5a872222a1b1cf63029e05345f943539bb60d4c69641358a0618142d981ad083e039c35c86dd07f20bbca6283b50c22226c4208d8d06c643fc62e921504ee39843768663066a04d409183ba86c717b4676898506c50ed61da85b30a061b74a618dc906261ae43238e95113621041fc94c501ce1b0c13b8c1b0bd90ed635c83b48dbb16cc28188570d72039c36bc3130dae191a197c32f1bad1b5e6c685ef1bb634b44b4887c8d87376c8958cec8d73140c30285b3035a4aa443883f30ab21ae417783950a7e02c466a832316c11ae607389fc8d3b46ec49545038dae1844447907f01ce1a72268c0e706261b0c26886b90626039c26886c31d2a223c83f85030dba2f9c6608bfc8dbb3a54447907f01ce598c9978d8289a31b0c6e78d871826349c2e8840b116220fc43184d08d8737345b68e951122421460c89a11bb6375c3c38cec8d731744a8694cb127a34ba34ecc19265e37022f6d4b918d516ce0738b948a07305cb318d8a89a341cc6de432f998234b214ac47f0e7a1ae41978295221910162f1873d144d0ed60738d8c86c72e7465543539206371a144c3ef2e21039e30380e70f360a24213835306c654ec62143638626039c14487a31c061e8c2e78be518710d4e07382890f462eda193c40b1366598a144c0e70f36063c144953b064d0a261448b84864f039c1938289831e06bc073879b082e0a241fa83632cde4e1c9dd934f27de436ca02865f233a1bb40ea86b907be0d4c99443638626039c144818f068e1e6ca45874d0c0a1fcc2e789b90bde182c447889510da1f4c5d39455029213a406d863d05ba2cfa144c18f01ce0c4c144879b06c60fcc20b81af01b2522c95492250d160b444a043638f3659bc20b81af0c0a0364a459205244a389c345835f138e387c89e86c30b650a26073827b8df62eda0c7c9170512063c60489170512063c073879b27764d3c32f86c1080206b42e783130be609ec37686b90d6a369c0a6860b1e56223c4488405082241fc436885d0f260f7c9c5874d01b615942d884d1016e0704994836305aa339213dc9170512063c073879b0b9e0c4c9dd86dd269e197c20081ad1b4e053479584050822103c6728d5504e219cc37f827a831f0c4c073879b0bd61a742f685cf0c16224442e818f076a140c5ea80bf16fd140e2e785eb0d3a17b4305888f1186308c4b78adc876b173c2f5869d0bda182c448885d27761b049a7860718424ecc05b8cd6831f0c4c073879b052e173c2f5869d0bda182c449807f11222174447886d20fe4eec9a7865f0d8205349c583b50dda1ad4224874d0aca16c426880b70382045c07d818e876b0a5c2f5869d0bda182c447907f029a3cac20882d914b50a2607386071886039c4e680e70b9e0c4c2f987690f3a140c0a6860b1e56223c44883c1076a104483f880d13ba0a245c949dd85b24cbc67c47698626039c28185f30b9e182c447907f0ed24e2a48bcb2d122e17cc2e7860b111e41fc9978ba0922f0c4c5d746fb8f3a2eea281c9171c090eee24d87fe86cb26346bc40e781ce140c42b83650b9e0c4c1dd85ef0c1a223c83f96630df627724f9c397227d27765ea8815902a30e237dc31306ca0eec2e785ef0c1a223c83f96630b9e183444d8841187252e45e1861305ae2f82309c8071845140e1b2842713e50ee6af1967881cf039c1b28b51102a2eda073c31306ca0eec07385ef16ae173c306889b108252e452342b38a263902073c5cf0bde1834447889b1082225445c88c3102e1024a5c8ba1097a2edc38a86f91196184c8ba906d0772140c07386452c160aca1ddc4270c8d0d964ee83bb06ca1bec189864710ae17bc5eb49dd86261bec32383650776181c06a92a901b62d1c2898c8c8df70eec30283130c0e25241dd86050626181c4ee83650df52afe3028425247527763f985968d1f002c00480c7157d0d962e789b90bde182c447868f13ba181c1dd88c30a26215c3028425035e0c4c30392051c4e390c71f85970bc60d9466f851c86cb4aa406d920506ca2dea299c9c72a110d964dc85ef0c0a10940d785cf097a4e1496386f30a3253c42e483650a6656224eec68f13e5271e1398021105d1a3e16c868e931f256c902468f87761814189860712922e845ab85cf137217bc305888f118625bc5db43bb8d1e30241dd868f0b9e1b5c2f7860b11222034447907f25a64cbc1e083b519360a246ca43bb8d1e302418985cf0dae1a3c1dd86070bde182c447907f265e2dec9f791472b490eee34786d70bde173c303851314963904155898f18162ffc1dd8c06931f173c2f7860b111e41fc5c0932f13ba329a347c5cf0dae17bc305888f20fe0c4c303898f138e1e9c1fa84190a261a3c5848e65269e4eec32f86ed0d721ad41ef8449228e578c7a58355030e40c2584c7a707ea1064289868f1cca) (q (ReplayFast.packedGroup 6 0x3392109c671065e084c0e58d19116b0fc42d7d28d240a055c21286051c4e4aa40d78abf2b560f7c25a85ae8ce30cbc10981cb116a2d744708b650ce22d0a45ac605084a0cbc10981cb035e215c84e920502ae22d41f982d107be255c17c48b5990e345c68d81e91a211c8639082f8904f35243038826865f0cbc1098b66904f209c6a2467196d207a45af432f8396084c338832f15a519c63cd92251a310cbe302842504260cbc2658213039634621a3c691255653c2168d2a90c0a1094a8182d120e253c2109c3472e122b1c469842527ba4a341d193d505ba271495480db0f3619c4212860527565424059893f0c0e2edc5d08b7517762cfc37c897d04262e5415a952d102e1b0445a870a927f28b42f78bb717422dd459f86090df2084c49f48df88e24e044eb86f30b62237ca784ac7868e234c21288e10c0a533c4e3cbb717422d440f48bba91a7072c1a38605084a533c5c2481d83fe588a400cb450c8b1c146bc453396a21c145db4347938e181421281af068e006c29943a181ca14221a3caa50c0a10940d783472552481455f95092a9614fc417881d0f3629f495480db084a18147139205176e279c3088b9700fa021c4478895158e205c45c83a10af215dca78803f0de645d415a870d0c8a234c4008f9e903b1094535440d881a2072563cb4115731c146224aa587de181421281af255216749028e27157e552c29f817c938f181421281af240a5424171801b138d2a66431943e950f36546cc96a1193513f627e8fc294ff105c65c434387f60d0a53dc0e5249a50fa53ad4c319e116762ce84458bd24a5c22281be94d74f0c1704a438df245d20eec46308c20772201c4030485284e69780e715a925964a68aa4922329fc5358a7503d229ea47cc5ef12c909ce13992648397072c66881cb1756072c47c8f4f137224444fed3f316ad24465618135217a1c9439e8cfb2d1227f45ab48f98396070c6838cf7036a224444d90851082284c4dc860516ae244447c8ac292232444a5c8cb319b1284e64e8ced16ae4b3c54c41cb8396284a42fc603080206bc899912f149e217a509cd35100e351240fd53b0b65072e0e5881f27e62e844038bb6903f207c7a749018c0e322240fc01b035e284a1a1c79b0685072e0e590fb084e181c6218409103e26e47ca8bba903f102448041cb884e181c5218c43039626e42f78409103e17441f38b12903f37c44038e0c839710240e5879b0f4203646668df10de6207613785f101ca207c8db85a3103a218c30541cb8812181c55c81cb1f2a2a1a55cc3131533530c54c4a878812530c5434a998de24b02543cccd1be237f41f285f10b9a2c4a521c409035e2a1c5218900950f1e845dd490196a62402541d0731741296e303859a9487006c509c4250c0a14ce29992049417218c8f1467182564f449ac80c7018216d40ae81d70ce206a24ffd2cf23da4f424fec1172a7924462f7840707ce1e842e883831221090e0d7842501b2522c954824324090dc60ac8370822b0f3408a49dd801a00240c049b3858a48b2121c2d12c5109064d98241048609347514241a03e090476249b3a0663aac1229008930f01d40bc492b8b7617044958206827b002409e498581b6126c274497587aa0f641cf836c92df15344528583285e4c6438046a7879a261a090c2f502424e3a31cc39505de593c35394570d0a18e24b4c7832caa120a470c8e125511f2e2f38983072e0ddc1ad965e8f131e243e586db0dc21ccc24186729057179c1cc82ef06b6597c513837713050d6e1fd84230e760d6a414c6c1246d1e26a6887cb10521ce437f86728d1b130c01246418d1a1b6c3708a430cd21cd4320468d8bce597ca6885950e761bfc346435b8e6a113c2419139105608ac1ad434f949e179c37e86ff0282120c0fc831b0a4a463c3c480770ab60f6c1a7444f8bce0504415844e86ef1b6c370844e859f0f7c1678376927b1b842ca42358bf208d2495c1410f29247e20085eb277e27fa48bc4bd1031219e17783ff0eb2113c1ad8866823f047c0978024916317ac85293b727764cd49a7488b8d96516c2eb95269103282c55e80e3150521f6533815314e120d62ee87ab0c3d08061008024903317d49ff47f387ce25d441a93ca899b174c25e84cc8b3f1e5c3ca93310d1651b43ae856d286d0d1e2cf83468fe3215c29e4799ac2a1e623c3c0e315c51dfe3bf838115311dfe54d8387158d1da61c08ade8e3f113c0bf402180422c4236bc2ef0669008601086d714fa17740d684010bfa21343d2891f2776197c37686b50d6e112c2e4856d2bc51b5e36b8af68df70ecc65883b08dbb1fc457546d780420ffc2ee886f0f4a23c43bf86c114fa41dc73e80b715862a5458385d31295008658880210d8729f4267c7e50bfa134c0d685df26c2133c92581d32811008601086b996322bac3cf8b1480432c6429e8aeb00422bda223c1ad07fa22da010cb1507ce4f2c46d88410fba1ae422386c300422a0c4408a6c8d87532455a40218d7209c41f393cb11b6210421882d70fe200841fb94c5035a299a223c3e72796236c42087dd0d86532436e86d7088e2ae236ec44715511b5e36585d711fe46242038a708d87111c54346b9881622aa331c9a320ed17b62eb87668a0757843104291aa2a578c3ae87170e3e1dec1ef82910dd913463059511111d) (ReplayFast.packedGroup 6 0xce17d82e704720b7c7c391b304be09741928ee51d223eb479f8033031641f2013c251004e157417d820b06860fbc21081af01b2522c15f82628147028c1288a528147028c013855d14e9028e12880270aba0bec10582ab014608e452d8cf1090e14c422d8fbb05be3e1c127826104be3e6c7ee8e912d6e430c27c40a385f6082c21080a303a90d6e17783ef22365bda051c0a305de094417d820b084206bc468928107de0e549f140a3804e15744178e1f06b614c4263825105f649cc52d845b1f76028c067827d12ad0d6e3ec80268687181c3158c430686207a14ac36516322c54b568af684c71bfc4a04251804e157417d820b0c0e094416d87ad07f6181421081af211a210c90280eb057a53144a8425387f60a5450d42518c0e009c2ae82fb0416108495480eb01da0af412983f9093e28c4a628e1f04a21eb434782e684a74aa417d820b05860d6c30385130f3604d407680270aba10840d78253131e0b9a129c43d05b229a44e4825304c628821adc607004e157417d820b084206bc33e87ad07f60d6c3e592a901d603b415e8a3f0df7387c902435b8f5a0fec0d792a9057a1bec90280ed01d60fec21081af12b611e41ad8e1f02fa049c4c8435b8bce0bbc1ad8a26932329146b9467da40a009c2ae82fb041610840d792a901d603b415e83ef147e14fc70f42378c0a46420f4cb41167a2cd44a68b30804f009c189829703d1009e0138237090a0ada0eec523035e1784b7184c103b9172e16d8b3e846f08dc17d820b13224812169c2d32ab2549211bd32b004d088e111908a80eb01d41a3402785f6082c32386070626276401384c7084208dc3d68c430c0607643039535007e15dc7e4867d1faa145425884a5090e12cc7ee8fbb1d22397c8ff9450846f0bec10586410625082e07e820b046e2bd42e54b05ab0e2bf257ac55d0c0e29944eb859695db529457b4ab395662bd22e5c1cb01fa157410582370b9613bc54a897320fe223c44cc5ef0c1e174458c4237846e1e6c10583ef113203f427781cb046e2bb42ae817b029a03d40708ef095db27343cd91530fb108de07e820b09de072c11b4ae997f21db45e44237846e26842e887d913ae530c5dd42378fb22ba409a8aed046e2cb2576c5d11d2a22448428c390eda2f52574c7d913ae30f2535cf63087a3d424ebc7a722a51f763b68c388fb31574678420b81fa13bc0e582e30fb2082c3ee8a9503c62c623eecae915122bb41458ae28417181c6218b0513ae1f744d085d11772082c5d147dd954a3a5444d884114d61f745974b0593ae28944d08b2293af41e41b247d9839613bc07e82e3161229f431594c3152a10443ec8b050b9a510c0748afa8fb3530c54a89d7035a2c1c105841107ee17348f18ffb113605240a9884108620de456d82ef083e54e43ec49d793ae2b8a584c2e301fa15743038b09042616ca584cb090f3652044804b09a0f204d2555cae915565a84576490181ce2dc2407c5ef0c1a3fec44d815310822b5c4b08aa88f2730e43d18c0883d316cc58540fd9372072c27780fd18620a5c0f445cb8f4e24020f4cbad169a56cc5cd40fd8f2607a42e584c701fa1e6cb7841e9961207a43c984ef0b96203c3cd83a32c6a2e52407c601001e203a2e5cb0903d213bc2e58b1f232e160c5c64b1f89de1e4c0f48b090b9613bc300800f0b062ea48cb45cba14a172c8cb4b09961207a258ecb1d1999216e2e885f31ff618340a4889110b642143b68afb2d0e359a58bcb172b662bfa58ece0d2b6637c2584c79309de072c584860701ea03842c0958a96130c4c300800f101e2c7400d83130c02003c584880f803610442f9879b17264f4caa980e104de203a58ec5d1232d2c2620885f301c2073483f888f200e37ec6ef95b319791c163828c3883d31e4c27781cb03d12b9661c8c23129a30f251eca8d129a2a5a0f4c01b15ca28f45ea8c39165e07a45924a3d803628f2572c01b17aa14ac4e68c3d15ca1c146104ae583d230e256ec5cf232d242e2e6890a958f17442e68dfc954b17445974a8f8b9a2c9a53fc135151d29ae8958bb8942317442e68c2a93fb04d457249d7a83e44d2433c5d10b9a377a3fec5cd16260f9466147939642191a338c1531e5513be06b8cd0831f1e7444b40d781ae1e4c33881cb17c217443b184ef16ae26e43d08cd90a92063a277c5f3190a2d5c1d192cf19da13bc44b47a1825606b41d183ef08260bbc49492c28f2719c43b187a103962f8467285d114211c0620f87010f251f6643387d886470e6417783fb035a04ac0e08ea9065a0c8c05687fc8ce3341c4fe80d781ae3342197c32f265d063e0a9968481af072c3388ac3084e035c0c78cec81af035c3cd8549290228f2197c7e9287d035e1978b5713ae2f846828d070be65a842e8860f190a223c44889b9046e54f483f887319f6045c5c0940701ae33624ebc6070f4e454c4eb4a3d88321e9c53549d78bce1a6c2cb4957853628f23d0cce50f42341a469cbdb085d19c630382e311a61e6c62194810ce22dc43d180e71581234e171801b0c0e0b9411c81fb11a61eb452d8cf11f0e121c29882df1f7612947ea48d385c6006c3038213065f04d4561421390aa165a0e5c1cb04260cbc6688ce514fe2d5a197c21319a20cbc10988d2927f232489748d3954a2d5a338cabb01ce336a197c2130396)))) (q (q (ReplayFast.packedGroup 6 0x4f6424189f118ca089c8818263a2361704002425d85de0fbcadf841b22e23c4c89c82b90c6e274c16285c10c65088e0d98cce83d307a42184205a82e56420fed1cf044e01cc0c09223001a4bb20f4d19b0702412c6bd40338066009c027c19d240900ce30280330842009c30392a908ea013c9f983f9037a5c2484e89ff1d2e0882027c027251a181c019804f04421814210802708ea4aa410281e90c5e55dc38b875d1176088a0f4c58303d207f4abb926d221108163038033009e088401392a901da03ac08f80db0c0a108423a820506660974a8a90e72aae153c22a9547016e507212ed2a905a6181c1108605084211d42c485830eae15d48f490e712f2199428a825c840b181c019804f0442181421082052a2a2f043038033009e009c95482d30c0a108423a87ad0ff62cfa102c0270c0e00cc027822103d21d4c1028483292909763958c6484431eb4a45404f804e4aa407680eb023e18142108475006606bc1fd804f04ba0884196833312620bcc39d848329e20da4af182e70e9e09aa110c027044207f4317425d85de0b32110c03305cd013e95480ed01d6047c32080d505ce0e942c1858903d259440274213844209aa0f4d2eb14a100ce01383a3119a009ca53842107de0e8c16d81af0c0a18bc47092a905960af416194f1128254543428033037a439cade4033801a002c01393dd0746181c0f489c912fe024428a402785f6082c01981fb004e0b64315402785f6082c01986070426009c15988d0804f07ec01989b9004e084c00d8a750cfa214c74a42138066006c17d820b04c609744688e550066181c109425d83f600cc4dc8027003605ec83c825d10fa3d8a12ec03304c6181c00d821283f7098c0fd803312021e6c1ba41fb80660bec10581350036181c0fd88d105b23954109c2130f5907ee17d860704ba098c3d68033026a131c13e80271372006c051817b19e2116c7b185311f76053422c8c1103f63e1a131c03305f60b64105425d80660bec10581350c0e215431642538b421eca019c0270066094c1b28a65143e09742f78e951122226c842884104c60a245558ab312c22adc3b38aac851300cc129836514ca287c013825d1d2a2244842888f20fe098c5c08289072a0d4c1fc81ad06260bec10586071d520b6c149859686a7094c019836514f90a2656c8aa927722b82131ca8b152e4ee4540425d86ca0c4c53f8af3155e2c342f9889684a700cc17d820b07f6094c3cd825d05de098c211892b242a18ac5ec85b284c71054144425d8066094c189879b004e0bec105825d17b20c1c1dc425d8b6619f454a85f30c16223c83f825d17022b7a129c0330626181c5b9835b00660d8c09a82fb0416098c2f7835304a60de421b8431107e218c57642538e7a0bbc20d83fb080a094c3f18ca3043e27cc40e81b307ba18ec00882d486a700cc1a9425385de0fec88d8cb108360ae4b1d89f90e76094a21bc13515d50d8e1ad8033026a29f40198027298604d41b18a9513be203c205840f15ad0d8e09a831314fe27f458085f3125a1ff21adc3630067009c17d820b0c0e00cc3cd835b139a310c53285f3082a0b6c106808505120b7c207890b2b3610dc07194c31741114e281897686b700cc3cd82fb0416454c303862c85bf35e43ce8d7a84c317bc49a421d80ae08f484b8214838b108c24182bf2a39049e37f8757126d00de3128627127900ce093803705f6082c051845b1f76121c72a91530846530c298802705560714130821d05ce087c4c189f3072e08e47cd95510eb2014c16f8fc91f0e1a040ff863b140200cc16a426185f6082c21180272ac60a24130421d856e05ec10e888284c30adc0bd884f1ec5049e013884705f6082c30381270f5a0b9c3e5817b07f600dc527873d138a530c4b485330b3608e429884c7090e116c7a982df1e9a09847a98f591eba3d7c32484530cde497a093c847138a00dca61802705f6082c30383ef05b6275c21e81270c8a18e40f4885b06b65174707859b1c2a12cca31485b82f208a403382268c8b05ec42d8883109e29ac1c28d7b0c8a325a427c85b1106053442748839132214e447907f14ce2e04538484f8bde2a94306889300fe22448428b2f0c422ba2423c2fb041600dca6186070c821eb416d843d0b021ab405286070a2a3e847e58e87049a07a210ed4771ec507162c080a2806f131c01382fb04160aac21181c519e2028cb158601090e519415f82c50dfa1e547878f9b0d2a016c321845d1f76157472a85750af23f247b188bf0d02213c429884710124c0c8b0821d1f0e00dc19e8ff3064a3d0a0e2c60705f6082c0e282db0f5a18b632085968a6751dc43e41c58c0e0b9c1f787a7087a14cc2f49359037e02dc2cb82e70a660bec10586010c5a07140d682fb0416108c4f2807b12fe0aec19291cf0d5a12c44568fa08a6714cc5dd462d8a9a0b14316485b8bde2474306888f112241fc84287d91702220c0a68a9a838b009c48e8611111e224483f90850fb217cc44181c5039a103c6bc8c3f0eda316a0e2c0e3038a310442d8c72910717ccb428c5501c60722421c2c30452220a3eeca81147a2a4a3eccbc50fba2ef2363c0e315291a3e36593b28cfb173c539425387f6094c1ef4343a18e156a131c13504bb0c4c53b42518aee27c2051c6070a2a3f52013c25105f6082c01386c70145) (ReplayFast.packedGroup 6 0x548c13b831d07bd01beb00806f02ae254c0ae406f884223d40ec811d00de16f408a409d813a2e9a07ec033191d027607e94a7013a2e120b0c75b0399027604e81cb0b9a2a0c1f1889b1082079a04ec5cd01fa4aa40b081eb013a10c441f8863150502761bc809d038907ae0198b4316be0f942f890731626226c203884116b610c41bc809c82cb191c47082b681fb05945c288e101f90596213864723c6226c420816503960f8c0f3d72916ad0596213864723c6226c4208891210a146c2e6816527522d444b384270c8e17bc4728e9307860f143d784bb0c0a06bc5d08b7517762cfc25e815f1bce2e540e685e7132507361cf93fc838b0dec5ba416580662d9a097c4bd0c12223c461886d0a12311ca2a40fd856e17bc074c03316ce046c5dd40918122164a06bc37b16f9034638b876e81470fb40f34033814603a406882fb0066072c59640d181ae03f453080d081fb028c074d48f004d035e17d803301ae028c07e8027166603a4a47812f170a2e7441b907f17022dd2097c0270146523c5a840e993ae028e17d80270066072c07e85ef014603a459692cf17aa30f444b8c1881d3009c05180d12ad22ea2068c2fb0066465c06b40a385f600cc0e580a3004e4fcc59640a385f600cc06b802701464fcc06885cd14462d2c5ce883720fe44d45cc40d185f600cc07e802727e6028c06b84110bde510c30680e9113621040688b9d16f5034617d8033004e4fcc06b8411288603a45a440a3a54e009a019c165084e04bc013858f0e22009c06883a5014604bc019873d08fe5274ac786c117aa07fc0f582f309062cb4a7680b7049e0a1c34f881301b61f520b2c0a3059904ce5c082508147009c0688133025e181c16d87ad0b1e028a099c027025e03441d2949d0e7a04cc19294ed2b1e02dc8a98969049e1a7c06d941c826704bc8a9873d0be6009c09980d1074a5274ac7833107a607fc308888f02ca41fc205906f039a05244b480db0352095c16a4165804e04bc2c19153138a223c83f8b811666275c5b5412f806604bc0e2802702ca04ac1fc80d1074a0cb45fd8033025e0d4c0e28bd5080e22a45088a1686a704bc166c0330599089e447907f044d0cb6177917113050c961d281ff200104be0138165064a0714097832d2ad20aca196c5f31b42183444890851b621db46d74325838a04bc650904b1999071601393f302cb2d440e28164859b0b3460441c5838a2e9c1f282d38b9a4722166c2db01a107160e282db170904be16d812e81a3009c068812f038a04cc8a9847f0e7a4d349598332838b009c09793f3004e034409783fb059a059451681c517410b36177839905a50ae66d896a11b5d0716102840f16e904be15c94c3004e0ae4099812f01a22e141f783a308e60bbc0e282cd16ee103ca108ba2859b17cc013813307de0e8c23982ef0ba21834447907f0b060adc5c08800838b00cc0e28c3c857304bc0688325059a0ae46d842cd804e04ac03d82cc85730ae42f985d10c1a223c83f802701a20c94196812f044d0cb609583f905de0e64239432597760ae42f98ba90c1a223c83f812f01a22e1419295cf17410c9601383a307de17cc5d4860d1122421419296670e4a2dd408f96fa864b009c64b82ef05a7047c23942b9825e034403d82b9004e04ac0198c09059b5aa405b89e4857300cc59781c580661c145ea412f825e530c0e28ac703c63334159c3e5239107162138033025e009c96782b2825f2d4c0b2840b085e049e41b907f2afa2e82068c2b9004e049c1d18399025e03442c182cd1aaa103c9f98a2303890b36013812f01a2160c9f98a2d004e03449f98a290573009c06893f302c90ace60c8c3d181253245ea41c5840a365a0b2c0331659034609780270b060594013812707320e8c1bc80d082cb04bc013812707460de401981c502ca4f4496780b72cb6302c5e58bbf17f907162c1802682cb009c09383a300660de40b2965b179d04be0938033025e009c9f983a30c8e0e641bc81c52566454a0e2c5ef02ca0714149ca230c1a0a264478263a0fe09765c08d54838b0974218883f14162dba0b2ca8f0c1a226c4208431164504be013812707460e641bc80330c8e04bc0b294c314c22cb40e28d551242365a12ecb8120fe5662128d57d1ad50816071944281a303442f9860d111e41fc10282279b2e573c6aa42058be623ea0fecc23187a2f544a68c3883d3054c60141c5ad3a10c49218d6882cb0adc2f78165038a03466d080d110cd07162f781650c1a223c44d907f10822e040f48d5482cb2844306889b108207a4604412f923a2f0c631969d18e1047e17789af0446047a093cb2904ba00cc013860705ce0fbc09781ad259e502c09593d11866595c0d481810af215dc0938589126e00fc91186ad040a145c0e28f8f04a23f2c7d08fbd0c865afa097c25d0066009c09781330b06163c0d482b70d5a07f4144412f85ce0fbc20a802704ba00cc149812f0c02049c2c4897f24461ab415d8165239e06a462b8324825f009c3038593056604bc11384b125d25bcc161868924465984a7a4227a39e089c4cb8315058a545413142b3835207f44ee91e6851317bc48e860d111e224483f908505110a4e5a08ab918f90a263ec8b8118b10976594802705de26bc20d82e707de18e411188a5023e06a49cf92c32b7e4b7412e858f0e6e)) (q (ReplayFast.packedGroup 6 0x37e40038159009e30a42f996a11bf905660008151000e2e9a074c0331a91001e11380e9006605642f980072d4235140af8589056d001e074858900660004113824f02b20adc2e6919723c622543e9800701d20acc12682db1a0d093600083f300662fac8f188950fa6000412680bf1bb50936081807b049a31fa159d1e3112a1f4c87080b70f8a37c2003c5f3000e438405b87c51a6d05660278c3902b2173407482270b120adc2f783aa82b3089c0ac424f844e04c42f98bbb2d422eda126c1ed1efa3e1c21e8c82844f00040a881310be6173430788950fa6465c019800116ce2d5c0e6c3f50f4e0b6cb028ba1167e038c8a181ed1e2201ec524418f8f4e04ba0a8d3ef034a4f52074c033031e03a42e68d211b764ea446c886302a103a6027818f000203a4019891f21b602dc2e68c0f1a4217cc8cb8ce70c1e0b6c44a86ad18ca1f4c0f681031efe3e1c21e91d0831f03a42e6818f039a17cc50385cd0c122244842800107e600cc113811b1a0e383416d8beb0d5a31fc0f686991efd089e6a4876d1a890736019818f009e30f45f790750235063e00080e90c0e14ac2c940e9831e04c42f980e8831f000430387a70b261a6c2f3843482a341cc6da4141929a34d2003cd471a5e063c6a44001800e32840008007009e30246d780bf0d9e2d54093c7c51b2d000600380011b1902e61f481ed0599001e0a080b90be6173c003860f07c6102c57340078b9e02e400381268283001c0008caa824f00ccb4e8c8a81fb102445540b9849e001e0038c990172160c07e4121816e102cac38dc081fb03f400089df2d3a370207ec001009e306205cc0fd193202e205ec40917c502e602780fd017a049c05c812d247a02dc60e40fd8002373405e8001009e30642058f951bb502f609393b70173001c00089df0565001e02780011832013c40a400181fa3284308888f01fa013c00080b920fe181c5e78a87000e573c2be8d572d42354a05cc00101fa049c027803302b622543e9888f20fe302405c8a551b2a573c6a9875b039a162486d8c611afe02dca0c40b982b6100444a88b9035a089c20f854d0eb61bcc386870b0d8201dc392896f059e073417488950fa622444108d191b2e318c1f4914303da0934184400181fa191c2f780010571001e60396a118150006323888f20fe04845c085ef2aa6049c44a87d301fa000409681c1016e1f1466e8d4d08460504173400181fa36bc07e86470242049c01984c7035617bc44a87d3112221cc44788c320fe34644f58d971b3e038ca7487c52286173428d87c3078a02dc05c80bd0002054441881c1000e1edc25f8117108a14ec29c872f0e52458444386f726f105061cf81408243013c60480fd809e04845ea80fd07c658dc41b907f2afa32d2090c12109fe2582141cd35275237720fcc40127761b6c0fc415fadde478a090c04f15ca049c141804f02be30e46148c23100e2f844c6812d03821004527837906f62fec090844f03320322141c04f024e0f94141815b02be0c6c44d884108620bcc469431b8b9a285a179c37b070e2fec0b08bc28507049c019804f0bd20a0c5f741419bce087c20085e9016e032407f81630332036c4ba814105a90b465f68be9129a2fc2141c4010b9a0f9413086470c1e2c4c448889b07822034420843105a25a2408b82ff05050b46392830110523982166c37d298105660278c3c824305640904127970a00cc09885f3024e2d0c5158b48850f55fc41b4127824e2582128c0331a89093e0278bd483d741cc6cb41e986f607a20afc04f00662fba098c04f1659027606a815e809f013c098809d28160354303851302cb442c76d415fa2163bb2027c04f2552181c3d6815d9aa20362027c2e3013a04c495486050b06057407585e3035e013c2a0854f0b921314af186b70f020f34abd82e6809f02742c192a901da0d1c0198583251a5454027415d9aa253c2098d205013a17842128605035e181c2c7819b026223249d585c90a96150428a9290826304c4902819b0c0a109404e858f294e4aa494688e10bc200cc303862f0a2a118ca0990712a2a46c43758342826302742c182e3006604c40b285ef013a181c95480eb01da08841b0861103d6223a098c2e3026202740199205255203ac348815f02ba5454231804e83d721b4902874d0bc205240af815d0aca545423185192362156a0f3c15f13a9013e21286050c0e013c2c784750a2a3e84866872b212904c604e80330c0e522ca7884250c0a481494681570262542499882f903cd04c6a4594f10bc218bc37f86fd0262118c18d834f0b1e156c3bb85151439079e26181af211a4eac05891f52a5904be1d3843e81af271c5ab409d813a5c2414b85ef10ae181c0f38dc901ae07ac6e390e3025d07ae42b8dfc825f4ee465d40d78c0e02740f3928d2e1207ac1688297240a052495480db084a215c30281af00664eac06b83f32d520f7c9a396131245035e2f781cb0b9a00cc12780d71672475c5178b1281af17bc2e6812f01ad093e2f7824f19d2320444b8cf8849f17bc0e585cd025e046c67740d78b9a182408d889b195a363c6b1884101ad07ae2e6809d240a05249549709052e17bc304888f10da51543a6941283cf48140ab84250c0a389cb848857035e17a403788c90192172486f93c7044104560378421035e4fbc2f584930802) (q (ReplayFast.packedGroup 6 0x546714933a825f1e6c09780b917de30b40e5412f825e0b34129852b052e054416d80b915a6039c6968c5108a61084687425381722d9a097c2cd01721e6c277812f290234b42e78a06825f02e4277897320fe223c3f7881b01c2104420c82cd07ea17cc3cd8291236e2d9c379852b052e04bc2248ad30e9a094a166c0b9104d094e129860a852302e4647427f8d120dca13dd5871bd908fe1bd83aa81bb021c53d4083829e17bc3058365111e224c06e8082841b1794b1841f99e463bdc2af8f1a8393103c0a983208327038c07f9351039102e63cd86070172310c0c9953b1921064e3cd81f90c0e02e4621819327760bec106827f016e0a8c3cd87a31b2e181c62193bb0d821e4c650827b2b0e2dc411f835284ff181c86d8c4284f7173c05f8436847f181c621879b269e4eec32f878908420ddc3a389b505cd083605c87931b5e102c6f6860718860d340c941f98f36181c05c8c430f2607e4323914d041a1e8c1b48ce4841b36bc6828d7907c60c5a0fcc0b90f26181c621879b03f252045b885cf041a1e8c5038ce4841b281c68241f98c0e02e462181930f2607e43d18ce52c061c9a0fcc0b90c0e310c3c9879b1b5e05141f28d788327324405cc79b0172064c24282cd05f648940fc820d1372238453e420d8f3602e40c9848507ea522c06c868b035e10642ae829083f31e6c05c8193090a0b3417d9225251a29f20c9c79b05f602e4912827a8173064c05c938d01720b64596879b0326181c05c94810a2603d45878f028173064c3cd820d047e02e45968bfb269e14ac0a88725052e05ec54a80e7029e2e4461c8c19185207e437f84490d0a585a05cc79b047e08340c983f50be602e40a8827f1ad22bf4073887712e237046f0874d05be377213fc1510a560a5c2f983f50f3609fc1588ab501ce21dc4b88de119561d3465d82df822e0b7a13fcadf04fe0eea158c3e9269e1c941758b812baa1fac05b88210382045c18582db088509fe071934f0e4a2b7c5c8832f1ade16840fc87b30dfe262205cc193041a08fc5a88b751742103cae795870fd6442c41085e70e461c9405c85ca847f083411f8bd517f630e46118be10df2103211fc20d03260fd420c82fb0f3606ac11f8405123e14ac09780f5052e05ec13f8d6919ee32d4175840f1702054c07083c10fd509fe13f82f3190909fe07181ab07d256cc66c82eb081e2e040a995d50fd6388c779827f079108fe0d583f508321e6c6658d051af22edc4b9841105d614ac09787eb1bda0a5cafb85a507b908360c982fb0f3645341588355165a4d3c10682970e4a2a545c8823f0f1230a21aac79b0562064c17d8435088a0834210823f8f364d3c9dd865f041a247c8a68419049e0fd43038513060e4cd494e8f7d08921ccc501835502620b6cb0c823f18d6039c55144218f36181c21044458f362e841ec8b51172a283488586cf086f4eccaa087c4886b0ac46658bb70f3608340c982fb123e181c21085131efa07b416d8c6901ce2a82210d14d0f12165a158c79b03260bec1588b2d269e4eec1068a9501ce306436d83770e025cbca1742b18f364534130819307ca10149a793bb041a197c14b879b0562321465a82f3956a1be417942b1835610641f4842115fa33dc073814d11fa25cc070841104de3704795891506ee16941584421ab66038c56180e7065e4cbc67685a30fde1b6c3df971d0ce510165d0837516ad0f966f68ccb1a0a2edc1378b37269e4eec6eb95430cbe1b6c4d643dd940e0cbc56043d98832093c1fa85e7028e1e2437086db0e461d1c33982bf22750b7e1a78448841b0e74b1a419383260b644e686070a9203d4070955d04f5064e4e6841917260834532827b07ba152416f82970326260216fc5f30f36453430082df13821e520c9c085071617cc0a681930fc241fc99783d887bb09ec3cd897301c210443f7881b236e1bcc22493d30e9a0a5c0a6832186421684795420d972627342f9841905f61e6c303827b07e658d409782db073a08345f582df03da3df4207851321c226ec1eccded2d4237c21e0ce232bed0c5e1bd8316869b580cac34083904a21b403f834d0aca15a431081930a42020c83542f385e6168c19743b9878a245a1d5c3e318f106ee8e5936703750e9e37086db0cd10e864888a6c86eb2edcad98b5086d3365c3cd887b2b662dc4a408ca083ab445c9ae807103a90d962f784d086c72cb44d08b5686c304d4578811b15f10d6eb0d86fd0d290d4e207840b1aa90d0e69b88f31a450cc65c18b7b065b243c37c85a305e50c9643d8ba0823f0e6408f421d8056087218ec5f107410c6e3cf87f285e717e446042cd8306207a159c3f30b390a3e36292a884e70fcc222424f87a224aa126c183051d03be0d780ee844f287c01041fb830607ea105c2fb0415044e0898720818b03141394135830604d2073c4c701cd0736270855482b31e8c38a413187b20da207cc4a5110902763d28748809f129472440078f462c4a000c04f0002001ca058b50809f0004003940b176e013c1948001000e502c5dd80070002502c3d3809d01f22eda04ec6070a26027207cc001000e013c01987a728162d9c5d095b316ae1e240e68b752ba61f3a027c001000e502c0984007800e32ec0ac804f0be617340038033199a03e46474159800205440038b50809f013c5ea8007800e) (ReplayFast.packedGroup 6 0x89c87e8cfb03c230a2113c1470282003c073801b0c8e2f6c1f58b570bde174400381e11871051e05c8141001e039c00d864702be367c87e8b848283039c58c800f0036191c0a08147044e341c1198bba844f0f8c05c9729107e218c8f18dfd21fa2eea105d09d07fa09120a3c141187a2eec0a385cf0b9a376c4998dfc828f02e450c4141801e36c208dc0e511bd03a6a658da112662892073c27b0172000455a8afd129a2c5200cc0b900660504647400f801e0b6400c80b90066000407480e7090a21c409a8a6e81cf03a405c80330032046c12681fd01ce051c647894d16bd046e05c800100662b545538ad1129a2b32074c0b90066006408d80e90a560a5c105824d04861844447907f17de25dc9978d0a8417006405c803300022b4a074c019044e03a405c80330415089e00c80b904a103a605c80e8823702e40198607023602e400c803301ce051c105cc8f06520b420a3c0b900662d92073c0b900662da200cc00f00320a3c073408381721844447886d0bde0dfc0a795f50105039e00c80b901ce09340fe800f05b2051a0fed2a90bd20d2c902414797762edc0a385f11741039e11380190172000410582b7056629f200cc2fb0172006412680e7044e0064127825503fa174405c800f0be60ca430788950fa632d4071863d04c9095600c8c3d1be2038c00780b9172e0952132c2db1889095616d8c7e849f093c00c8255056e30e430081ad017209342f98e0d0ba21f5c3078ded1bf2223c0718205225e230c20784bb0a121dd46bc42558172184461c814d001e224c03f82db133631f2127cbb7165a17cc5dd8147ad422d4200cc00f05b2051c3d38019269e4eec32f852b001e0fcc0d684190172181c000824f0dda0c1c90a9679026258bc8ce8cd6849f051c00c852b052e0bec12180b90002003c3d38a950172000457e8ab505622b7a121c7a727761b6c9a7865f001e0fcc0d687890ce61d1c15f89d2828f051c113c2d9001d051e0a380b900020c4c10582b6828f006483c80b900022c5413d81470be60a8a105c0b900022c5458c85ef028f02e400096a11569046e3d394f701cf1e9c00780b929020f6400093d505b60eba06fc5ef01af02e4307401994fa003c05c82d90001003e00c81cb001d00b605c803300022a9c5658b371509006606b87a70832093c1fa82fb0032003e06f80d70172093400780f50f4e0fd40a386db0d82179c39186012902060c07393d514b63c3c678943b05c2121c22d853110923e1c11c826704aa09947dd94790cda3f747cd8e91005a435c422889d25ca45d206fc0d70f4e02e430380df02364e34369851300022204792411b81ae1e9c05c86070a2603d47928b5701c2039459240198032522c34593d5240a4aa4121835f2c26006c8909589244e1dea06fc0d70f4e02e4a40800104f1035e05c811b049a106406f86050996082c4dc80d6841702e408d80df0396082c3eb85d10832093430284cb1d2a223c44a88c30fa622e430281af176e2d5c5d38ba10bc203740e4845b1711082e20c80b90236093406f860509962eea0e4c0b90df21f0418e870b016e12ec36095750b91037e0e484ef0236060c1058d490ba2281c5f7407d817201f406f89e68393089c00d82b70bde02e408d824d0c0e0a2c2e883eb1206072474a80cd059a223c4618e5b0d820b7c6148be11332308ca9686f9128d0b7e2e896a3065e33da145c0b90c22223c83f8c3d12e6341a113c28b059a089c4a6832918450b362e880b905be3412145cc3d163a341a113cbd52d4632120e4c5d101720d8a08dc28b0236072c30281c90172006c15b85ef059a41e42ac822706c218244489085162a516c58c42cd94fa0a2e08d81cb05f622d40e44245a40a055c3028e27255206bc55f95ab07be12d449181e68237046c561811b059a09142e8828a859b046c58c428b8172465c5494245952a0a2c57e411b839202e400d82b70bde0914a0582cd09de33ec08d8d06859b502c83c8dc905ba02e400d82b70bde0b3417991970c1e225445c8c29178630640af86cb17de1c3c1d1812b0f424f4434b960f153d0bce05c82dfa32e30e2166d40b20f2372405c9197187909165ab82cd0ba202e40e4801b056e17bc3079197111e22545958b25102e22e407286f928221c3415a824505ba2c6a166cb59177202e4597832d174509ee05c8001163107260e4860501720004303827b0566252213dc0b900020e820e4c2a3059a02e400081c90ba209ea166c0b900022b045628965157909e605c8278854702e400087dc84f702e4000890f15f909e6440886083932c5c55b412f941203940708c24817309ec05c812f0f36181c621953b0f2502e6303812f188602e4166802703922dc42e782a30f46102c648832304f235e4665867113710a8e09781c90c0e310c3cd80b9059a009c13d93bb0256070413c82a305bd09e6303812f188602e4166879b269e1cd49dd81ad16e20fec13e8b3717b20c1c94e84ef04f2586c6df967884f704bc64841c9825e02e416680270c0e310c0e487a30816324409581c1016e09ea0e4c607025e310c05c82cd07f61e6c2f3877d0e6a00dca408027192204ac0e080b70e4e13bc320882b0906191cb3c874d0392355216fc12f19410b366a287a31a310a462e785cd1a49094eac38d34826304c434f412f883204bc3cd93dd004d))))) (q (q (q (ReplayFast.packedGroup 6 0x1c942e68819280e37440c384fd282103b603e840b21b602dc129408380fa2d9c05c813500fa2b4c03e885717de1004076820d016e035c2059587010503b642b80d700fa0a445f7807d01725a7469a40e782e6051a06bc00f00fa3462041c07d1a6900b603e8083005a13bc0e586131871020e03e84ef0172020c308402d80fa003c01681fb1a31020e3f48972805b00b403e84ef0396003c05c808306622c8a041c07d001e346405c9079006500b603e84ef0396003c01680ed01ce36c4007807d0396035c0748083181201f4b5184ee81db02e45918add16f1039e03e81cb044e01f40e5816281af02e409a94cb1512465c55d40838172301c8cb8ce280fb039c09680e700fa0e240af407d8172039c09a80d7080206b40c182fb001e36bc03e80ef0c0a217c6cb864711f2184444788951126230c43687d3117201fc07f8ce5018635543e4814f19d607041a780b729e250743a680830a0215a2061d13310ca030c07580ed06ad03be05c800f1812436c05b8611001e072203ec00f0172039c09a80d71b5e03bc65083e903060bec6cf86110232224444a889310421f4c45c807f023601f467281211aaa1f2417586bd0616053c3928da71cc20e9c21441218c0a003c0738119017204d406b8daf0c22224c03f819518c6225445c840101ba39843928b910282369a06ec6c10dc21b6c38586f30c6501f600780e7017236bc0778ca10c2222546cf8119112601fc0ca88b9111e205c2e6807d1b2e039437c8a4301ba0ad4206870d0d92086a08dcc0921b602dc09340ef8172039c83c813481cf02e4090820b02422edc06b811b02b2039c3028121026e1b9c1ff8a4f217a1ccc39282fb017229f45d0880716ae03bca68848303ce53c431984e905ae1d340e28b7501b62cfc1a48773047a31ba09bc12103c1039e09080b90416003c5c283e301ce191c50680b901be226c4209729026d056600780b902422e141058bb7137217bc1f18a2d0172037c0ac889b108204de2188387148e2d5a090c137023702e408d8121041626e42f783e3017228da090c1e10237046c06b80b9044e048483c8001152a436c20580b71609048606b811b044e02e40908dd71872173c0ee412181ae046c11381b50802090c2e78af7183204841064243801e039c32385ef07c602e406f91c902b2226c5f0884108620e1c16b8bc2844f100400780b915d63024000820d0be624cc05b8d8d294a072644a87d3024d046e05c811b0392006c105c00114f90726007811b170a0f8c51686470bde082c5db411b8392035c00780b902360f8c11389b90485089e05c82270487000454a82d3160d089e2f780b9217a1f9ca9e8725022e5a2461489992105046e00780b91812367c08d85cd0fce283a105c24316590776b4e8dec8393003c073864713be037c447889b1082058c1f189df017210bc8e483c3078a30646148917184506d605c8001156a2a5464c8af682c7277c00780e70c8e037c44780b91b1a30246cf81ab1b2e0ee4a1040ff8bc6181c3e086f9039202dc18e845b038212ec27840c3816e030c4c280fe828f1d6c4db414187d202e43088895117222444108425035e05cc750875b0a9a0b3c9fe80db0de60ba41bc941d0e160a04184413790ae035a092c39f06e2268c0b1940e8237003c05c80011512436c05b87872839039e05c83130036000206bc2fb01ce050410583eb01721f5c06b811b024a17440078607044215f409b8d6f11d6377209bc0b9026a04dc17d83eb0fae049430285d1035a060c303912f0986160447484e901da051c392876b077a236454c8d68826f0bec1f580b90fae04940d6813719f644ac41f8863036a377209bc4250c0a02e449f8134824b18142e880b9026a17a40d68183001e367c286912f1b2e1f2426181b503ba2244449908500fe1dac392858121da360408b92588237035c05c80e704161f5c2e8814105f6003c3238e95111e2254449889b118621b43e988b900fe210465b800f030602e409a86051b3e046c1138ceb024a04dc3e4845510c9089e00786470bde54f415c8ca08237003c67286470bde181405c81350bd206b46cb811b1b02116c0e48dae81af039c10583eb0172035c11385d1001e181c2be9075049a19e45fd424d817224ec122d69d1ad1089e2e880b9001e181c6048d97040a15f41a940d781ce082c113838904c2035c05c9658844f17440078da718120cbc6cb420b81ce003c6d88389001e36c40afc0b92cb5051e29181dd0fed02f620580bc8283039c096c1e1071226345db40e781ce051c096814107d6174417d80b9137217bc0af8b0704160a54302949f001e2bac303953d024a089c5618221088e584c3ff42278812001c58a420b801e2bac2e880b9152a5a7457e414794fa04b605c800f01ce006c323814107d6057c0a3820b0466089c122812d1b8e4b8c614412d81ce05041f580b9001e006c323815f028e082c11382450ba2181c09687ad01be224444d8513210a21047a5876b060610c2122c2330bde17444998c291bf2090e2058006844f02e4007801b0c8e057c2f78d9f1266363449c8dae8417078405c81410ba22e840da969d11362cb44208967251a2dd206bc5d101ad07860078b84828f039c17d81e10c0a109410581470282003c073801b0c8e2d5c2048f9483c3051c05c8141001e039c00d864702be) (ReplayFast.packedGroup 6 0x4d7c21980af0252034c26f8fe0805b41dc83c802d016e36144458d90822b02cc013937f022a0f8c61e85f72106038c6f841158166009c6d840b3800202cc6a040bb800235b46bc93a90d9a1a72059c00102421d8c059940b0e8a1ee400c83f305b6046c5f58115017a02ec08f81ed087a58947fe4121800202cc2bd800e8237006416c80b2822b0064059811500021d8c1f9935b05b60b645f5839d082a502c2ae81ad0f721d1408d85e92c024a5c08e894f108626bc0cc87830f0a04c40328a63023f000463d411b800202f43b186b30dde58348014115801e02cc07fc39d27a903be36a80bf11da4ee205ec001198d02ce00080bd016503a63d6801a8167000400c80b3046604546d6822118864a34902874d1aee05241da896681cf000461a40b3806e000461a800107c602ec3cd85f729a637a200cc01901ce4fd466880e7099e039c2ae80b301ce4fd400c80271a9203bc074840927ea41dc05b8bef0bee4d5a077d3f51a3103a607480ed8f3e3512074c3e701d22f1c5f685a717d103a62fb914e81cf006406fc0d701bb00040f940d780023502066d27503b200ce1e595208033157400c80b300023404000803307d61d8c3af801905f64a3405d80c30f3607f41f9940b0e8a1ee406685af198a1bbc8ac8e67119e4d0c9b740cd800202ec3cd8d791abe25f46b24033803200cc2ae80b3a40a055c21292a90bbe17fc0d693ab2a12500405985c9278e248c29740c380021fc2019c0190002215c70540198186163406b80330186006461c8bdb17c230a43cf851b216e03342c88c0e819b30a49d488d71022235443a85d50e5a25ec29b811705fe11448c589cb183203345ea40d78186163401985f700321d8c17d874501ae1e7c6828df901c21cb434940d788160fac8a7842f2e0233ea061c0190066000421380bd8ec614f205cc0e10d25024600080e301c233ca041c0011a0100ce04184cf1812020c2678033010600641718d9f1b5e00b62ea851b20ee02dc83c875f1b1a1b2c0164083800230d40008d01000202ec3cd80190106502c6d490fd0121020e04180188123327c2d38d928107000420880e10bee06ac05d879b07d61d8c3af82fb0aba06b46d58e071bee1ee41f985d52752106446788d511b641fc40b88232a32073c6ba8149073a0efc419826d04de0f7c66382f520f20b740418dd318f6045c84390d104920c32041d40b2d5206a4060809080fb174c9d940198032020c6834019810630f400c83e3010601f405e85f7229e536c0a2879b0fde206c0708d7b0bfa107c3cb86f3236e4d5487c8ccc80fb000403e8c368107006404180b900020f8c5ee85f701761e6c84180e319e5020e04180b985f6009e3d280268107000400c8c3507c601f62fb800101761e6c8a74037800236aa019d0fd05c500b61528d9680330064019907907e600b420c818e806736c400c8001120e36aa013d0db276e4d3c9dd865f0bd606b42fe93f1285e4c643a3849d0e32074c225401b800202ea00cc0190036009c016c4cf001d009e9c68026803736c49db801b11ee4fc200dc00101ea17d46028d8919c236746d485130356038c25e851b0ba6054446540198032006c17d802700021bbca0584cf198a375461b8d0319921d143dc80e1017e3bbc8cf8f26804f1e9c458401b85c600660008019271a133c6f540198002364c4d88d98801f0004705400787163dda000c02d000202e401984232a9a009c03e800f003609c41fb8607006e001c0d7951d0031001e01b8007005a000405c803308465534013807d001e26e42f7808301ae41e40618a610c1d035e2f780b9018652945b680de818702e4447889b20fe2104218919b03c604ca041c0b9000200b416b8032806f001c0168001017200cc211954d004e01f44dc808304660b5c01b80d7018500de13883f7084606bca8e82d70c0a55342f386e7006e5344519836713661ffa06bc89b108202e45ba9493167d020e05c8001000e00b430880b90066003c01382d70846553403e89b90bde09c406b86e7217a00dca68859514661cd4241808301b608b44d440d7817200cc4dc888f113641fc42080d7170257b206bc89b1082223c83f80b92bda035c2e7957d1ab5035e05c82448187283406f4083911e226c83f884129b257b200cc7ad04421dbc06c4007800200b405c8033000e009c11981e0800f003c05c8001004e00cc01684232a9a01f400380e90032302405c8033051226e200cc0b903d5001e00c802d000202e401984232a9a009c03e800f1372001c42a8c090bde02e41494007817200040198027001e006401684232a9a01f44dc80070bde02e4a528b7880fb0fdc1cc8223023e0bbc96189af0401006600080b9006600b40d688d1001e41e44dc89e101be001e447907f04ba3022000c07d1a8a020c003800100fa00646a440078002035c016807d137217bc0039079017204d40618233142623cc56540c397ce23cc5f84007937241e406b840b0bde030c2e883e7000d030e06b840b0bde000403e80b91a5e173c102834280030004041c07d16cd000603e8d45001e00b404187e70172000406b807d01da2fbc69a80c30c8e217c69e85cd1166039c3e440c380fa02e40008d350be21814200800f15a6323c308888f1122225444d898d10da21cc3e988b910821f2474980dd01860f0c1e280771a7a)) (q (ReplayFast.packedGroup 6 0x5c32087c1ad093e02c491a4011852e005c0b79205105e105cad482d9002205bc14b8017082e0fcc70f888d252a21fc0ec4011821e4a548c885b5252e0a5c00b816f105e00420e5c43d003505be0b79204821f115415e810e82df05bc95441c9827e020c8d28140838f3e94745818b1e7105be0b78635052e005c31f85968023181420b919100220762087c41707e606b40e381d9021e0f7a0e3c41707e616d40d8929681bf037c0af80dd005300a402c40df806e0e2406f4021895e01042354001800200820e2c0010f71070600086d0837b0004b6541bb800233120dac0011ba906ae0008bb4834b00046e941998002357a0cbc0011b8906560008d28831f00045674175800234e20b9c0011a29058e0008d4282c3000453c415f80022c420adc001189d05660008c5e82af00045a7415180022d8a0a3c001167505160008bb082830004703413f800237a209bc3830296102c07081c6826b1e6c00e8c4281db34640768d48826731fc63e879f18c504c6075878a825b126c85c41298bfa08c430f412797761e7c5db41258bbe429408941219eae5abc7de408d917a4812030c423268101660008bb280873a047bb8f8904d6010c7ce82391f42129c894812080871a0402c802b0472122c0218efd024a4c0c422884b113a457c3e68219241a22fc04682ab067215740c180612a96495c7a84125898e3e8425885108087122c32a80590056049c22b9161098e04943e387f5011a03ec8ae81f703063b5413e81192cae3cbc021927c824b1a0402c8124824f1a0402c8845024b22748af821901ca11da090cf771f4a193c0ef93091daa57ac0fa87f502423ea432d86a523b21a147d3803f0d621c4c3d84121a6123b540fa87f9115e193ca29909b0a9e131c34191af1f4e1d8c36c411b8bbe4d62019c017052e50ac0199424822b0a1c4b04113802e0a5c2c3802881df17e428f40ad881610bc41b883920fe4214abe82831be100a600d80290f5a068c9f7402980361eb407793ef023a02b422090db00fa005c14b92e70226398401490cd2e1218043438689253a00140ad91730191044e05680ef276e50bc01440ef802e162414b40ad803602b43d640d382ce28ea056d3ef034a4fbc0698197023a501403e90db080217ac00b8297035a0b9c0478025015e02b4b7182e3084605844f140d3a7de047403e801701a60a5a074c979023d034e48f8401035a1804173826b05c6446c160821f058a1e6205cc4e5264902ce0008db680fb005c14b85870002006400b8297281614ac3a287b905ba162400096cb0d5a3f6200cc01900df005c2c38296803303a400d803700321f9c00b8297035a180428993b7063201f473086e300dd01f6000846d035a0ff445b801b046609c43b8871b0e8e110416b8667055202dc2c496cb2bce00046138c1511c63032037c669000a120c86d8529018205d200cc00107fa005c14b81bd00321ee43a29709010602e407340198032009e3cd801a8033000401b90db016e005c14b9709195200649458bdc8033000401b8017052e5c2486d80b7004e51642188019107a249c60f4027a1b6005c14b875b083e0494172401981c242d200bc01727ea037200bc0b3099e01f40698027003201bc00b8bef0bee35246a2813f1a69009e01380b281a7005c68c407d81a601f400b80b3004e1bbc4aa85111f99034e0599077016e43f400c88ff00fa005c0138d1917de17dc20580d301de55f407187eb1a6221746958d3b099a347a077cd331156348a069cd372c3a2fc2051c4bd063501f62c880b2805b17544d340178166133c00b879b0166177c00c855d035a17f42119341003a187c2c685910dfe1bf401685112a2a41e4b00820f09921a9426c84c3231604740d181a5004a084c173402d803202cc03e87450bbe15740d685fd02fe007430f85910eaa144424190792c0200b435681bb0146462c9af811d034a0f349e389af0d1a1722051c4e7089900b6b0085fd0bbe06b46f3839f0236172426c84c326be00b4012407d883606b420093b727de50149a793bb023a197c3a382f7227609dc01291fd135d005e05984cf0166163405985fd004e005c2ef801900fa028c06981131ade30a41bd823300de32ec0778dc682274ea446d8841022608cc0378967192e3584a9f8d688227259c5fd40d387d617dc06981e91add034e2fb81ab07d61d7c0d6851b0baa4ea446788db1062210425d85c90226111c4b081e9192d028e0598017004e01f400c8d9f2752233c1318c09046601bc6508d8d2a7e365a03ec0191b620f8c6bd8dfd1c1a0dec203842b107221740a28c3d046601bc6668ddb1be202fc367807c805b0f344d7401781661634016811501664dfc0518c39002e37e2051c0b3022a00b4013874502424dfc093812918521cb4173937f1852175436685fd0032106c2ef855d035a087c1cf811b0b92034c1e683cf135e446416a86f3014504a636685f7081634c48c480e30baa3772093cbd51976005e205872d002d04862fe80190836177c2ae81ad07fa09c418f907720f2030489d8015045202dc29785c909764c7c262800505ae0b543138359053601945e0897918fa0c6c635402d81661634059937f181217dc0d58daf022a1d7c2fe85df003215740d68d9f005a146c2ea93a9119e20c425d85c905ce046e6f3821f073e554429740d38bbe) (q (ReplayFast.packedGroup 6 0x3ce05780f2847f3f2c1048fb0846308c411f42419e020814782423f9d063a241008e848227037408940d180c2034400e423d9f6e3f141008fd8846b077c7de42338a220772118c2311f66080c7df4231840a08247d7422d9db2081476e40f389b21312036c0f501e601b4b4d4227855a0d144634223801211aa110d2dd25460a9c872421b8f4a5202059c0b30e1d084e1f8935a841f1b843338778841b334c3cb420b83be3c02059c6990165082624780b2811302240594205891a02ca101c48b0165080624480b2832717e40c940c38022030a001c4ab000507f62eb868e8373060c48d413182624e4202dc05b037107ee13494748043196c01041f58f3e0a120f9c38d07120e0c62541758efe05d454e41ed8bbe462c01e88dc827b005409e41418c8e0c3c15b404d8a1616ac283400f9b5e003c70683e70706103c11a8dec801f003c1fd8daf02821e940f6400f9b5e35140f9804d001e3412026c14100c21d340268dec83e71e940a041ed828221bc09b8d0483d7271432393e1056d000e000858d0005021e04380b2833302cc48d83b3014a06620bcc0672b5e474c0bc41e9a85e44520f3c5270ab50176059805d1f75078e330916c83bf11c40594161810a047a0abc15702c21da4575415782ae2a8a045c08b0165077625c872b0165071e2b485a90acd06de95a8006834b0aac04841778a8216da0b8c409173a52bc4cf412585ca23fc17340bb8e063f2a059c0b3017605dc6c040bb824a02cc05d879b0f4a36e46dd81711b6622aca648409194a2e2447f8ce6817704940d281711b7206dc05d41a5824a06946dd81b7aa762e220d2cdb3024a036437983e71b721e7c41641259712049460780b3099e06946c04125981e36d42fc80e3036e360409281c71b7504960928aef181e36d40db8d812afa41fc41b840b01661e94a408ca506de526469088a72d6904960db80b3024a2e220e3cd311b7106de0598177899e2e220b9c56d0b3105c66dc80b31b6a05c43d28dbb02e6339c2d38ca520f22e220b9c2ab1b7202cc0b8861d1b6a10940d785fd03964aa490282c305963e3c0028fcf0cf615e437a817305ae31943569531148224a423a876082e702cc3d489131f7a36e43d28dbb140a329417386cd04722e247e69349017a5b3c4048d21036e3f420b8cc2d2916036434580b32a022c0c90c86bb02e205dc5c4415b870a34220acc159071a0e2c0b9415982b20e240ad41a59712071c0598427024a069400041c79b6602cc2058db911562e244288dba834b35640d282090bf236d20d2c1a519ce02cc6dc80bb0846227a0d2cd59016603840f2879b026d05f69899668823b17f41fb8425039648140e3882f02fa5534a844019a7ea006200fc5ff035e1774b4d801f279a1eac30f81a509ae04720edc57f08cd06f621193b08257016419d801120f201f400b812b27a20e8c16c829701824bac4e78589004a06a404780650d5a144c0de80911e3903f63c19373090503b62ef918b0866155c03281da81072d9c04184cf0389020e4fa808303ba2742041c0ed13ea35146a48d3d0baa07142ff81df15a62d9c07e8d2d20f2323c04186cd1a1e50c420e88ef03b205240f140fd838a2d9c4fa8d451a92079c64788ff01fa33420f3c0ed13ea53246a441e38a3617543af85612bf20f0c46788d710da22e469a85f51032158c27d870a83c3176c92541df83be00445b341df82262d9a0eecd4907ce03b405641cf9a8a38343968df88397481403692a88123024407341c7883a53140ec816913b506ee0dd8c7e83831d2c5dd41bb98ea1cb462841b98cf649820daced301f639fa0d5c119174d010e0218f9e834b18642b74199a04640942458ea6832f1e7c6ed4195894649ba0abc15718c5063e1fb86d6830b080c75341758efe471c56441639eb63a2c0c28f3882c30e341c28d5482af0e341c18c5882a330e43cf8c3c828f476c923844a828b16e494d411d8bfe20d44348510821717f41ea827104ea28549a040d78f524532069ce130a7d02f61fc935f02364aa433a920481771e7c6dd40838d9a0fb42038383274101de26992450fc901362fc8876801f052c11f810b106e16b498e400780ee020c16c816f028e02f4003801b0f360374007804d1a8a063c36681512816005c0ab82b711ae22e4af4858903810136003800f0396037402681ed1eee0df416c811d00b2057c00d879b2816034c06b80ba823b06ec3778f8081af02dc05f90e12d5206d40ca81970332045c35440d3803610ec00b888d0bd20adc94b811d1086034a003c1cb009a0b6406e80d7028a001a0abcd4502c625ac0ba414782de047a0a2c0bd03da035a03bc7a7003501360e582d901ba006c21d8beb009a051403b86cd02ad01de05e93c526da1b3c0d580770349013600d82d901ba4f1421d936725ae071c5f592d726c64f140268241028d01369e28e4717d64b5c9b39671057601340d4816082df05bc16d808282e3176c2fe8419035e52b49d595ab2496013c27b416f85b6133c5ab410f8d8216ec1e887811c32386c92a8e1c8023105c00886031c4e529c1f9816f021e0b74633410f882e0044a18860303b2073ca8983f302de05c40dc816b294e09cc713932b0c7e06b4ad582f10a261aac18a8f7d05ba043c123811e839f0b640b741c7887a071a0b7c0110c7e09cc28281bb0dde) (ReplayFast.packedGroup 6 0x1ab400d86a480a33ed47eb82011f81010e07089d08037096400d403984aa3ec200dc01b0cba010c7be82670cb6195c32c86a30c4a08e40289029207e418480a803926021fd444e805709020cdc75e8f1f2442016c3c18fe280af010c32b80510cb61a8c134825c80a3006c02182670cba196c32c86a300ae2c0c3c182ab00a2018c02f823e80c7408c81282690419017e11c8269043a090c3fa833f0cfe2932028c05716060aac00d87830cba010c7be82670cb6196435186250c8608e42409677222a4c140f3855d00a2025c02f8803100a448c44481f700c640b47b3902f0cfe1c4c1a28750812f401480c8e9f1eca406c0c48341071d017e10a82190cfe40bc19e8f7080af19740218f7d04ce196c32c86a30c4a190c11c805709020cdcb3b930503ce157402f809700b63c6479096e51ded025e8029019202e3d948ed901b0cee0d0404b405b80b63afc815922123b6419202fc803224607dc031902d200a40ac78c8f670d620abc02f91db205d018e1808fd080af1974133865b0cb21a8c11c80571006448c134821c80af099c32d86a3047209a403180570421018e1308e9e80af018c75b904f00ae488433d925d04864bc419c80f31ed9018e03188a3241a461c19c82432a2a15e473c82031ed503ce2bc95148037006c12c82390d46099c02180f30cb6098c129827504d2094c35191db04a617f432b86592562010c133865d0cb61a8c3138239043a092412e87f50eca22740da8b032a021c1c3cb80f5025e5454b2e8f190b0e1f2213ad1db047f09841348e9e843b3df40f38249260208468119025041b080c75341b5855608e49a491db1f7903ce32e8f7d0cb619643219045203a41a401c81f70fea227412980f316060aac9a491db20a903ce00e80d920ce03d402d8f248087196c32b86590d46145428885db0086084410692b114ae08fc12c821d2cee03cc78b8f151cde1d940438587163103ce3138e31036a03cc987421d843a3e2a11fc2591f350836351820c8423295c35182110c4a0cdc0218259043b39fc1018f8c8423010c32d82591f15010e3518043041b187428a404394ae010a0f5c19d12124bd2021c0430d46145412985110bb65b348ed82630cae1964958865d0cb6190c10681eb2a2a0ce43838b0305564ac411f821104ea080c7bd821d1f8909d67bc8fb7043b0c0410e42119d223a3413a8e84841b14548ed8587229a15e41088e91041a2572108c6b9010e39dc19e826e80871a8c28a821104a6476c133865d14ae010a13ac1df0eca37c2139cbfb1af635546b481a11af109be6bd8d550f3e35e2132cd9f1bfa1e7c6fc426389a60b6c58142278cfe1c4c113425d84ba40fa130d00f0406404212ed04d04063af212ace8704063ef2129c44b00c22c0a128d0231d4e0824813420f8dc2118410787391c9a19aa0afc15f1955093e9be924726ba432a124d0511d82080c820423f9d163ed41018fc084373a447dd820d84063f220f8c79f1be1079e7be966d00723ac20e3c38116e905de1028e8682bf17b46664153aade3b9a09dc20d0f2904b611f8e8682433e7c7ce82011f4504760ef81c681a314547d0407580ea1f6c1a340ab81a200040af85db0c0a10942c5811d12c61abc48c8461028202ac27984f70c3a30b446440aba40a4aa430284251c4e176c0d786750156547c0f3802502ee0324065861d080504760af80012552047430e80d90596054a08ec15f02821814000858b12264aa490280d10bb606bc08e81dd08c615042e484c3025a147208ec00102be162c4898ba508c603f67de8fb104023f2a068c1af0c0a00040af85db01a2172429385250afe10942c5854b0a8a150471392052552244c1e380fd0c3a522c06c815306be120c600845481fb4a4410d92a281a300040af85db084a170c261813b01a2118439f864d0ab50346000815f0afe04ec08e84c10dd6176c26192c1084a18142c58919017a033c5d281af240a04c4328814901a22a44719861f01fa07c47e58205024103462a783b701a104ee26084c30b8615fc2ed84630276156c39f87372582120c4ac86fa8437258c2ab81dc82831b0c0af404d82be050457e804d0f52057a0f0c17b105e105c2ff9508809b006c02680010a1e0782026c04d0f52166a026c14903be086c124802703be1b1c0264249a6ba3f2210dc01b295a036c026c4d30fca1bcc3a6804d284e071a105c4c11289054e2fe85db035e109406c948b0d1655e42e4871d0ada552c90c852f0a824eac27b414384e2106c4688142821700042ed85fd0c3e143c000821b02160b6435c810b0002176c2fe806123b6082c30f8fc91caa09240a0817b03be054c7b142498ada5b8c26a82508217082c000821b01ea2204124810b09a5092635c8f0e82174cc408585fd0bb610643f283f123f610fc16e868b0af2481c1ae83af14b20922105c5fd0002176c30f914d0e0e05fc2cc8755041638cc230848328ca2204712420b82fe1d5400085fd0e0e453492381410436094c241820b07e20bf4123420b910203d4105824e84a717f4383914d248e2c0c128c2d7048d093e5468aff15c62bec2fb8d30848f0294123424d89aa151a124c0f50b3e476ca36807928e1054e56d81531519056e0ba815b18a60dfc626415ba38e056a123c6ad046109166cb80e31811005e00b82968487410c82982031d85)))) (q (q (ReplayFast.packedGroup 6 0x15d47f1856b037a157434b8e4709d639ac88280311d4608bc1568803224607dc17d82271d9248040f441059c8e24341488ebc80ab3ed40438e47054e0a44111824f0aba06c42ba857726263f8c7b78f7d2cda441402a864b049640541a282ad1006201489187df03ee48c40aa82fb1e9204144c5424f9c8e0a9c14882232166405482d96af23b6491c78f8f6f1fc6417c15783451586093c56f422382ea069410e91170c4a088a153c001034a05d4450429181de06dc26a82910b9215ac88b847d002a545a152c4ad12d90a8e1028e74852b27ec6cb4293876627b41d8429182ce06dc717428b85163cda147cf0104023c12145cf3304023cc2101c20320ae40ec1048eb8850f1714143428984c20184998415182a23022101c2030402081475a42878a86428a101cec704064122134c26901f907fe342824880fb050c03e40cf822a332a01ac03517e901ae020806b09320282057c0cf01aa02bc13e401b83fe006c13541b38d0e015a046c0df036642fa013c08d004d05860b0802680bf017c01340e181c2009a142d1eb004d025e04b802685074ac4013406380c6009a019c033004d0336066802685035ac4013406f80de009a110c221004d07860f0802680db01b4013410b8216009a001c003004d07b60f6802682f305e4013427fa1ca009a13ed2a3004d076e0ed802681db03b4013401f803e009a0a3c147004d035e06b802684f724bc0134145828a009a13cc89f004d01de03b8026817b02f40134137826e009a08dc11b004d04c60988026825304a4013406180c2009a13bc391004d09d641a802684e323fc013426392ba009a130c44b004d0976426802684ab21bc013409d813a009a129c907004d007600e802684931f940134243ad36009a11fd683004d08ce990802682ff05fc013421da8c2009a10cd3f1004d08569e680268423492c013420da6be009a0f9d361004d07be1a8802683cf462c01341c9a3f6009a0e2d1bf004d07061878026837f43bc01341bd8bf6009a0dcc617004d06de30a8026836315fc01341a58b1a009a0ccc58b004d05d62c3802682db161401341678bb2009a0a9c591004d050e2fe8026827f1e9401341358bfe009a095c7ab004d04963d480268213143c01340ff8c3e009a079c61d004d03be30c802681d3177c01340e78bba009a06fc5db004d031e01387070d6a1c7a060c1bd004d01f6211815a80e30704041404983721b72015c0270bbe0ff4219802700920ff4138802b083606c4331402b85ae01241fe802b035a488c31893472235012683c802700fa031c4e182d905ae00ac11480df075201a4000858b023d00ae01383fd0bbe01240df807d20f2000407380c100e20b6413e82ab0f920eb474080870b1612c416b829b0055012601382d700fa0124356858b018e270c01383fd04e2177c21181bf0362268a024c02705b201f403882d701be0ea407383fd0bbe01242c58ed704a1012601382d900fa01c416b80df0752039c06083fd04e209f4155802b132a0a7414d84f32d02054c4e18e090092375c01291a7059206c2015c74512f206ec7fe8ead206a402c0158e6309f1039e013807d07fa177c16b80a50b1626f421940df81e605d2063c02707fa4e4a060c0c1004d01c6013807101830ff44374071804e0ff42ef8071086501e683b802680e30b5c0138071018e41da038d079004e01f400083fd11fe177c0df80c100e227bc08491a302da261c013858b0aa21ab41194071804e0b6403e83b3035a106c1fe85df06e60db417a81430d5601c434f8079014a1e0c3c691c080f3009c03c858b23b501c601383fd0bbe06fc14d82d9037201f41d988ff185e0b2c03881350afe191c06f858b0c3a15440cc40df83de3da40a68bc281870fbc19a409188460d6a02cc653185100de0438102804f009c06180e6804f01640e18027000f133c0088007006e2e7c28982d901223c0a01bc513036e00dc16d8904800f004487080b7099e001c073841101d100de0d28006804f037c013803701ce03bc09f40e9ab0e04fa046c08d25510376043949081a34d6c94386a68053161c28a80dd0b0e160c01480e903460344b7d802901a23f4407f81c480530e641ce802881d3161c06881e70b06059c092812b039203a2095c1250b0e04ac0f3858302ce07cc0e4d10503ba47cc23541258b0e04ac0f38167024a07240f9d6f704d60dcc8da857503b90726061821f01ea2c0c0e441258b0e0492074c5870b06059c1b9857503ba4c4c07441e78d5a059c1cf801b031209fc35241b58606020a0c4c6ad0036433206ec5870b0603743a280ff0051034606f80d082c35b543f282e48227056c356801b08464334089879082b7246400d86ac81d703ac43c4067a2022e2a031c06700c505660439606825f3d547ac82011ea501f69fa807c824b04ac0db40c381860162089c683269503863d49570819b17642c585510a82153cb1e40338b221634b284019803241e406640198022038408980190bbe00ca089c0e10022044a070c0e101ba02f4070411f810e3a02070c0e100220492079c1f302b5038600880e10002056407983a9023e02147408c2f255103ce000801102b20384079812f02c23a02097cc2f28464ab2079c011076503860619077019b004417340978bbe17fc0664063813e15fc70f405f8bb649ea02dc68300af) (q (ReplayFast.packedGroup 6 0x10c019801d0042054c01a807309aa02e40db80ef02ea089c0c0951b0222172201ac1a502a6010c9898035000605d4323803f0042067c00e826b12f204cc7e481df18e1010e01a803f003a054c1184035806606dc0a981128067015c0a98071007e00840cf819b003a054c0d281dd01ee00cc01a403f8042054cb57403582aa1d140da810e804300d40a986ad003a01c43cd802104ce06a201ac15302ea00fc0798147007e03cc00e8153034a000c11893130e8600c401a809d00860b0403392550eca39147bf804f01123cdc0d48133060a0e946a4404381e619943a090e7051100d601a8e90807f054c095801d833a007201acfdd040a3f22010c15302ea008407980390446482c0bb402182a639547488fd5009e098c10d82092cee3f7200ec15302ea49bc00e80f3004207ec07e402182ea054c93780030c8e00740dc80f3034e068c0d2920503060084152916d23e2078c9898f570086023c03280691efa00d401f95150f06107c08f4043a4de008400186471f9a4c4c19980410306017c0508f7d006a00fca8a8783011a04fc02180bb1f9d010e0e7880b1e1500d62af8f331f3e3efc01a8fc4803b054c03b804302ea026c06f80d1034a069c0db801d00a245b4a8a808d25be01a47fc824e80a305d43c780430dfa1a2c0c481b7034e068c0d2926f04020a2c04a805d0242000c16282bf05ce5204099823b12520a7414c911300a204ec11e87650606352204ac0df012a023c0469515025a1d72046c4911bce4f1c04640d180c2010a04dc51100ef05d40d2815300ae0a940ca929902a603f2021c00305ca05d402140718312016c1304043a40a026c14080710136069452b804304c20344a328999051d010e04d807114ae06dc0778003034e068c0d2808f012a01bc03b95152bc645b4171825f01f6188c1038797079604b407a8747051e1df411e804316ad04b6318852d09920094261851081f726fc52e83f702c501de03881b7083e01dc38340d1960645b203bc1a7011e025404d800305c6095ca32836d05ea26a428840718136065413481a5054a015e06f8017828603fa001c071024a005c0ba8003033a01dc10981648007000c092815302ea015c0a3823080af054c0ff400380e2005c0a981a5030604b407781b701a203ec02b86ad00b6000cb26920b04b218c40b784d5035256ac8bc83110b9103ee0ba801701f64a3403b40fb834a054c0968743042a01c409282b302fa1d1406880310172005c0f483d1009e06a4b5780f501f507a60d28153025a1d0c10a8071024a0acc0be874501a200c405c801702ea10fc9ad83d7009e06a492996af01f505f61f7817c81f7019c11680fb048103460a9812500e2005c0ba819d0082034403b412d834a054c0c182b903d100e601c81b3025907a600182a5054e05da0b2c1e905c104ae111817680e30e7400b817500ed005e0ba8017057a10540a981a500e204ac11f821507ea4f74a17843f034e08740bb944f046101c6155816501e605bc0d2841527ba1d1416c82bd0596068c0d392d700e2109c0c18fa91fb23cec1c98f8285970694079815302ea051c0ddc74501e608c43a1803103760b067ec8fc5040a019a0ddc7450376022403342bd8556054c0b786ac82cb059415cc0df0421059616c80d502ca054c28842b5824a30b2159c3cd297902c605882bd00d907fe0ff8056856304dc6b442038406062476540ed81da00f44a1969709d1075e09a9697013e075c00a8178855b03cc748428f851e3bfa154c0f5133239b2151c5011e310a7e778947713390a461c48d8c84ef0e245b34035868200d2111c15302ea088cb3b812c82ef3ef40bb8fca849f0054004846b08ce18a426a95c684970a7c02742019c8a38dc10082091c7a0654707422f82420174145822f0d71091e09a861a845f061c0974227985a2fda023c0470096079a0fbc03f1eae157c7de41e984ae1a9c17e41559d4e4094102902681e303a413b80f103cd03de0aa8f4680bf017cb17846681e3011c26e846b289618a407b405fac5e463407893a500bd076e0248598831f0434743415585463d1208fc2e70d420b92087d05d1f8a08147464049809206940cc80a503621ab4123812d01e6051a024c199034a012406680f3014a3a1a066c08701122a8a024c0cd009206940cc8141014a021c74340cd834a01240a0854f033202940db81db09c638cc3568031010e043a045c08700cf3a4474692551d1101262a8854f034a066405281b10c8e022c000912500920ecc1d894c3031e0354043890d1d0a39a40ef8066811705540c581b70a9e06940cc80a509c638cc3568031021e022c72a4049834a06640528001019a012408f41db833214420c5c1b70a82153c0b3917705061df4a2683d1001650342e4408b8266022c082416387a60f6c09dc143027505560d881a5033204a2086cf3503163e8202ac45d038900c67e680311d1605540b1404f81de06dc985804b0aa2139426a804f0b9218a402a810d02ea14ba0b1cfc1040a3f5a0aac0f3036e044a082c1410d710156025810d11ba594a018c03103663a2c1048fd680630154018810502aa391c148905882ab0414b3b911d001206c4b264105806206cc82340559f6a24340ed8009222a18940d884648063015475981050aee00c49858163054d00c608281b126263a6432585771cf6) (ReplayFast.packedGroup 6 0x17e37981250f6900e6156803880bb36bc61c8219017a38343298d4480af059c0cc85110421011e0a181cb048608dc0d781250f6a000c1f7805d056a038417882e123420584a73403f838a082c0df40198286109400e86f12a12009c00c885703964814a188169026200fc03a80c900be011c03584c1128a0712004c14304921d6406b81250826037c108810900ae11f40ad82fd00120f4401740738492000c06f81af04860844029857903c20424017807d001101b614a8afc80d7042404c40698212117a033c167041d0136001804c80cb049451a405f821231b202ec1252ac5016e07388f080ab09c4027cd972a7e3282024c4c7170a2cfc1f385ed11b62104a5c8001251a071c64a8b74808b2eec5d3872d02320bec3a280030a69010e0678dec80830a44696403f803a166201dc0e911b900560b68014805f135407781b7003a38cc0b985c88053000c0a040158e62007407680f3036206f400e842502b604e40e59205017a0774078816b226d002e0a3800a8027049c5c2400d835a139410681e707f209340e6400b801200742cc854f00161e6c323800d0316004c35c8151029a00540f5808a802b3d6492a8f5e802700742cc879b0c8e06dc0c586b902a20534009803109c6198489686e9018e578c1304013895207ac7ad400d803a002c3cd81288017002c7208fd5037200742cc8167001603fc004864702ee07ac020809f002600347ab8057047215442a785412a3e07dcb4b809f00d21e0c7de8f8f1e6a3c0c76d8fcf020e00bc05482af20d5003600e859902ce15042348fd51c82189c0dc936a801700742cc8009036e03cc72a8e330a21002607e801d00ae1664079800905ba08c4904825f001a57bc2a9800b002a5a2c0d68bd0801b03f411892090242015c00e814105b606dc1458187025e096c97a81eb083a5602005c0f3036e0074af7803d0aa61514b45808103e604f2004c0fd01e6017411880fd01e606dc00e8599241200a40eb800b001a002401e803b04b605e420e92cb0f2d00ee09081d9045e10748a987c8805303f4904812100ae095c32380f3003a16640f58029025e00ec000810b0d720b8c8a987890f9100ee079801d029a061c0a8828b22a604f4af74029824203cc0db801d035a530cb9787c9045e1a9c383854503a60832012c03b0052010c01281dd021208c2012c0430472012401d801d004a13942718233007e0b9c11c94b307ee0ecc8e7403f8472012401284e3042a54bc00e81090496015c11981b709aa037c01f80c307b617242b68248807f00942718215021208e40248043007600a40dd4025808600ec01f8055004a239c11c92dd132a0a341ca80d2804b00fc02a8413003a01140a0845d0076010c014845f0472012402782c3057608ac11482c50ae2130435f94710a7e13b40f980b5014e009417a8a030872063a027c03f003a050401d80430472037c02d926301ea01b409a927b009e38b48e7405b807608dc04282a880ab00fc022816d0392092201fc03f008b010c01d802902ed010e11c86ad007e08e43568109057100fe11c801d007e0ec41d982ef02120b94173841b008a4a0401d80df0b8e385c3608e0f09ea0a6c72b403f807608e402182e505ce011401f8ef91c2608e44bc88d1132900fe021823905ca0b9c022803b021200fc52f40458836042416282c3045608a451c80c513d20bb402a845d0196016c4d58024808708e4172804300760b24162814314c5010e11c801d02ae04240149025047200740ab803b008602140228239003a055c084902a808b007411c82e502ae00ec0848afd05460b0c163818514be050c4af404382123a9a01dc0450472007405284ad0076010c06f80ff028a15cc0e881be808b08e401d812505c900ee00e803b0472010c15c403b803a08e405284ad096e011402f803b24ee0b9c01f823a80bf007411c80a5095a010c13f81450472007402180a5095a13cc26d805b096e0124022832b03da0b9c84f959713d20a8411d833304560be488d404584720074052804301be12b402282d9009e16fc0df80072a91011611c801d00860294256804500b7171c70a827c808b0ecc93f83b08087042405240298052128401484a3008600a40b690f311cd010e02180290472125401f82e6808700a411c8495021200fc11084c10b7e09d4aeb81c5008a001c057403f853a0a6c0e240298052476c124402980b606cc01f910504724adc014801d23b65abc1b9815704a203cc03082e4805300a49be9247008500a600e96af04720ec488291db00520b9202dc1b300b608e4028910511cd00a6014841b0525016e11c8057803a076a028c175014900fe11c8497007d013e21e80fe808708e406082e4807f08e401f8049262500fe882823900d6239a01ac5f701c64cbc3d987ef0b624e9a019c2ef088d00865ca80071bae065c6c6401d804200740a98043007e010c010801d02a600d402180330042054c00e81a502ea014402781b701ce1d0c8bb84d5050e0a0a028c043004200cc0738153003a069407c804fad5e08c2021c153006604fc03840338042054c0d281750086013c019805b03125934a7889dc8067008401980f302a6007401a404f82a600cc079801d0071010e0108153006606e420f815b003a00fe0798035ad5e05da019c03302a6144401a8021007e0dac0bf403f834a))) (q (ReplayFast.packedGroup 6 0x7c07185f902da037200ec00502a201bc35c826f001e007cae787eb210a052c01081932bca02fc0428133003a057c650401f800a07c46cb401d800a008403786b9001e1e6c00e879f026e0b5c683401d9b2e21ec16b8ce4802f039c0e08647002e00143cd801d29020574002879b003a2e3ca45401d803a37b46d78c390bf2038c205816d01ba2c540378bb6803b039c00e8017800a1e6c00b816d0a210076002879b290205b48a6801d010e007c6048bd5195e2fec686883d0fa604044cc825508022cb200fc0050f3605b40438183229a52041a9956b196a365c0368d691a1a052c09b883b19ee01fc12a80910c8206342008067035634d200ec01f003a2a540378b2c803f2bf40378ba0803b00143cd914d06a65204a74907f106e00745758ab5293256cc3e486411585006e0228b66801b050c3da4005803e00145c281c10036007c002800d0059006e00f800d1bda36bc61c80e300062c54019801b01be049412482111caa3c3c3a6810923b600bcb179697010e080a019c01f038236ba00fc0050066007c01b8ba101c617e40f290832c9607bc5ba4037800a0034596401f800a006600e8a7c800b001400c8401084e04fc12a9584800b00140038dae800b01bc0068007048a00142008255027e2182002c00d000a2baa006c00d003e00ae09f92a900b60572006c01f003200346d7401f80060044121801f0056006c01b803b007200f408481990e8a00fc0418fd0807f06ac79a403d803e00dca1882b7082e004401f8ba08073470c053803d009606640438038807708dc1f780b1298900de01582430022000c01b80470006029c5b381ab024a3cfa01bc19900c6021c027402b8486000c000804d286201ca006c00d00322e12006c143003200ac037801115d636346d88d97255241e406d8ca10f761bcc9028425017a53c40298d19006e021c076815b1d0e0034118403780de2bac0b6819917a60a5a002c1430036006401d9079008236c46cb8245181232843dd80370de600143a6804302da066414b95451b3d010e2fc808701ba450c1a987cf0a9a41fc99782968083001c01dc019005b00b45c28bbb02862e845968b5101c6017c3dd402d803200b45c240379b2e30242fc8ce5149604240ac402d85b203d44cc81251e1d006e0a18019005636346e0801b1832038c09287b528ca3c3a00dc019005636340088b94803300ac21380330086012402a80191bb637040d08c19004e4aa404b827b0dde32ac06d80410d9a1eec7d286f3156100660a180550092010c0199079003237c465a801b18464aa413d841d048e34d47138169071207d432980c919ee03ac6ee401b884e102c1cd802d029a37740d88646803300cc83c80550092010c00c803b083e00dc00d403b999a045461e40378332021ca61907903422f545f786cd0b4e0e2465b8be118de20f406d87d3117257cc01b80b30e1602dc5e186f3041a21e411290c080370064019907900aa0124021801b23ae016200dd07900de06b421393ad07f2046c091801b00763aa404380b704da040c3e787d120fe2034abe8c3d118a2f5200dc47920f20b9c171821f13060e5c049801b13ed01660568bef00b230f200cc03300921074a188297007e066400c40558092010c019806f15fa2c6400081a1152a02ac00c4049808600cc037804915fa2c6456f80010342101c83c8a95156a00b40558b068093010c019806f084e00ac0248055070601746ed8dc10342306401380bd0dde32ac1d690a680bb109c019804900aa41b441d807f070601bc0b68109052e053c0c88117023611ea02acd7b04e605b40cc82971ade240c05e8d0e809300cc0378427010e012413980ed009f3a440798e868093021c203838320da20f43e98037016e08340f383e1022e10b2021c03300de109c0158dd71c1a2c5483c804318724aa406d80491af2567c41e87d3009e021c080404f80de2c54084819900ba37e2024d079008630e40378b151bda09ec20e94311a8a0a5c329803f033237e201fc1d503be08d40798fc88067050c21380332552036c5dd875f2be200ac5d0803f172a2dd406f8407084a10bc41b883d0fa6040400e8a7d010e05b408481990c8e0f1c71f8ba70976175440c403f8066091c0a484272862191c0b4928d17424aa406d81af177600ac5ca8a7d00ea012403d8085010e2cfc0848199174e240c5b38397021a45448be86752b5601a4468803e809317d40808c6f0f9e1f4c1c6827710da20f459f912b16ae260c3a690ab023a06645d34033974257c401994d5187100ce0198bba8057131c015800100de0122019c1a1165900ae024806b00ee001c02a804f00f200ac01980b704e601f420388ab001e30e203ecd971b5e30240fe93eb2b9d013e02794c9196a2f540d08cca80ab0124003807700d609c405e805523ae53246658c8f27960e248ea40778092001c6f8804900d601dc03c802b006609c405b82732baa30f203bce0d098e1bbc66686cf1fca03cc7e6406b80d638346838df101ca21ec61e8007004e36c40b88ccc80d7175c03586cb00ee33dc9f28cb500f202dc4a58027184501dea9f897d190a01e405b80a3000e3392035cded1a0a54fc6658007004e36bc10b8c3880932e840248bbb176e25f45ab4049898e2e845db8bbb0d9601ac16c8b8503422cb416b804880d71bbc06a910b1dbd) (q (ReplayFast.packedGroup 4 0x40158003170a2cb41938018800f000401580050f36001ca408ba1165a2d9c1ba83fb04aa2d5a003c00707f600040158255172a00045d08bb7165a21ec5ab400796ce000600080050f36004406c80271aa24aa2000c0070002308c0378a9500061574002800f02a2100412a825d01ea05ec14f40018006001c2ae80050f360004038800a8003000c00a855d000a01bc0008105265e1fb43de814d000e038c2fb879b0332099428d90ab0ac61d34237806102fe03d40bd801d021207e2000c0150006038c037855d0802095412e80f502f6094c4928000802b01bc57e8ded000a1e6c0038d97003e100412a825d056233da007c0051332038c0a8842304f1000e00b82b7001e000c0038bb68007001400a8007134a2cb40018073008e06c400d8000802b00b400a80070bf2038c00180050f362d5c53e914d16ea103c01185ca802b0054001816d004a00b60038ba0804b10440e188590bf256cc06e8ab4802b070c0018005002a0aac42c80f505ba00940b686ad00a200c438480cd1ce1009600a802d000e0092016c6e50dbe0192012c005064a008200ac2dd005e00540168003004a000404295e505b233da017c6290c6e0192016c2d918910056002879b000e45345ba400f802e0adc002879b229a09bc009806f002a1ae40a88353001e) (ReplayFast.packedGroup 2 0x381c10006002c003800100122cb2001c003001600045964003800a1e6c003800d0de609243a680210006003c2fa8001046e090c02b80db02924e1443587bd21562e9a007c001174100260048072801700045d08003000e00a400582490e9a00d2005c285000f00040028013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35753 : (runProg 6 (evenMask 217) (s35753,get4 s35753 0) p35753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h40 h60 h72 h80 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z7552,(R u1 Z3 1)⟩,⟨Z926,(R Z4574 u120 120),Z926,Z926⟩,⟨(R u93 Z1536 93),Z5261,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z5854 u60 60) u124 124),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u8 Z148 8),Z3724,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1114,Z4922,Z1114,Z1114⟩,⟨(R Z1814 u103 103),(R Z5423 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R Z4122 u14 14),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1322,Z5036,Z1322,Z1322⟩,⟨Z1996,(R (R Z5578 u60 60) u124 124),Z1996,Z1996⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7073 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z564,Z4314,Z564,Z564⟩,⟨Z1418,(R Z5143 u14 14),Z1418,Z1418⟩,⟨(R u108 Z2270 108),(R (R Z5714 u60 60) u124 124),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3209 u125 125),(R (R Z7406 u16 16) u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,Z7622,(R u65 Z31 65)⟩,⟨Z968,Z4615,Z968,Z968⟩,⟨(R u93 Z1593 93),(R (R Z5288 u103 103) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2495 49),(R Z6070 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3773,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1136 88),(R Z4948 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u108 Z1852 108),(R (R Z5461 u60 60) u124 124),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2652 u60 60),Z6812,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z489,(R Z4163 u14 14),Z489,Z489⟩,⟨Z1348,(R Z5060 u14 14),Z1348,Z1348⟩,⟨(R u45 Z2096 45),(R (R Z5614 u60 60) u124 124),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2939 113),(R Z7148 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z605,Z4364,Z605,Z605⟩,⟨Z1450,(R (R (R (R Z5169 u14 14) u60 60) u103 103) u124 124),Z1450,Z1450⟩,⟨(R u45 Z2298 45),Z5736,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3280,(R (R (R Z7436 u16 16) u40 40) u80 80),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R Z7745 u40 40),(R u65 Z65 65)⟩,⟨Z997,(R (R Z4682 u60 60) u124 124),Z997,Z997⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5319 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z3850,Z281,Z281⟩,⟨(R u88 Z1179 88),(R Z4975 u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z1905 109),(R Z5495 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z6860 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z508,Z4203,Z508,Z508⟩,⟨Z1370,(R Z5086 u14 14),Z1370,Z1370⟩,⟨(R u108 Z2164 108),(R (R Z5644 u60 60) u124 124),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2993 u124 124),(R Z7240 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z722,Z4443,Z722,Z722⟩,⟨(R u29 Z1474 29),Z5203,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,(R (R Z7456 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3675,(R Z7809 u40 40),(R u1 Z103 1)⟩,⟨(R u88 Z1028 88),(R (R Z4722 u60 60) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1755,(R Z5369 u120 120),Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6426,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4051 u14 14),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z5000,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1961,Z5537,Z1961,Z1961⟩,⟨Z2777,(R (R Z6943 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z545,(R Z4240 u120 120),Z545,Z545⟩,⟨Z1400,(R Z5121 u14 14),Z1400,Z1400⟩,⟨(R Z2210 u44 44),(R (R Z5677 u60 60) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7305 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4520,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,(R (R Z5232 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2360 109),(R Z5823 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3432,(R (R Z7480 u16 16) u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z7583,(R u65 Z19 65)⟩,⟨Z931,(R (R Z4579 u60 60) u124 124),Z931,Z931⟩,⟨(R u29 Z1555 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z5864 u120 120),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩⟩,⟨⟨(R u8 Z160 8),Z3738,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1119 u24 24),Z4926,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1821,Z5434,Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4132 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R Z5043 u120 120),Z1329,Z1329⟩,⟨(R Z2001 u40 40),Z5587,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2851,(R (R Z7078 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z573,Z4327,Z573,Z573⟩,⟨Z1425,(R (R (R Z5154 u14 14) u60 60) u124 124),Z1425,Z1425⟩,⟨(R u108 Z2277 108),Z5720,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3245 127),(R (R Z7412 u16 16) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R Z7707 u40 40),(R u1 Z37 1)⟩,⟨Z979,(R Z4631 u103 103),Z979,Z979⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5295 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2508 113),(R Z6139 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3797,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,Z4954,Z1146,Z1146⟩,⟨Z1857,Z5476,Z1857,Z1857⟩,⟨(R Z2677 u120 120),Z6833,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z496,(R (R Z4175 u14 14) u120 120),Z496,Z496⟩,⟨Z1352,(R Z5068 u14 14),Z1352,Z1352⟩,⟨(R u109 Z2121 109),Z5620,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2956,Z7166,Z2956,Z2956⟩⟩,⟨⟨(R Z612 u80 80),(R Z4392 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1460,(R Z5176 u14 14),Z1460,Z1460⟩,⟨(R u45 Z2302 45),(R Z5743 u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u127 Z3300 127),(R (R Z7441 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,Z7758,(R u65 Z69 65)⟩,⟨Z1004,(R Z4694 u120 120),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5337 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z291,Z3861,Z291,Z291⟩,⟨(R u88 Z1183 88),Z4980,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1943,Z5501,Z1943,Z1943⟩,⟨Z2747,Z6875,Z2747,Z2747⟩⟩,⟨⟨Z512,Z4211,Z512,Z512⟩,⟨Z1382,(R (R Z5094 u14 14) u103 103),Z1382,Z1382⟩,⟨(R u108 Z2173 108),(R (R Z5650 u60 60) u124 124),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2997,(R Z7267 u40 40),Z2997,Z2997⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4459 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1483 29),Z5210,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5800,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3352,(R (R Z7460 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R Z7816 u40 40),(R u65 Z117 65)⟩,⟨(R u88 Z1034 88),(R Z4905 u14 14),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1761,(R Z5386 u120 120),Z1761,Z1761⟩,⟨(R u113 Z2558 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z4074,Z320,Z320⟩,⟨Z1254,(R Z5008 u120 120),Z1254,Z1254⟩,⟨Z1967,(R Z5551 u103 103),Z1967,Z1967⟩,⟨(R Z2781 u120 120),(R Z7010 u40 40),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z550,Z4247,Z550,Z550⟩,⟨Z1404,(R Z5125 u14 14),Z1404,Z1404⟩,⟨(R Z2214 u44 44),(R (R (R Z5684 u60 60) u103 103) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3180,Z7352,Z3180,Z3180⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4540 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5239 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3460,(R (R Z7484 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R Z7597 u40 40),(R u65 Z23 65)⟩,⟨Z936,(R Z4591 u103 103),Z936,Z936⟩,⟨(R u29 Z1567 29),(R Z5277 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z5974,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z176,Z3759,Z176,Z176⟩,⟨(R u88 Z1125 88),Z4932,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5441,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2615 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4146 u14 14),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1336,(R (R Z5048 u60 60) u124 124),Z1336,Z1336⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5600 u103 103),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2893,Z7094,Z2893,Z2893⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4338 u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1438 u60 60),(R Z5160 u14 14),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u108 Z2286 108),(R Z5725 u103 103),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7417 u16 16) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7711 u40 40),(R u1 Z41 1)⟩,⟨Z984,(R (R (R Z4640 u60 60) u103 103) u124 124),Z984,Z984⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z5300 u60 60) u124 124),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u113 Z2512 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1169 u24 24),Z4961,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u108 Z1861 108),(R Z5483 u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2682 49),(R Z6840 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z500,(R (R (R Z4180 u14 14) u60 60) u124 124),Z500,Z500⟩,⟨Z1356,(R Z5073 u14 14),Z1356,Z1356⟩,⟨Z2136,(R Z5627 u103 103),Z2136,Z2136⟩,⟨Z2971,(R (R Z7192 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4410 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1464 u124 124),(R (R Z5183 u14 14) u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2306 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3318,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R Z7773 u40 40),Z88⟩,⟨Z1017,(R (R Z4699 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1723,(R (R Z5349 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2530 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3874,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1190,(R Z4987 u120 120),Z1190,Z1190⟩,⟨(R Z1948 u40 40),(R (R Z5518 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2752,(R (R Z6932 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z525,Z4219,Z525,Z525⟩,⟨Z1388,(R (R (R Z5099 u14 14) u60 60) u124 124),Z1388,Z1388⟩,⟨(R u108 Z2177 108),Z5658,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3025 u63 63),(R (R Z7296 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z767,Z4487,Z767,Z767⟩,⟨(R u93 Z1487 93),Z5217,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),(R Z5807 u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3393,(R (R (R Z7465 u16 16) u40 40) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),(R Z4909 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1770,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2577 49),Z6742,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4104,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z5022,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,(R Z5560 u103 103),Z1972,Z1972⟩,⟨(R Z2786 u120 120),(R (R Z7053 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z556,Z4260,Z556,Z556⟩,⟨Z1409,(R Z5132 u14 14),Z1409,Z1409⟩,⟨(R u108 Z2220 108),(R (R Z5695 u60 60) u124 124),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3195,(R Z7375 u40 40),Z3195,Z3195⟩⟩,⟨⟨Z904,(R (R Z4544 u60 60) u124 124),Z904,Z904⟩,⟨(R u93 Z1528 93),Z5245,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3465,(R (R Z7488 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,(R Z7609 u40 40),(R u65 Z27 65)⟩,⟨Z959,Z4604,Z959,Z959⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5282 u60 60) u124 124),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u108 Z2472 108),Z6006,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z183,Z3763,Z183,Z183⟩,⟨(R u88 Z1132 88),Z4939,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1848,Z5452,Z1848,Z1848⟩,⟨Z2647,Z6801,Z2647,Z2647⟩⟩,⟨⟨Z475,(R Z4155 u14 14),Z475,Z475⟩,⟨Z1343,(R (R Z5054 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2083,(R (R Z5605 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R Z7120 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z594,(R Z4356 u120 120),Z594,Z594⟩,⟨Z1442,(R (R Z5165 u14 14) u103 103),Z1442,Z1442⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z5730 u103 103),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7421 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R Z7733 u40 40),(R u1 Z45 1)⟩,⟨Z989,(R (R Z4662 u60 60) u124 124),Z989,Z989⟩,⟨(R u88 Z1643 88),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2516 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3829,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R Z1173 u24 24),Z4967,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1867,Z5489,Z1867,Z1867⟩,⟨(R u113 Z2714 113),Z6855,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z504,Z4190,Z504,Z504⟩,⟨Z1360,(R Z5082 u14 14),Z1360,Z1360⟩,⟨(R Z2158 u44 44),Z5633,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2989,(R (R Z7197 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z718 u80 80),Z4424,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5188 u14 14) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),(R (R (R Z5783 u60 60) u120 120) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3328,(R (R Z7451 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R Z7803 u40 40),(R u1 Z92 1)⟩,⟨(R u88 Z1022 88),(R (R (R Z4710 u60 60) u120 120) u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1737,(R (R Z5360 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2550 113),Z6358,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3878,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u88 Z1229 88),Z4993,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1954,(R (R Z5529 u60 60) u124 124),Z1954,Z1954⟩,⟨Z2759,(R (R Z6937 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z541,Z4232,Z541,Z541⟩,⟨Z1393,(R Z5113 u14 14),Z1393,Z1393⟩,⟨Z2182,(R (R Z5669 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u127 Z3043 127),(R (R Z7301 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4503 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z5224,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R Z5812 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3417,(R (R Z7476 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,⟨(R u93 Z1083 93),(R Z4916 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,(R Z5408 u120 120),Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z6771 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4111 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1304,Z5027,Z1304,Z1304⟩,⟨Z1976,(R Z5564 u103 103),Z1976,Z1976⟩,⟨Z2797,(R (R Z7068 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z560,Z4296,Z560,Z560⟩,⟨Z1413,(R Z5139 u14 14),Z1413,Z1413⟩,⟨(R u108 Z2225 108),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3205 u125 125),(R (R Z7401 u16 16) u80 80),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z908,Z4556,Z908,Z908⟩,⟨(R u93 Z1532 93),(R Z5254 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2397 45),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3491,Z7500,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3500,Z7558,(R u1 Z10 1)⟩,⟨Z927,(R Z4576 u120 120),Z927,Z927⟩,⟨Z1552,Z5262,Z1552,Z1552⟩,⟨(R u109 Z2421 109),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z152 8),Z3733,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1116 u24 24),Z4923,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1815,Z5425,Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R Z4124 u14 14),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1323,Z5037,Z1323,Z1323⟩,⟨(R Z1998 u40 40),Z5579,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2841,(R (R (R Z7074 u16 16) u40 40) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z565,Z4318,Z565,Z565⟩,⟨Z1419,(R (R Z5144 u14 14) u120 120),Z1419,Z1419⟩,⟨(R u108 Z2272 108),(R Z5717 u103 103),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3242 127),(R (R Z7408 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R Z7689 u40 40),(R u65 Z32 65)⟩,⟨Z969,Z4616,Z969,Z969⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2505 49),Z6107,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,Z3774,Z191,Z191⟩,⟨(R u88 Z1137 88),(R (R Z4949 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1853 108),Z5468,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2670,Z6813,Z2670,Z2670⟩⟩,⟨⟨Z491,(R Z4166 u14 14),Z491,Z491⟩,⟨Z1349,(R Z5062 u14 14),Z1349,Z1349⟩,⟨(R u109 Z2110 109),(R Z5617 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2942 u125 125),(R Z7150 u40 40),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u108 Z606 108),Z4378,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1451,(R (R Z5170 u14 14) u103 103),Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z5738,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3284,(R (R Z7438 u16 16) u80 80),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R Z7746 u40 40),(R u65 Z66 65)⟩,⟨Z998,(R (R Z4683 u60 60) u124 124),Z998,Z998⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5321,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R (R (R Z6319 u16 16) u40 40) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z282,Z3854,Z282,Z282⟩,⟨(R u88 Z1180 88),(R (R Z4976 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z1906 109),(R (R Z5496 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2737,(R Z6861 u40 40),Z2737,Z2737⟩⟩,⟨⟨Z509,Z4204,Z509,Z509⟩,⟨Z1374,(R Z5089 u14 14),Z1374,Z1374⟩,⟨(R u108 Z2165 108),Z5645,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2994 u124 124),Z7247,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z724,Z4451,Z724,Z724⟩,⟨(R u29 Z1475 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),(R Z5794 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R (R Z7457 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R Z7811 u40 40),(R u1 Z104 1)⟩,⟨Z1031,(R (R Z4723 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1756,(R (R Z5370 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6510,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4062,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z5004 u103 103),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1962,(R Z5538 u120 120),Z1962,Z1962⟩,⟨Z2778,(R (R Z6944 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z546,(R (R Z4242 u60 60) u124 124),Z546,Z546⟩,⟨Z1401,(R Z5122 u14 14),Z1401,Z1401⟩,⟨(R Z2211 u44 44),Z5678,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3158,(R (R Z7306 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4523 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),Z5233,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R (R Z5824 u103 103) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3434,(R (R Z7481 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z7585,(R u65 Z20 65)⟩,⟨Z932,(R (R Z4580 u60 60) u124 124),Z932,Z932⟩,⟨(R u29 Z1556 29),Z5266,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R Z5866 u60 60) u124 124),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z161,Z3741,Z161,Z161⟩,⟨(R Z1121 u24 24),Z4928,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1822,(R Z5435 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4134 u14 14),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,(R (R Z5044 u60 60) u124 124),Z1330,Z1330⟩,⟨(R Z2002 u40 40),(R Z5590 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2864 u24 24) u40 40),(R (R Z7079 u16 16) u80 80),(R (R Z2864 u24 24) u40 40),(R (R Z2864 u24 24) u40 40)⟩⟩,⟨⟨Z579,Z4328,Z579,Z579⟩,⟨Z1427,(R (R Z5157 u14 14) u103 103),Z1427,Z1427⟩,⟨(R u108 Z2279 108),(R Z5721 u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u127 Z3246 127),(R (R Z7413 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R Z7708 u40 40),(R u1 Z38 1)⟩,⟨Z980,(R Z4632 u103 103),Z980,Z980⟩,⟨(R Z1628 u24 24),Z5296,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2509 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z4955,Z1148,Z1148⟩,⟨(R u108 Z1858 108),(R (R Z5478 u60 60) u124 124),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2678 u124 124),Z6834,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z497,(R (R Z4176 u14 14) u120 120),Z497,Z497⟩,⟨Z1353,(R (R Z5069 u14 14) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R Z5621 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,Z7169,Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4395,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1461 u124 124),(R Z5178 u14 14),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2303 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3306,(R (R Z7442 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z7770 u40 40),(R u65 Z70 65)⟩,⟨Z1005,(R Z4695 u120 120),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5340,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6337 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨(R u88 Z1184 88),Z4982,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1945 u40 40),(R (R (R Z5503 u60 60) u120 120) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2748,Z6883,Z2748,Z2748⟩⟩,⟨⟨Z518,Z4215,Z518,Z518⟩,⟨Z1383,(R Z5095 u14 14),Z1383,Z1383⟩,⟨(R u108 Z2174 108),Z5654,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2998 u124 124),(R Z7271 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4462,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1484 93),Z5211,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R Z5803 u120 120),Z2329,Z2329⟩,⟨Z3357,(R (R (R Z7462 u16 16) u40 40) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,(R Z4906 u14 14),Z1039,Z1039⟩,⟨Z1762,(R (R Z5387 u60 60) u124 124),Z1762,Z1762⟩,⟨Z2574,Z6726,Z2574,Z2574⟩⟩,⟨⟨Z340,Z4078,Z340,Z340⟩,⟨(R u29 Z1255 29),(R (R Z5009 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,Z5553,Z1968,Z1968⟩,⟨(R Z2782 u120 120),(R Z7011 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z551,Z4248,Z551,Z551⟩,⟨Z1406,(R Z5127 u14 14),Z1406,Z1406⟩,⟨(R u108 Z2217 108),(R Z5685 u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3181,(R Z7354 u40 40),Z3181,Z3181⟩⟩,⟨⟨Z883,(R (R Z4541 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1507 29),Z5242,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),(R Z5830 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3462,(R (R Z7485 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,(R Z7606 u40 40),(R u65 Z24 65)⟩,⟨Z941,Z4594,Z941,Z941⟩,⟨(R u93 Z1580 93),Z5279,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z5978,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z177,Z3760,Z177,Z177⟩,⟨Z1127,(R Z4933 u120 120),Z1127,Z1127⟩,⟨Z1845,(R Z5446 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2616 113),Z6793,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4147 u14 14),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1337,Z5049,Z1337,Z1337⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5602,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u49 Z2895 49),(R Z7099 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4348,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1439 u60 60),(R (R Z5161 u14 14) u120 120),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z5727 u103 103),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7418 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,Z7718,(R u1 Z42 1)⟩,⟨Z985,(R Z4643 u103 103),Z985,Z985⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5303 u120 120),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3824,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1170 u24 24),(R Z4962 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u108 Z1862 108),(R (R Z5484 u103 103) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2694 49),Z6843,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z501,(R Z4182 u14 14),Z501,Z501⟩,⟨Z1357,(R Z5077 u14 14),Z1357,Z1357⟩,⟨Z2144,(R (R Z5628 u103 103) u120 120),Z2144,Z2144⟩,⟨Z2978,(R (R Z7193 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4412 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1465 u124 124),(R (R (R Z5184 u14 14) u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2312 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3320,(R (R Z7447 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R Z7774 u40 40),(R u1 Z89 1)⟩,⟨Z1018,(R (R Z4700 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1733,Z5352,Z1733,Z1733⟩,⟨(R u49 Z2531 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3875,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1193,(R (R Z4988 u60 60) u124 124),Z1193,Z1193⟩,⟨(R Z1950 u40 40),(R Z5524 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2753,(R (R Z6933 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z531,(R Z4222 u103 103),Z531,Z531⟩,⟨Z1389,(R Z5100 u14 14),Z1389,Z1389⟩,⟨(R u108 Z2178 108),(R Z5659 u120 120),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3037 127),(R (R Z7297 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z768,Z4492,Z768,Z768⟩,⟨(R u93 Z1489 93),(R Z5218 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3395,(R (R (R Z7466 u16 16) u40 40) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),(R Z4912 u14 14),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1782,(R Z5395 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2578 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4106 u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),Z5023,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,(R Z5561 u103 103),Z1973,Z1973⟩,⟨Z2787,Z7054,Z2787,Z2787⟩⟩,⟨⟨Z557,Z4274,Z557,Z557⟩,⟨Z1410,(R Z5133 u14 14),Z1410,Z1410⟩,⟨(R u108 Z2222 108),(R Z5698 u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3196,(R Z7376 u40 40),Z3196,Z3196⟩⟩,⟨⟨Z905,Z4546,Z905,Z905⟩,⟨(R u93 Z1529 93),Z5249,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3467,Z7490,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7610 u40 40),(R u65 Z28 65)⟩,⟨Z960,(R Z4608 u120 120),Z960,Z960⟩,⟨(R u93 Z1590 93),Z5283,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2473 108),Z6018,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z187,Z3764,Z187,Z187⟩,⟨(R u88 Z1133 88),Z4940,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z1849 108),(R Z5456 u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2649 u60 60),Z6805,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z483,(R Z4156 u14 14),Z483,Z483⟩,⟨Z1344,(R Z5057 u14 14),Z1344,Z1344⟩,⟨(R u45 Z2084 45),Z5606,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R Z7137 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4358 u60 60) u124 124),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1444,(R (R Z5166 u14 14) u103 103),Z1444,Z1444⟩,⟨(R (R u108 Z2293 108) u124 124),Z5732,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3264,(R (R Z7422 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,Z7740,(R u65 Z62 65)⟩,⟨Z991,(R (R Z4663 u60 60) u124 124),Z991,Z991⟩,⟨(R u88 Z1647 88),(R Z5308 u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2517 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3830,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u88 Z1175 88),Z4968,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1871,(R (R Z5491 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R Z6857 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,Z4194,Z505,Z505⟩,⟨Z1362,(R Z5083 u14 14),Z1362,Z1362⟩,⟨(R Z2159 u44 44),(R Z5634 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2990,(R (R Z7199 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z719 u80 80),Z4426,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1471 29),(R (R (R Z5190 u14 14) u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3331,(R (R Z7452 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3671,(R Z7804 u40 40),(R u1 Z100 1)⟩,⟨Z1023,(R (R (R Z4711 u60 60) u120 120) u124 124),Z1023,Z1023⟩,⟨Z1749,Z5361,Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z6378,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R u88 Z1232 88),(R Z4994 u103 103),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1956,Z5533,Z1956,Z1956⟩,⟨Z2768,(R (R (R Z6938 u16 16) u40 40) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z542,Z4234,Z542,Z542⟩,⟨Z1394,(R Z5115 u14 14),Z1394,Z1394⟩,⟨Z2187,(R Z5672 u103 103),Z2187,Z2187⟩,⟨(R u127 Z3044 127),(R (R Z7302 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4507,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),Z5229,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3422,(R (R Z7477 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,⟨Z1091,(R (R Z4917 u14 14) u120 120),Z1091,Z1091⟩,⟨Z1800,(R (R Z5409 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2588 49),Z6774,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4114,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1307,(R (R Z5032 u103 103) u120 120),Z1307,Z1307⟩,⟨Z1989,(R (R Z5569 u60 60) u124 124),Z1989,Z1989⟩,⟨(R Z2809 u63 63),(R (R Z7069 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z561,(R Z4300 u120 120),Z561,Z561⟩,⟨Z1414,(R (R Z5140 u14 14) u103 103),Z1414,Z1414⟩,⟨Z2235,(R (R Z5705 u60 60) u124 124),Z2235,Z2235⟩,⟨(R Z3206 u125 125),(R (R Z7402 u16 16) u80 80),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z920,(R Z4558 u103 103),Z920,Z920⟩,⟨(R u93 Z1533 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),(R Z5848 u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3493,Z7516,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3503,(R Z7580 u40 40),(R u1 Z11 1)⟩,⟨Z929,(R (R Z4577 u60 60) u124 124),Z929,Z929⟩,⟨Z1553,Z5263,Z1553,Z1553⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z5860 u60 60) u124 124),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u8 Z158 8),Z3735,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1117 u24 24),Z4924,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1817 u103 103),(R (R Z5428 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,(R Z4126 u14 14),Z406,Z406⟩,⟨Z1327,(R Z5038 u120 120),Z1327,Z1327⟩,⟨(R Z1999 u40 40),(R (R (R Z5581 u60 60) u120 120) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2842,(R (R Z7076 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z567,Z4319,Z567,Z567⟩,⟨Z1421,(R (R (R Z5145 u14 14) u60 60) u124 124),Z1421,Z1421⟩,⟨(R u108 Z2273 108),Z5718,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3243 127),(R (R Z7409 u16 16) u80 80),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z7697 u40 40),(R u65 Z34 65)⟩,⟨Z970,(R Z4627 u103 103),Z970,Z970⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5290 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2506 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3793,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1139,Z4952,Z1139,Z1139⟩,⟨(R u108 Z1855 108),(R (R Z5470 u60 60) u124 124),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6817,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z492,(R Z4170 u14 14),Z492,Z492⟩,⟨Z1350,(R (R Z5065 u14 14) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2115 109),Z5618,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R Z7151 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u108 Z607 108),Z4386,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1453,(R Z5173 u14 14),Z1453,Z1453⟩,⟨(R u45 Z2300 45),(R Z5739 u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 Z3293 127),(R (R Z7439 u16 16) u80 80),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R Z7747 u40 40),(R u65 Z67 65)⟩,⟨Z999,Z4688,Z999,Z999⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5324 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z283,Z3855,Z283,Z283⟩,⟨(R u88 Z1181 88),Z4977,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1920 u103 103),(R Z5499 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2744,Z6869,Z2744,Z2744⟩⟩,⟨⟨Z510,Z4208,Z510,Z510⟩,⟨Z1380,(R Z5090 u14 14),Z1380,Z1380⟩,⟨(R u108 Z2166 108),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2995 u124 124),(R Z7257 u40 40),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z741,(R Z4455 u120 120),Z741,Z741⟩,⟨(R u29 Z1476 29),Z5206,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),Z5797,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3341,(R (R Z7458 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3679,(R Z7813 u40 40),(R u65 Z115 65)⟩,⟨(R u88 Z1032 88),(R (R Z4724 u60 60) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1759,(R (R Z5379 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2556 113),(R Z6626 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4064,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z5006,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1963,(R (R Z5539 u60 60) u124 124),Z1963,Z1963⟩,⟨Z2779,(R (R Z6945 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z547,(R (R Z4243 u60 60) u124 124),Z547,Z547⟩,⟨Z1402,(R (R Z5123 u14 14) u120 120),Z1402,Z1402⟩,⟨(R Z2212 u44 44),(R Z5682 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3169,(R Z7324 u40 40),Z3169,Z3169⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4527,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5236,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3437,(R (R Z7482 u16 16) u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,Z7587,(R u65 Z21 65)⟩,⟨Z933,Z4582,Z933,Z933⟩,⟨(R u29 Z1564 29),Z5272,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R (R Z5869 u60 60) u120 120) u124 124),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z165,Z3756,Z165,Z165⟩,⟨(R u88 Z1122 88),(R Z4929 u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1828,(R Z5439 u120 120),Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4138 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1332,Z5045,Z1332,Z1332⟩,⟨Z2003,Z5593,Z2003,Z2003⟩,⟨(R (R Z2865 u24 24) u40 40),(R (R Z7080 u16 16) u80 80),(R (R Z2865 u24 24) u40 40),(R (R Z2865 u24 24) u40 40)⟩⟩,⟨⟨(R Z586 u16 16),Z4332,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1430,(R Z5158 u14 14),Z1430,Z1430⟩,⟨(R u108 Z2281 108),(R (R Z5722 u60 60) u124 124),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3254 127),(R (R Z7414 u16 16) u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R Z7709 u40 40),(R u1 Z39 1)⟩,⟨Z981,(R (R (R Z4638 u60 60) u103 103) u124 124),Z981,Z981⟩,⟨(R Z1629 u16 16),Z5298,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2510 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1160,Z4957,Z1160,Z1160⟩,⟨(R u108 Z1859 108),Z5479,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6836,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z498,(R (R (R Z4178 u14 14) u60 60) u124 124),Z498,Z498⟩,⟨Z1354,(R (R (R Z5070 u14 14) u60 60) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2128 109),(R (R Z5622 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,(R Z7180 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4402,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1462 u124 124),(R (R Z5179 u14 14) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2304 45),Z5745,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7443 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R Z7771 u40 40),(R u65 Z71 65)⟩,⟨Z1009,(R Z4696 u120 120),Z1009,Z1009⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5341,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,⟨Z1186,(R Z4983 u103 103),Z1186,Z1186⟩,⟨(R Z1946 u40 40),(R (R Z5506 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2749,(R (R Z6902 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z519,Z4216,Z519,Z519⟩,⟨Z1384,(R Z5096 u14 14),Z1384,Z1384⟩,⟨(R u108 Z2175 108),(R Z5655 u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2999,(R (R Z7293 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),Z4463,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5214 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,(R (R (R Z7463 u16 16) u40 40) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,(R Z4907 u14 14),Z1042,Z1042⟩,⟨Z1763,(R Z5390 u103 103),Z1763,Z1763⟩,⟨Z2575,(R (R Z6733 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z343,Z4086,Z343,Z343⟩,⟨(R u29 Z1261 29),Z5010,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1969,(R (R Z5556 u60 60) u124 124),Z1969,Z1969⟩,⟨(R Z2783 u120 120),(R Z7015 u40 40),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z554,Z4256,Z554,Z554⟩,⟨Z1407,(R Z5129 u14 14),Z1407,Z1407⟩,⟨(R u108 Z2218 108),Z5688,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3182,(R Z7362 u40 40),Z3182,Z3182⟩⟩,⟨⟨Z894,(R (R Z4542 u60 60) u124 124),Z894,Z894⟩,⟨(R u29 Z1509 29),(R Z5243 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),Z2382,Z2382⟩,⟨Z3463,(R (R Z7486 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,(R Z7607 u40 40),(R u65 Z25 65)⟩,⟨Z957,Z4595,Z957,Z957⟩,⟨(R u93 Z1581 93),Z5280,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2466 108),Z5986,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z181,Z3761,Z181,Z181⟩,⟨Z1128,(R (R Z4934 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u108 Z1846 108),Z5449,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2617 113),Z6795,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,(R Z4148 u14 14),Z455,Z455⟩,⟨Z1341,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1341,Z1341⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5603,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2916,Z7102,Z2916,Z2916⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4350,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1440,(R (R (R Z5162 u14 14) u60 60) u124 124),Z1440,Z1440⟩,⟨(R u108 Z2290 108),(R (R Z5728 u103 103) u120 120),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7419 u16 16) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,Z7720,(R u1 Z43 1)⟩,⟨Z986,Z4655,Z986,Z986⟩,⟨(R u88 Z1637 88),(R (R Z5304 u60 60) u124 124),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2514 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3826,Z244,Z244⟩,⟨(R Z1171 u24 24),(R (R Z4963 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1863,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z6847,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,(R Z4183 u14 14),Z502,Z502⟩,⟨Z1358,(R (R Z5080 u14 14) u103 103),Z1358,Z1358⟩,⟨Z2156,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2156,Z2156⟩,⟨Z2979,(R (R (R Z7194 u16 16) u40 40) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z714,Z4415,Z714,Z714⟩,⟨(R u29 Z1468 29),(R Z5185 u14 14),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3324,(R (R Z7448 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3652,(R Z7775 u40 40),(R u1 Z90 1)⟩,⟨(R u88 Z1020 88),Z4703,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1735,(R Z5355 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R (R Z6346 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3876,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1200,Z4989,Z1200,Z1200⟩,⟨Z1951,Z5526,Z1951,Z1951⟩,⟨Z2754,(R (R Z6935 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z536,(R Z4224 u103 103),Z536,Z536⟩,⟨Z1390,(R Z5109 u14 14),Z1390,Z1390⟩,⟨Z2180,(R (R Z5660 u60 60) u124 124),Z2180,Z2180⟩,⟨(R u127 Z3038 127),(R (R Z7298 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4496,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z5809,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3397,(R (R (R Z7467 u16 16) u40 40) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),(R (R Z4913 u14 14) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1783,(R (R Z5400 u60 60) u124 124),Z1783,Z1783⟩,⟨(R u49 Z2579 49),(R Z6756 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4108 u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R Z5025 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R (R Z5562 u103 103) u120 120),Z1974,Z1974⟩,⟨Z2790,Z7057,Z2790,Z2790⟩⟩,⟨⟨Z558,Z4275,Z558,Z558⟩,⟨Z1411,(R (R (R Z5135 u14 14) u60 60) u124 124),Z1411,Z1411⟩,⟨(R u108 Z2223 108),(R (R Z5699 u60 60) u124 124),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3198,(R (R Z7398 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z906,Z4547,Z906,Z906⟩,⟨(R u93 Z1530 93),Z5252,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2393 45),(R Z5843 u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3488,Z7495,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3542,(R Z7611 u40 40),(R u65 Z29 65)⟩,⟨Z962,(R (R Z4611 u60 60) u124 124),Z962,Z962⟩,⟨(R u93 Z1591 93),(R Z5286 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2478 108),Z6026,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z188 u72 72),Z3765,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1134 88),Z4941,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1850,Z5458,Z1850,Z1850⟩,⟨(R Z2650 u60 60),Z6807,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z486,(R (R Z4158 u14 14) u103 103),Z486,Z486⟩,⟨Z1345,(R Z5058 u14 14),Z1345,Z1345⟩,⟨(R u45 Z2089 45),Z5612,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2933 113),(R Z7146 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4360 u60 60) u124 124),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1445,(R (R Z5167 u14 14) u103 103),Z1445,Z1445⟩,⟨(R (R u108 Z2294 108) u124 124),Z5733,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨Z3278,(R (R Z7434 u16 16) u80 80),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R Z7742 u40 40),(R u65 Z63 65)⟩,⟨Z992,Z4667,Z992,Z992⟩,⟨(R u88 Z1650 88),(R (R Z5310 u60 60) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2518 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3841,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u88 Z1177 88),(R Z4971 u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u45 Z1873 45),Z5492,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2720 113),(R Z6858 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z506,Z4196,Z506,Z506⟩,⟨Z1368,(R (R Z5084 u14 14) u120 120),Z1368,Z1368⟩,⟨(R Z2160 u44 44),(R (R Z5635 u60 60) u124 124),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2991,(R (R Z7200 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R Z720 u80 80),Z4427,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1472 29),Z5193,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),(R Z5790 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R Z7805 u40 40),(R u1 Z101 1)⟩,⟨(R u88 Z1026 88),(R (R (R Z4712 u60 60) u120 120) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1750,Z5366,Z1750,Z1750⟩,⟨(R u113 Z2552 113),Z6406,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3881,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u88 Z1238 88),(R Z4998 u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1957,(R Z5534 u103 103),Z1957,Z1957⟩,⟨Z2769,(R (R Z6940 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z543,Z4235,Z543,Z543⟩,⟨Z1395,(R Z5116 u14 14),Z1395,Z1395⟩,⟨Z2189,Z5674,Z2189,Z2189⟩,⟨(R Z3049 u124 124),(R (R Z7303 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z776,Z4518,Z776,Z776⟩,⟨(R u93 Z1496 93),Z5230,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3424,(R (R Z7478 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3719,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1095,(R (R (R Z4918 u14 14) u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1812 u103 103),(R (R (R Z5412 u60 60) u120 120) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4115,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1316,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1316,Z1316⟩,⟨Z1990,(R Z5573 u120 120),Z1990,Z1990⟩,⟨(R u127 Z2828 127),(R (R Z7071 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z562,(R (R Z4302 u60 60) u124 124),Z562,Z562⟩,⟨Z1415,(R Z5141 u14 14),Z1415,Z1415⟩,⟨Z2241,Z5712,Z2241,Z2241⟩,⟨(R Z3207 u125 125),(R (R (R Z7403 u16 16) u40 40) u80 80),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z923,(R Z4559 u103 103),Z923,Z923⟩,⟨(R u93 Z1534 93),Z5259,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z5850 u60 60) u124 124),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3495,Z7519,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3505,Z7582,(R u1 Z18 1)⟩,⟨Z930,(R (R Z4578 u60 60) u124 124),Z930,Z930⟩,⟨(R u29 Z1554 29),(R Z5264 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R (R (R Z5863 u60 60) u120 120) u124 124),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z159 8),Z3737,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1118 u24 24),Z4925,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1818,Z5432,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4130 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1328,(R (R Z5039 u60 60) u124 124),Z1328,Z1328⟩,⟨(R Z2000 u40 40),(R (R Z5584 u60 60) u124 124),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2845,(R (R Z7077 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z568,Z4326,Z568,Z568⟩,⟨Z1424,(R Z5146 u14 14),Z1424,Z1424⟩,⟨(R u108 Z2275 108),Z5719,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3244 127),(R (R Z7410 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7706 u40 40),Z35⟩,⟨Z971,(R Z4630 u103 103),Z971,Z971⟩,⟨Z1606,Z5293,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R Z6138 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3794,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1140,Z4953,Z1140,Z1140⟩,⟨Z1856,Z5475,Z1856,Z1856⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6831 u40 40),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z495,(R (R Z4174 u14 14) u120 120),Z495,Z495⟩,⟨Z1351,(R Z5066 u14 14),Z1351,Z1351⟩,⟨(R u109 Z2116 109),Z5619,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2953,Z7164,Z2953,Z2953⟩⟩,⟨⟨(R u108 Z611 108),(R Z4390 u103 103),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1456,(R (R (R Z5175 u14 14) u60 60) u124 124),Z1456,Z1456⟩,⟨(R u45 Z2301 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u127 Z3294 127),(R (R Z7440 u16 16) u80 80),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,Z7754,(R u65 Z68 65)⟩,⟨Z1003,(R Z4693 u120 120),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5335,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3857,Z290,Z290⟩,⟨(R u88 Z1182 88),Z4979,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1924,(R (R Z5500 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2745,Z6873,Z2745,Z2745⟩⟩,⟨⟨Z511,Z4210,Z511,Z511⟩,⟨Z1381,(R Z5091 u14 14),Z1381,Z1381⟩,⟨Z2171,(R Z5648 u120 120),Z2171,Z2171⟩,⟨(R Z2996 u124 124),(R Z7266 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4458 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1477 29),Z5209,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,(R (R Z7459 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R Z7814 u40 40),(R u65 Z116 65)⟩,⟨(R u88 Z1033 88),(R Z4904 u14 14),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1760,Z5385,Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z6677,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z319,Z4070,Z319,Z319⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5007,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1966,(R (R Z5548 u60 60) u124 124),Z1966,Z1966⟩,⟨Z2780,(R Z6984 u40 40),Z2780,Z2780⟩⟩,⟨⟨Z548,(R (R Z4244 u60 60) u124 124),Z548,Z548⟩,⟨Z1403,(R (R (R Z5124 u14 14) u60 60) u124 124),Z1403,Z1403⟩,⟨(R Z2213 u44 44),(R (R Z5683 u103 103) u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3179,(R Z7345 u40 40),Z3179,Z3179⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4539 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),Z5238,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),(R (R Z5828 u103 103) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3439,(R (R Z7483 u16 16) u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,(R Z7589 u40 40),(R u65 Z22 65)⟩,⟨Z934,Z4583,Z934,Z934⟩,⟨(R u29 Z1565 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z5970 u16 16) u80 80),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z175,Z3758,Z175,Z175⟩,⟨(R u88 Z1124 88),Z4931,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1834,(R (R Z5440 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4142 u14 14),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,(R Z5047 u120 120),Z1335,Z1335⟩,⟨Z2067,(R (R Z5595 u60 60) u124 124),Z2067,Z2067⟩,⟨(R (R Z2866 u24 24) u40 40),(R (R Z7081 u16 16) u80 80),(R (R Z2866 u24 24) u40 40),(R (R Z2866 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4336,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1437 u60 60),(R Z5159 u14 14),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2283 108),Z5723,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u127 Z3255 127),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7710 u40 40),(R u1 Z40 1)⟩,⟨Z983,(R (R (R Z4639 u60 60) u103 103) u124 124),Z983,Z983⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z5299 u120 120),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u113 Z2511 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z4960,Z1167,Z1167⟩,⟨Z1860,(R Z5482 u103 103),Z1860,Z1860⟩,⟨(R (R Z2680 u120 120) u124 124),Z6838,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z499,(R (R (R Z4179 u14 14) u60 60) u124 124),Z499,Z499⟩,⟨Z1355,(R Z5071 u14 14),Z1355,Z1355⟩,⟨Z2133,Z5623,Z2133,Z2133⟩,⟨Z2966,(R (R Z7191 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4404,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1463 u124 124),(R (R (R Z5180 u14 14) u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2305 45),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3317,(R (R Z7444 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3644,(R Z7772 u40 40),Z87⟩,⟨(R u88 Z1016 88),(R (R Z4698 u60 60) u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5347,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3873,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1187,Z4986,Z1187,Z1187⟩,⟨(R Z1947 u40 40),Z5515,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2750,Z6907,Z2750,Z2750⟩⟩,⟨⟨Z522,Z4218,Z522,Z522⟩,⟨Z1385,(R Z5097 u14 14),Z1385,Z1385⟩,⟨(R u108 Z2176 108),Z5657,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3023 u60 60),(R (R Z7294 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z750,Z4470,Z750,Z750⟩,⟨(R u93 Z1486 93),Z5216,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z5805,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3392,(R (R (R Z7464 u16 16) u40 40) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R Z4908 u14 14),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,(R Z5392 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6735,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4095,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z5018 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z5557,Z1971,Z1971⟩,⟨(R Z2784 u120 120),Z7028,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z555,Z4258,Z555,Z555⟩,⟨Z1408,(R Z5131 u14 14),Z1408,Z1408⟩,⟨(R u108 Z2219 108),(R (R Z5690 u60 60) u124 124),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3183,(R Z7372 u40 40),Z3183,Z3183⟩⟩,⟨⟨Z901,(R (R Z4543 u60 60) u124 124),Z901,Z901⟩,⟨(R u93 Z1527 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R (R Z5833 u103 103) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3464,(R (R Z7487 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R Z7608 u40 40),(R u65 Z26 65)⟩,⟨Z958,Z4603,Z958,Z958⟩,⟨(R u93 Z1582 93),(R Z5281 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 Z2467 108),(R Z5998 u40 40),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z182,Z3762,Z182,Z182⟩,⟨Z1131,Z4935,Z1131,Z1131⟩,⟨Z1847,(R (R Z5451 u60 60) u124 124),Z1847,Z1847⟩,⟨Z2628,Z6800,Z2628,Z2628⟩⟩,⟨⟨Z459,(R Z4154 u14 14),Z459,Z459⟩,⟨Z1342,(R Z5052 u120 120),Z1342,Z1342⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5604 u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u113 Z2921 113),Z7104,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z593,Z4352,Z593,Z593⟩,⟨Z1441,(R Z5163 u14 14),Z1441,Z1441⟩,⟨(R (R u108 Z2291 108) u124 124),(R (R (R Z5729 u60 60) u103 103) u124 124),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7420 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z7722,(R u1 Z44 1)⟩,⟨Z988,(R Z4659 u120 120),Z988,Z988⟩,⟨(R u88 Z1641 88),Z5305,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2515 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨(R Z1172 u24 24),Z4964,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1864 108),(R Z5486 u103 103),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2713 113),(R Z6848 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,(R Z4184 u14 14),Z503,Z503⟩,⟨Z1359,(R Z5081 u14 14),Z1359,Z1359⟩,⟨(R Z2157 u44 44),(R Z5630 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2982,(R (R Z7196 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z715,Z4422,Z715,Z715⟩,⟨(R u29 Z1469 29),(R (R (R (R Z5187 u14 14) u60 60) u120 120) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,(R (R Z7450 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,Z7786,(R u1 Z91 1)⟩,⟨(R u88 Z1021 88),Z4704,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1736,Z5358,Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z6350,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3877,Z298,Z298⟩,⟨(R u88 Z1228 88),Z4991,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1953,Z5527,Z1953,Z1953⟩,⟨Z2757,(R (R Z6936 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z539,Z4227,Z539,Z539⟩,⟨Z1391,(R (R (R Z5112 u14 14) u60 60) u124 124),Z1391,Z1391⟩,⟨Z2181,Z5661,Z2181,Z2181⟩,⟨(R u127 Z3042 127),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4502 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1491 93),Z5220,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3399,(R (R Z7474 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),(R Z4915 u14 14),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1788,(R (R Z5405 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2586 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4110 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z5026 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1975,Z1975⟩,⟨Z2793,(R Z7060 u40 40),Z2793,Z2793⟩⟩,⟨⟨Z559,Z4278,Z559,Z559⟩,⟨Z1412,(R Z5136 u14 14),Z1412,Z1412⟩,⟨(R u108 Z2224 108),Z5700,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3199,(R (R Z7400 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨Z907,Z4548,Z907,Z907⟩,⟨(R u93 Z1531 93),Z5253,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,Z7496,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3543,Z7618,(R u65 Z30 65)⟩,⟨Z967,(R (R Z4612 u60 60) u124 124),Z967,Z967⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5287 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2485 u80 80),(R (R Z6042 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z189 u72 72),Z3767,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1135 88),Z4942,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1851,Z5459,Z1851,Z1851⟩,⟨Z2651,(R Z6810 u40 40),Z2651,Z2651⟩⟩,⟨⟨Z488,(R Z4162 u14 14),Z488,Z488⟩,⟨Z1347,(R Z5059 u14 14),Z1347,Z1347⟩,⟨(R u45 Z2095 45),(R Z5613 u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2934 113),(R Z7147 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u108 Z601 108),Z4363,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1447,(R (R (R Z5168 u14 14) u103 103) u120 120),Z1447,Z1447⟩,⟨(R u45 Z2297 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3279,(R (R Z7435 u16 16) u80 80),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R Z7743 u40 40),(R u65 Z64 65)⟩,⟨Z993,(R Z4680 u120 120),Z993,Z993⟩,⟨(R Z1655 u80 80),Z5315,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),(R (R (R Z6317 u16 16) u40 40) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3847,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u88 Z1178 88),Z4973,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u45 Z1885 45),Z5494,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2731 u125 125),(R Z6859 u40 40),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z507,Z4198,Z507,Z507⟩,⟨Z1369,(R (R (R Z5085 u14 14) u60 60) u124 124),Z1369,Z1369⟩,⟨(R Z2162 u44 44),(R (R Z5640 u60 60) u124 124),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2992,(R (R Z7201 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z721 u80 80),Z4434,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1473 29),Z5199,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z5791 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,(R (R Z7455 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3674,(R Z7808 u40 40),(R u1 Z102 1)⟩,⟨(R u88 Z1027 88),(R Z4716 u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1751,Z5368,Z1751,Z1751⟩,⟨(R u113 Z2553 113),(R Z6418 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z306 8),(R Z4050 u14 14),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z4999 u60 60) u124 124),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1960,Z5536,Z1960,Z1960⟩,⟨Z2770,(R (R Z6941 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z544,Z4236,Z544,Z544⟩,⟨Z1396,(R (R Z5119 u14 14) u103 103),Z1396,Z1396⟩,⟨Z2209,Z5675,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7304 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4519,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5231 u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2359 109),(R Z5821 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3427,(R (R Z7479 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3721,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1101,(R Z4919 u14 14),Z1101,Z1101⟩,⟨(R Z1813 u103 103),(R (R Z5415 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4116,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1321,(R Z5034 u103 103),Z1321,Z1321⟩,⟨Z1994,(R (R Z5574 u60 60) u124 124),Z1994,Z1994⟩,⟨(R u127 Z2831 127),(R (R Z7072 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z563,Z4308,Z563,Z563⟩,⟨Z1416,(R Z5142 u14 14),Z1416,Z1416⟩,⟨(R u108 Z2269 108),(R Z5713 u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3208 u125 125),(R (R Z7405 u16 16) u80 80),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z924,(R Z4560 u103 103),Z924,Z924⟩,⟨(R u93 Z1535 93),(R Z5260 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),(R Z5853 u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3496,Z7521,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35753 ok35753)
