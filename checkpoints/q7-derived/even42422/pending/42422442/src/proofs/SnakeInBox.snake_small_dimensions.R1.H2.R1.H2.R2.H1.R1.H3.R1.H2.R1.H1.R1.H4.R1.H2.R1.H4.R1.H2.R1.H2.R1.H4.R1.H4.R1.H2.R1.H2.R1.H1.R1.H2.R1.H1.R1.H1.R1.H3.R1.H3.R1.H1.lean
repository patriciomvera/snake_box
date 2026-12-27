import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s36715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9335178535360133824700) (lf 972878685722312742) (lf 57349)) (node (lf 105014031999119) (lf 123156980039726) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288703145) (lf 130852286586990) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 138004280311912) (lf 1728667) (lf 1728667))) (node (node (lf 11342520455) (lf 3260711) (lf 1099008065946943596) (lf 11342520455)) (node (lf 57727649128487) (lf 7822194189957278826520) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228243487) (lf 85221680873486) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 747672308155727880) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944596496403) (lf 3490133) (lf 15944596496403) (lf 15944596496403)) (node (lf 61027123601455) (lf 117658213859356) (lf 61027123601455) (lf 61027123601455)) (node (lf 7181279307) (lf 1130537656955863062) (lf 7181279307) (lf 7181279307)) (node (lf 62129722466349) (lf 9076861011850404134926) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6715326495144419672198) (lf 86871619387416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 95669054717996) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 138001057775664) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 1071947978161569824) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 118759604289584) (lf 1409392645)) (node (lf 53330676293657) (lf 112163071557696) (lf 53330676293657) (lf 53330676293657)) (node (lf 516139) (lf 137997836484616) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 1108013062084804712) (lf 15101305037) (lf 15101305037))) (node (node (lf 7453250302387237781643) (lf 3211569) (lf 9076897092324469669996) (lf 7453250302387237781643)) (node (lf 92919941079177) (lf 7896125281440327368728) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806208974138999439392) (lf 1071941932995690510) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 9003074085041038983332) (lf 1153022668803866632) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235091) (lf 3440993) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959233624260750) (lf 95668115193886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480331) (lf 127553751547936) (lf 15906480331) (lf 15906480331)) (node (lf 139104127393965) (lf 1062930883168043028) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31338296188937) (lf 95667980976156) (lf 31338296188937) (lf 31338296188937)) (node (lf 93696104730989123407855638) (lf 138550008840236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248573974) (lf 138005219033136) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664461493) (lf 118760543928352) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 7231862348606289805445) (lf 3195149) (lf 140753461166128) (lf 7231862348606289805445)) (node (lf 1026919682631073957) (lf 131956428636256) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2056371) (lf 1130537656016338952) (lf 2056371) (lf 2056371)) (node (lf 778271) (lf 1130538762373087342) (lf 778271) (lf 778271))) (node (node (lf 112710479093893) (lf 3522875) (lf 112710479093893) (lf 112710479093893)) (node (lf 7181033515) (lf 7822131141761518780444) (lf 7181033515) (lf 7181033515)) (node (lf 14295867589) (lf 1130504671472320532) (lf 14295867589) (lf 14295867589)) (node (lf 16040911047) (lf 118756651302924) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957885309074) (lf 3457387) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691421747) (lf 131951999451166) (lf 3691421747) (lf 3691421747)) (node (lf 1843405) (lf 1044925283906158628) (lf 1843405) (lf 1843405)) (node (lf 131957436268774) (lf 118757322522646) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7969822186296669536392) (lf 112160789856286) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651925142) (lf 9298239976024551850036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 1130538758749208632) (lf 14564384981) (lf 14564384981)) (node (lf 135805928128694) (lf 140753863868448) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 1153056756886061112) (lf 10134610055)) (node (lf 127004935774343) (lf 6420178589958019465240) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953559221) (lf 891797947766325260) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 738665108095631368) (lf 17248821469) (lf 17248821469))) (node (node (lf 96217938911367) (lf 3211591) (lf 96217938911367) (lf 96217938911367)) (node (lf 90673421184014633310388236) (lf 94568469331996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1908935) (lf 747682760361295894) (lf 1908935) (lf 1908935)) (node (lf 1080992019110461608) (lf 78068547059726) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87421443301523) (lf 3424633) (lf 87421443301523) (lf 87421443301523)) (node (lf 93089501971846011145191444) (lf 8264952085320225423400) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1089988771796639890) (lf 1130512369261789222) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419363565) (lf 9076861016248450646038) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85837127663781805736280084) (lf 138549740404776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 140750642962500) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 9002839860469435924516) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1106053) (lf 141303419248833) (lf 972886382303821862) (lf 1106053)) (node (lf 999903581552459926) (lf 100067638165556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7084382990303170461848) (lf 1130480481410842632) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1810525) (lf 138004682965102) (lf 1810525) (lf 1810525))) (node (node (lf 11342651529) (lf 3375405) (lf 1108016364713328750) (lf 11342651529)) (node (lf 31339370061861) (lf 94568200896536) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819292335) (lf 85221681004558) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 9002758780282980319240) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801122323) (lf 3424599) (lf 46732801122323) (lf 46732801122323)) (node (lf 61026049777679) (lf 6346436652957855711262) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 140747891458070) (lf 15772246155) (lf 15772246155)) (node (lf 110016382146554406048989228) (lf 675621310113693716) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551489900678) (lf 98966247473176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424759972) (lf 98967589650476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 138001997414448) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566579) (lf 127550328537120) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 127557845188656) (lf 4630683653)) (node (lf 29140078338053) (lf 131954281152576) (lf 29140078338053) (lf 29140078338053)) (node (lf 94905178124558540946620442) (lf 1130511267736879112) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 1071986464089030764) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217674763) (lf 3424565) (lf 1153056760509939822) (lf 42334217674763)) (node (lf 101716168319113) (lf 8855392002071987912728) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231151800) (lf 1130538755930636302) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 1071975467697684488) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321931657349) (lf 3539297) (lf 86321931657349) (lf 86321931657349)) (node (lf 62125695688745) (lf 7822284265248361283614) (lf 62125695688745) (lf 62125695688745)) (node (lf 13758931085) (lf 17181138976) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368015970476) (lf 1062968269248233492) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 84122774184073) (lf 116558702215196) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 116559910174766) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1130511270958104632) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980596) (lf 129756868476960) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2617319431) (lf 3178773) (lf 1044953873154637880) (lf 2617319431)) (node (lf 1368103) (lf 1966192) (lf 1368103) (lf 1368103)) (node (lf 9224227824150015983770) (lf 140754333794312) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123160269340830) (lf 140754334679156) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 918820095354028164) (lf 3440961) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11745452171) (lf 6346436651858344083484) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276964839556) (lf 1130512368053829652) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15503777959) (lf 118756651433996) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 6715389554328785485864) (lf 12282405043) (lf 12282405043)) (node (lf 16107962572) (lf 1071946881670430756) (lf 16107962572) (lf 16107962572)) (node (lf 131957436235950) (lf 9076626829067826954262) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 237595) (lf 138549069316126) (lf 237595) (lf 237595)) (node (lf 1515577) (lf 9298023804341949300790) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 118760410406980) (lf 14564384921) (lf 14564384921)) (node (lf 7986913385) (lf 972868789983297572) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13355901063) (lf 3473695) (lf 9076861041537218084932) (lf 13355901063)) (node (lf 819750800968704134) (lf 8855148807692109463576) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12685058221) (lf 1044920335097200652) (lf 12685058221) (lf 12685058221)) (node (lf 1594336947366314084) (lf 118756382867464) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 95668115988618) (lf 3457357) (lf 95668115988618) (lf 95668115988618)) (node (lf 95119232770189) (lf 9297978754052024352796) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777861) (lf 1130504671606538262) (lf 1777861) (lf 1777861)) (node (lf 15906726091) (lf 1107963581577822222) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985504407) (lf 3539321) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973740197) (lf 8264961092519480180776) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327672045637) (lf 1130531060959739942) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248952559) (lf 1153055655092715542) (lf 17248952559) (lf 17248952559))) (node (node (lf 846763051944411276) (lf 100067101294636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3825639449) (lf 9298167936022699835476) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608356753915930) (lf 1044943975603830854) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347516) (lf 1062968270321975332) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204359) (lf 141303352131776) (lf 140751985229862) (lf 1204359)) (node (lf 35736342749213) (lf 138550545711156) (lf 35736342749213) (lf 35736342749213)) (node (lf 864792845495894168) (lf 698140414741495816) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321693) (lf 138005219836022) (lf 6510321693) (lf 6510321693))) (node (node (lf 2885804043) (lf 3506477) (lf 140753998905462) (lf 2885804043)) (node (lf 57728185999397) (lf 7084360455804573614104) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581121) (lf 1130511268139532302) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 118756382998536) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801155093) (lf 3359067) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384971407) (lf 92369580261406) (lf 131403384971407) (lf 131403384971407)) (node (lf 42336231399437) (lf 91269867290656) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 81367081943060) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13745439023113) (lf 116558433779736) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 7822338316140471222316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 138004279394352) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852564533) (lf 17180262432) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11074084997) (lf 3211529) (lf 135254426697776) (lf 11074084997)) (node (lf 99517413531813) (lf 131955086458956) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548443) (lf 138003205914632) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 1108015261108060268) (lf 16980353181) (lf 16980353181))) (node (node (lf 9887652997285959254020) (lf 3424567) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 828755251310133384) (lf 9298122867041077215256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 140750441906360) (lf 1130485979774369812) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798663) (lf 1153049057083326472) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108257235077) (lf 3342691) (lf 117108257235077) (lf 117108257235077)) (node (lf 62126769446957) (lf 7822338308443889827870) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449698375) (lf 90170355744804) (lf 7449698375) (lf 7449698375)) (node (lf 7584211051) (lf 9076870022348193775636) (lf 7584211051) (lf 7584211051))) (node (node (lf 119307280507017) (lf 138548935098396) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107859607) (lf 7822284277342989189172) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 138003206307896) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 17181638688) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764852231) (lf 3277079) (lf 1108004267937939512) (lf 4764852231)) (node (lf 10847144912193109426215) (lf 6346382606463792283672) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 4362575901) (lf 85221546655756) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348640) (lf 6789068426640514777096) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 918828892453707908) (lf 3547567) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 59926672416811) (lf 7084306414808068325404) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503909063) (lf 1130531059751780372) (lf 15503909063) (lf 15503909063)) (node (lf 7047274537) (lf 1044953870201847820) (lf 7047274537) (lf 7047274537))) (node (node (lf 47830836371475) (lf 3506545) (lf 47830836371475) (lf 47830836371475)) (node (lf 16308953267) (lf 9297933724652820332584) (lf 16308953267) (lf 16308953267)) (node (lf 7718232147) (lf 140748495478820) (lf 7718232147) (lf 7718232147)) (node (lf 62129856946225) (lf 1044953870872936470) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302683) (lf 98967321215016) (lf 1302683) (lf 1302683)) (node (lf 3825655861) (lf 123157516910646) (lf 3825655861) (lf 3825655861)) (node (lf 15101272217) (lf 1062957274601717828) (lf 15101272217) (lf 15101272217)) (node (lf 206716105818168) (lf 1153012775078117412) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 9740061028098481635332) (lf 3178789) (lf 140751985492038) (lf 9740061028098481635332)) (node (lf 1035927981531652230) (lf 6715371531134182948888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16980091053) (lf 1071941932861472780) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 6125057697579801018376) (lf 1925351) (lf 1925351))) (node (node (lf 1543675923) (lf 3408207) (lf 1543675923) (lf 1543675923)) (node (lf 1062952877763674276) (lf 9298023790048298139676) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14564237449) (lf 1130512368188047382) (lf 14564237449) (lf 14564237449)) (node (lf 9224444023324234301610) (lf 140747018207246) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782161559) (lf 3391869) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702322573477) (lf 9298077839840896450600) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879316) (lf 1130534359494672422) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248952553) (lf 118758261948448) (lf 17248952553) (lf 17248952553))) (node (node (lf 8117414155484147122316) (lf 123156845821996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3825541145) (lf 138552693194836) (lf 3825541145) (lf 3825541145)) (node (lf 2056413) (lf 1071965573368102982) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 1153049058962374692) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 872488965) (lf 3195139) (lf 9003083055948826001446) (lf 872488965)) (node (lf 53330676293663) (lf 116560447045686) (lf 53330676293663) (lf 53330676293663)) (node (lf 499755) (lf 1130493675550572552) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 1071984265065775208) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624254603) (lf 3457327) (lf 1153055660595642472) (lf 13624254603)) (node (lf 57727649128457) (lf 8855301930079440338968) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806208975238779568176) (lf 138003205963790) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 972878683709046792) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840614172431630340) (lf 3490139) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1071961176664260774) (lf 8855211861385427648542) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12249052438445024641036) (lf 108862053597216) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057627309) (lf 1107966880112705556) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31337759301641) (lf 1245208) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424767508519) (lf 9298113870836938735660) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232641372183) (lf 138004682096688) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664576213) (lf 140749836845088) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 1108015258624950320) (lf 13221601413)) (node (lf 99517413499013) (lf 131955623329876) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564827) (lf 1130533257969762312) (lf 1564827) (lf 1564827)) (node (lf 794719) (lf 140754334613612) (lf 794719) (lf 794719))) (node (node (lf 95118293049483) (lf 3277113) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044936279962468488) (lf 138548666662936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1459212463857246212) (lf 1130494775867523092) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16577798375) (lf 666609713886167052) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136348821) (lf 3309929) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124826914795126824) (lf 116558836432926) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 7449665551) (lf 891802896575283236) (lf 7449665551) (lf 7449665551)) (node (lf 7449960495) (lf 118757322391574) (lf 7449960495) (lf 7449960495))) (node (node (lf 119309428007049) (lf 95668115193886) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968418967) (lf 112162266251316) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076770979996205891734) (lf 1130533261190987832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805995245751) (lf 140753326932000) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 1153049060304551992) (lf 9597689991)) (node (lf 100617059377319) (lf 8855139800492854706200) (lf 100617059377319) (lf 100617059377319)) (node (lf 8389107765) (lf 85221546786828) (lf 8389107765) (lf 8389107765)) (node (lf 15101321433) (lf 6789077433839769534472) (lf 15101321433) (lf 15101321433))) (node (node (lf 2080497671) (lf 3260741) (lf 2080497671) (lf 2080497671)) (node (lf 59926672416781) (lf 6715389547731715719196) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564253893) (lf 1130538756333289492) (lf 14564253893) (lf 14564253893)) (node (lf 15638257833) (lf 9076861010750892507148) (lf 15638257833) (lf 15638257833))) (node (node (lf 84022336846697872777953286) (lf 3211639) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 95668786282536) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1130504672680280102) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171696) (lf 1108004265656238102) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 18143888187405) (lf 116559507521576) (lf 18143888187405) (lf 18143888187405)) (node (lf 31339772715033) (lf 112163071557696) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 1098986071620747332) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 1098968476816900132) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1188972293469052934) (lf 3326245) (lf 1099005866923688040) (lf 1188972293469052934)) (node (lf 22542605918217) (lf 9297915701458217795608) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592303) (lf 1107970729880502284) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3195219) (lf 12013723795) (lf 12013723795)) (node (lf 1062952877763625100) (lf 112160655638556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15638143113) (lf 1062934734277804054) (lf 15638143113) (lf 15638143113)) (node (lf 68726792478765) (lf 1098997065864609806) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100615985488007) (lf 3506557) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702859493557) (lf 9298239969427482083368) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007239381) (lf 1130538757541249062) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577896691) (lf 91262686642208) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664234464075638292494) (lf 98967723868206) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 101717107974297) (lf 85221681618958) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 1107994370387132486) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 1044926379994775590) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 90119) (lf 141304224686305) (lf 8560118003799113007142) (lf 90119)) (node (lf 122606218043535) (lf 131953073193006) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288703129) (lf 138005084799003) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 129756868862060) (lf 2056395) (lf 2056395))) (node (node (lf 92919001325701) (lf 3309863) (lf 1108015265201700972) (lf 92919001325701)) (node (lf 31338833174537) (lf 7895981166252251250712) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575607) (lf 738675560569667598) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 6789149491433807593480) (lf 7315693637) (lf 7315693637))) (node (node (lf 29138736029715) (lf 3539285) (lf 29138736029715) (lf 29138736029715)) (node (lf 61026184060943) (lf 9298239962830412316700) (lf 61026184060943) (lf 61026184060943)) (node (lf 614411) (lf 1107967979960582166) (lf 614411) (lf 614411)) (node (lf 68726792429645) (lf 9076870019049658892302) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7895918115861830975622) (lf 92369177608216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460773) (lf 7527082324569524437036) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330671253) (lf 107762541953072) (lf 121510330671253) (lf 121510330671253)) (node (lf 16309182643) (lf 1107976775717404704) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 1044936275599491120) (lf 2483134469)) (node (lf 10625612834976808796184) (lf 116561118134336) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 516123) (lf 828747552714588168) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 1130538761970434152) (lf 16980386013) (lf 16980386013))) (node (node (lf 1155085) (lf 3244337) (lf 1153055660864077932) (lf 1155085)) (node (lf 128104447402149) (lf 8855355973274968883224) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744825) (lf 1071934784895041550) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 972886380290555912) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 3473761) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622125) (lf 7084369466302363254814) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980237) (lf 138004279394336) (lf 13758980237) (lf 13758980237)) (node (lf 9298240007368016167116) (lf 972878684514353172) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330428900450345598996) (lf 98966515908636) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104703966975552176150) (lf 98967723868206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 17181138992) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664330421) (lf 1107994367903711264) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1105927) (lf 3244301) (lf 140753863868464) (lf 1105927)) (node (lf 1026915284316102788) (lf 138553498501216) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1400987) (lf 1107970729612066824) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 140753461534830) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552835717) (lf 3350935) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468587) (lf 8855148809891132719132) (lf 11745468587) (lf 11745468587)) (node (lf 14295801989) (lf 882790749048438804) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 1062926485121400844) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230218758660702340) (lf 3244397) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187603) (lf 138549069316126) (lf 3557187603) (lf 3557187603)) (node (lf 1974477) (lf 1130531060825522212) (lf 1974477) (lf 1974477)) (node (lf 1080995317913796782) (lf 1107967979624464406) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 972878684850667656) (lf 116558836432926) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076626847213796245654) (lf 131953475846196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764505) (lf 140754334187576) (lf 119311441764505) (lf 119311441764505)) (node (lf 1112522164304265398) (lf 140753998102560) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 1044953873959944260) (lf 11208351879)) (node (lf 100617059360903) (lf 7084261376612771282968) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559213) (lf 1130512367516958732) (lf 12953559213) (lf 12953559213)) (node (lf 17248821465) (lf 747672307484590088) (lf 17248821465) (lf 17248821465))) (node (node (lf 783713206178758790) (lf 3293511) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 90673421238059478307651596) (lf 95667980976156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630345) (lf 1130494776001740822) (lf 1630345) (lf 1630345)) (node (lf 7449976939) (lf 828740400520101902) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834835) (lf 3449251) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025198314593337380) (lf 9297969753449839362088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 118758397141030) (lf 1744981) (lf 1744981)) (node (lf 16175194349) (lf 1153051257046138902) (lf 16175194349) (lf 16175194349))) (node (node (lf 85837127663781805736280076) (lf 1376296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362543157) (lf 138551351017536) (lf 4362543157) (lf 4362543157)) (node (lf 1007711) (lf 140754334285892) (lf 1007711) (lf 1007711)) (node (lf 2056427) (lf 1153022670682914852) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1138821) (lf 141304157569248) (lf 8560181054193896308774) (lf 1138821)) (node (lf 999903581552459918) (lf 105565196386356) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845495992488) (lf 698136016694919176) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321749) (lf 134154915373172) (lf 6510321749) (lf 6510321749))) (node (node (lf 756688309476966532) (lf 3391789) (lf 140753462034542) (lf 756688309476966532)) (node (lf 26940786647049) (lf 7084333434206809341976) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819292319) (lf 828747553117241358) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 9076545756577952743432) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004497941) (lf 3473751) (lf 29139004497941) (lf 29139004497941)) (node (lf 91277957943850287122169870) (lf 6715371534432717832222) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128656552321162) (lf 140747555692566) (lf 128656552321162) (lf 128656552321162)) (node (lf 132507057873069) (lf 6789077440436839301140) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7896026205551422750854) (lf 100065759117336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424759956) (lf 7084369473998944649260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 14496784432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679221) (lf 129749620228128) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 129756868476976) (lf 4630814725)) (node (lf 55528894341157) (lf 138551351017536) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564861) (lf 891797947497889800) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 1130534364192292972) (lf 14832803997) (lf 14832803997))) (node (node (lf 24740957888517) (lf 3522869) (lf 1153056760912593012) (lf 24740957888517)) (node (lf 128105521160357) (lf 9298113859841822457880) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231151800) (lf 140747891392526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 1108004264716713992) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339658901) (lf 3162467) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446959) (lf 8855301933377975222302) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480269) (lf 17181925408) (lf 15906480269) (lf 15906480269)) (node (lf 9298226494919463764140) (lf 1098997066267262996) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094462613) (lf 117658213859356) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669491) (lf 117659421818926) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415255) (lf 891813891691561016) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513849524) (lf 130856380121120) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4764803079) (lf 3195157) (lf 1062968271664152632) (lf 4764803079)) (node (lf 30239724216359) (lf 2064508) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548349) (lf 698136016963354636) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 140753998405750) (lf 1843297) (lf 1843297))) (node (node (lf 918828891447050372) (lf 3473729) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15772016811) (lf 6420223628153316507676) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 118757658886164) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1044912086343614476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238650343447) (lf 3441009) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 7084324435803647606824) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1098968479434702884) (lf 1728595) (lf 1728595)) (node (lf 131407344877742) (lf 1153022669743390742) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 253979) (lf 1294366) (lf 253979) (lf 253979)) (node (lf 35737953558581) (lf 105565330604086) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272277) (lf 138003206406212) (lf 15101272277) (lf 15101272277)) (node (lf 7986913337) (lf 8560036937906308562980) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 1044953874094161990) (lf 13356032135)) (node (lf 1035927981531660455) (lf 9297870665461944008728) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12685058205) (lf 1130531059214909452) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 1044909887320227848) (lf 1892581) (lf 1892581))) (node (node (lf 95668115988614) (lf 3490125) (lf 95668115988614) (lf 95668115988614)) (node (lf 103915460010125) (lf 100066027552796) (lf 103915460010125) (lf 103915460010125)) (node (lf 1908933) (lf 882790749182656534) (lf 1908933) (lf 1908933)) (node (lf 15906726059) (lf 140747018076174) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973740181) (lf 8855256902879259574312) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995510293) (lf 1062940781927301158) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419347177) (lf 747687700647411744) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 990878240020267148) (lf 105564659515436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953443865) (lf 123159530176596) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827037) (lf 1130531063107223622) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675216444) (lf 1108004266595762212) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204363) (lf 1157563658807279808) (lf 9003056034351061729318) (lf 1204363)) (node (lf 53328528793629) (lf 1474612) (lf 53328528793629) (lf 53328528793629)) (node (lf 864792845361676440) (lf 1130485978969063432) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241820749) (lf 17181925592) (lf 6241820749) (lf 6241820749))) (node (node (lf 80396297311661228071944203) (lf 3522861) (lf 9076861061328427384936) (lf 80396297311661228071944203)) (node (lf 57727112224777) (lf 7084369463003828371480) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738221944865) (lf 891797947900542990) (lf 35738221944865) (lf 35738221944865)) (node (lf 15638241445) (lf 1044909887320358920) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004465157) (lf 3391835) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015105872015) (lf 7084324430306089467934) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710733) (lf 137999849668640) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057823917) (lf 828743699054985236) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759301653) (lf 123155503644696) (lf 31337759301653) (lf 31337759301653)) (node (lf 1499191) (lf 7896125292435443646508) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 129752774836272) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 118759604289568) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221568645) (lf 3227913) (lf 17181638704) (lf 13221568645)) (node (lf 95119098552453) (lf 138552156323916) (lf 95119098552453) (lf 95119098552453)) (node (lf 2056381) (lf 1044920334828765192) (lf 2056381) (lf 2056381)) (node (lf 9298167940976408625308) (lf 1108015258960576620) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 9887797112474035109892) (lf 3473719) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1044936279962468516) (lf 117657945423896) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1613893) (lf 85222083526676) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 9076861008551869251592) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136316053) (lf 3178857) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446953) (lf 9298077834343338311710) (lf 62126769446953) (lf 62126769446953)) (node (lf 5033746447) (lf 137999715532836) (lf 5033746447) (lf 5033746447)) (node (lf 62129856929839) (lf 1153055654958497812) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 119309428007063) (lf 1277980) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669479) (lf 9298023803242437673012) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1044936279022436408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 1108013059601661984) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2617434119) (lf 3424537) (lf 140751985377336) (lf 2617434119)) (node (lf 10847144907794660253702) (lf 7084252369413516525592) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8389140541) (lf 738675560435449868) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348640) (lf 972858892499451912) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 1171471) (lf 3178821) (lf 1171471) (lf 1171471)) (node (lf 59926403964941) (lf 7822176177757792567324) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430036103) (lf 1071941933398343700) (lf 14430036103) (lf 14430036103)) (node (lf 7584161893) (lf 1062968268711362572) (lf 7584161893) (lf 7584161893))) (node (node (lf 47832446984211) (lf 3178869) (lf 47832446984211) (lf 47832446984211)) (node (lf 16308920467) (lf 94569274638376) (lf 16308920467) (lf 16308920467)) (node (lf 12470512451469814947858) (lf 91269867372582) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 62129856913457) (lf 1062968269382451222) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269907) (lf 100066832859176) (lf 1269907) (lf 1269907)) (node (lf 35737953558569) (lf 131953610063926) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008925627905638552) (lf 1130533261996294212) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 206716105719864) (lf 828752495148138532) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 1188963496369373188) (lf 3195173) (lf 9076861042636729712710) (lf 1188963496369373188)) (node (lf 1384489) (lf 7084306412609045069848) (lf 1384489) (lf 1384489)) (node (lf 16980091037) (lf 1130534357749841932) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 738665108900970504) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3457359) (lf 10134659219) (lf 10134659219)) (node (lf 1062944631225090188) (lf 105563585773596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1908953) (lf 138003206029334) (lf 1908953) (lf 1908953)) (node (lf 1941613) (lf 972878684111699982) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322573461) (lf 9298113868637915480104) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 1098969578946330662) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153054011731837160) (lf 1044925280483049504) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1302559) (lf 131952938975276) (lf 1302559) (lf 1302559)) (node (lf 94298575369917379513745432) (lf 138553498501216) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1810587) (lf 1130534361642156102) (lf 1810587) (lf 1810587)) (node (lf 141304224719037) (lf 9076861023945032040484) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 9076870032243798425638) (lf 1409359877)) (node (lf 35736342732825) (lf 123157516910646) (lf 35736342732825) (lf 35736342732825)) (node (lf 499739) (lf 747682759421771784) (lf 499739) (lf 499739)) (node (lf 6241755165) (lf 1130534363923857512) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476787339) (lf 3506479) (lf 1153056760107286632) (lf 11476787339)) (node (lf 57728185999369) (lf 9298023787849274884120) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568160) (lf 1044920335231418382) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 8560117987306438590472) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371454885892) (lf 3318163) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1071952929991475342) (lf 9297933719155262193694) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12249124496039062568972) (lf 138001997414432) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127590605) (lf 140747420729364) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 18143619751945) (lf 86871887822876) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 116559775957036) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 134150821412912) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 118760409694240) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074183301) (lf 3391755) (lf 140753326932016) (lf 11074183301)) (node (lf 125906229502117) (lf 138552693194836) (lf 125906229502117) (lf 125906229502117)) (node (lf 2056383) (lf 1071941932593037320) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 1099009161364930670) (lf 6510338079) (lf 6510338079))) (node (node (lf 112710479093899) (lf 3359035) (lf 112710479093899) (lf 112710479093899)) (node (lf 1044936279962452104) (lf 6198817663272125448220) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1459221259950268420) (lf 85222083657748) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 15638257863) (lf 1153003977374351372) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136283269) (lf 3342697) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124835161333678120) (lf 117658348077086) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1504262754990112838) (lf 1130512369127571492) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 7449927727) (lf 140747554947094) (lf 7449927727) (lf 7449927727))) (node (node (lf 828746454143238280) (lf 98966650126366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968320663) (lf 8265096207105371308084) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 1071957876786708536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 1108016358136594464) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 9076861034940148318264) (lf 10134560903)) (node (lf 96218610196615) (lf 9297861658262689251352) (lf 96218610196615) (lf 96218610196615)) (node (lf 4094009373) (lf 137998104920076) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490649) (lf 972859992011096072) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 3154370575) (lf 3293509) (lf 3154370575) (lf 3154370575)) (node (lf 59926403915789) (lf 7527046286976412385308) (lf 59926403915789) (lf 59926403915789)) (node (lf 15637995717) (lf 140754333892628) (lf 15637995717) (lf 15637995717)) (node (lf 132506789388457) (lf 9076870017950147264524) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 84023517438318590189256710) (lf 3252619) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64325255864357) (lf 6715425583125804515368) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 882796796832153638) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662138928) (lf 140751985098774) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 33537319477261) (lf 117659019165736) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825655849) (lf 9298113881832055013440) (lf 3825655849) (lf 3825655849)) (node (lf 1007709) (lf 1130537660042870852) (lf 1007709) (lf 1007709)) (node (lf 1007731) (lf 140748494602276) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1188972293469052932) (lf 3162407) (lf 1108013066178445416) (lf 1188972293469052932)) (node (lf 57727112241189) (lf 92369177608216) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592287) (lf 1130538755796418572) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 9002749773083725561864) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161207443) (lf 3375445) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 9298113862040845713436) (lf 1433647) (lf 1433647)) (node (lf 1044953874094915720) (lf 1130533258909286422) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 62129722662989) (lf 1108004265119367182) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 118208171532423) (lf 3539325) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973625493) (lf 131952670539816) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 140748629696550) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662547) (lf 828753594659684384) (lf 16443662547) (lf 16443662547))) (node (node (lf 86441664369572614550798358) (lf 100067235512366) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288719529) (lf 91269867986982) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826971) (lf 1130538759688732742) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 1071947978161651750) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 155659) (lf 141304224686273) (lf 9076626837863919976486) (lf 155659)) (node (lf 855771350710796430) (lf 138550143057966) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101716973658265) (lf 135250333098102) (lf 101716973658265) (lf 101716973658265)) (node (lf 1663131) (lf 138004548747372) (lf 1663131) (lf 1663131))) (node (node (lf 10268778629) (lf 3326247) (lf 140753327816812) (lf 10268778629)) (node (lf 57728185999399) (lf 8855211858086892765208) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575599) (lf 747682759824424974) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 972868788104249352) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004465171) (lf 3359063) (lf 29139004465171) (lf 29139004465171)) (node (lf 25841409253391) (lf 131951865233436) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 1130538756467507222) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 1153052356020912142) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026205551489900690) (lf 94568200896536) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702322458773) (lf 8855247897879028072492) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 138001863180336) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 140748628738080) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 118760409694256) (lf 4630618117)) (node (lf 1351717) (lf 117660629778496) (lf 1351717) (lf 1351717)) (node (lf 1007679) (lf 1130504670667014152) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 140753058881640) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957888523) (lf 3375413) (lf 1153056760375722092) (lf 24740957888523)) (node (lf 101716168335497) (lf 9298077831044803428376) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197728441) (lf 1130534357884059662) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449944167) (lf 1044953869933412360) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670547) (lf 3490145) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695688749) (lf 100066161770526) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871693) (lf 130852286480416) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 1153022669609173012) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330428896601853558792) (lf 100066027552796) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407757334) (lf 100067235512366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 17181925424) (lf 122610110881943) (lf 122610110881943)) (node (lf 134705544077493) (lf 140750776483872) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 972885284000137272) (lf 1006706695)) (node (lf 1026919682362613892) (lf 1835104) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 2056363) (lf 1130538755527983112) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 140754334629998) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552966797) (lf 3375425) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234443) (lf 9297870667660967264284) (lf 11611234443) (lf 11611234443)) (node (lf 15369543813) (lf 1130511268542185492) (lf 15369543813) (lf 15369543813)) (node (lf 16577781959) (lf 140746883858444) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957683957892) (lf 3309933) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7717953587) (lf 6420241649148895789096) (lf 7717953587) (lf 7717953587)) (node (lf 16175079629) (lf 1062939682415673380) (lf 16175079629) (lf 16175079629)) (node (lf 1080995317913796782) (lf 972878684648570902) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 972878684850651272) (lf 123155906297886) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651826838) (lf 138550545711156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 891820488761327684) (lf 15101272279) (lf 15101272279)) (node (lf 135805122822326) (lf 747687701318516772) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 1062968272469459012) (lf 13355835527)) (node (lf 127005875364007) (lf 7526983234382605828120) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559197) (lf 118757658820620) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 74770012176392) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 86871016292486) (lf 3342663) (lf 86871016292486) (lf 86871016292486)) (node (lf 90673421238057828838834188) (lf 7084369465202851627036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143175) (lf 85222217875478) (lf 15638143175) (lf 15638143175)) (node (lf 109412288176133265261412394) (lf 118756785520654) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118207768879251) (lf 3473785) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593337364) (lf 98967321215016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 138003206160422) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419363561) (lf 9076870023447705403414) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 85837127663780156267462668) (lf 95669054717996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 31339638497305) (lf 131955086458956) (lf 31339638497305) (lf 31339638497305)) (node (lf 680011) (lf 118760544624710) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 972886382169604132) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204357) (lf 141304157569216) (lf 1044953871946678310) (lf 1204357)) (node (lf 8191210140077751713934) (lf 112162266251316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845495992472) (lf 698139315229851656) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321741) (lf 138005085618292) (lf 6510321741) (lf 6510321741))) (node (node (lf 1138699) (lf 3440941) (lf 1108019663248212084) (lf 1138699)) (node (lf 57727649128485) (lf 95667712540696) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819226783) (lf 1130504671069667342) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 1153012773199069192) (lf 15906709733) (lf 15906709733))) (node (node (lf 46731190542357) (lf 3490135) (lf 46731190542357) (lf 46731190542357)) (node (lf 96218744414351) (lf 7084306415907579953182) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 140754333909014) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 972859992816402452) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 100067101294636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 16846094384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566549) (lf 130849266073632) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 130856380121136) (lf 9463472261)) (node (lf 10773348923201055662084) (lf 1572928) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1548467) (lf 1130512367248523272) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 1130537662727225452) (lf 16980353229) (lf 16980353229))) (node (node (lf 42333143932933) (lf 3359031) (lf 42333143932933) (lf 42333143932933)) (node (lf 128104447385737) (lf 116558433779736) (lf 128104447385737) (lf 128104447385737)) (node (lf 140750441922748) (lf 140747018821646) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927751) (lf 140751984984072) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108525703317) (lf 3195235) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416605737) (lf 9298023791147809767454) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886822541) (lf 747687708499165220) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 140751985082388) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 119307280507029) (lf 123155772080156) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091751) (lf 138550143057966) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 1130512370469748792) (lf 118211661586583) (lf 118211661586583)) (node (lf 1103514964915290292) (lf 134154915053600) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1543626759) (lf 3277077) (lf 1071975470918910008) (lf 1543626759)) (node (lf 56628540203047) (lf 5829873772398985314328) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362575925) (lf 698139315498287116) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818524) (lf 140754334695542) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 918828892453707914) (lf 3506497) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15771984011) (lf 6641584557038233780252) (lf 15771984011) (lf 15771984011)) (node (lf 5839052807) (lf 138003206012948) (lf 5839052807) (lf 5839052807)) (node (lf 1908841) (lf 1107962482066325516) (lf 1908841) (lf 1908841))) (node (node (lf 47830836387863) (lf 3457393) (lf 47830836387863) (lf 47830836387863)) (node (lf 16308936883) (lf 7527046293573482151976) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 1107975678689460260) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 1153029266813255702) (lf 1974385) (lf 1974385))) (node (node (lf 221195) (lf 94569274638376) (lf 221195) (lf 221195)) (node (lf 31339772813353) (lf 116560447045686) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622493337) (lf 1044942876092203076) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986815033) (lf 9002758795676143108132) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 1062968272603676742) (lf 7305658333200028598407)) (node (lf 1035923583082487942) (lf 86871619387416) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16980091061) (lf 1062934733606715404) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1107960283042938888) (lf 1925349) (lf 1925349))) (node (node (lf 783713206178758790) (lf 3539277) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130303739076749) (lf 7822284264148849655836) (lf 130303739076749) (lf 130303739076749)) (node (lf 1613961) (lf 1130511268676403222) (lf 1613961) (lf 1613961)) (node (lf 16040943819) (lf 1153011674090078222) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615582834823) (lf 3219847) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702591025331) (lf 100066832859176) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 1130533259983028262) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177961) (lf 90163174998048) (lf 16175177961) (lf 16175177961))) (node (node (lf 990895282651873428) (lf 112161729380396) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543145) (lf 9298239993616737894484) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 1062958374113345606) (lf 1810643) (lf 1810643)) (node (lf 14020088513050138345532) (lf 140751985213476) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 80273610948740) (lf 3162371) (lf 1153049059096592422) (lf 80273610948740)) (node (lf 35736342749209) (lf 105565330604086) (lf 35736342749209) (lf 35736342749209)) (node (lf 516157) (lf 85221278220296) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 1062977065811017832) (lf 8389369941) (lf 8389369941))) (node (node (lf 9597722763) (lf 3359023) (lf 1153051262549065832) (lf 9597722763)) (node (lf 31339370061833) (lf 100065759117336) (lf 31339370061833) (lf 31339370061833)) (node (lf 35737953509409) (lf 1130512367651176462) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443613413) (lf 1098953083654111240) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801187861) (lf 3440987) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384938639) (lf 7527046288075924013086) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 10402267168) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 118757188173844) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 18143619768329) (lf 131951596797976) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772796951) (lf 9298077842039919706156) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003847) (lf 138004547862576) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329169461) (lf 1044936275599491104) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000375941) (lf 3260681) (lf 1099005860212703280) (lf 10000375941)) (node (lf 125905692598437) (lf 1671244) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564851) (lf 1130531058946473992) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 1130538762238869612) (lf 1826911) (lf 1826911))) (node (node (lf 9887797121270128132100) (lf 3506487) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1044928033423917192) (lf 9298239960631389061144) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 55531042086981) (lf 738675560972320788) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 9003083039456151584776) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626117) (lf 3211625) (lf 99516339626117) (lf 99516339626117)) (node (lf 11215908654132681343016) (lf 112160789856286) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449862215) (lf 828752501791981604) (lf 7449862215) (lf 7449862215)) (node (lf 7584211047) (lf 82466593570838) (lf 7584211047) (lf 7584211047))) (node (node (lf 101715094446217) (lf 92369580261406) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669463) (lf 8855355988668131672116) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 1130531062167699512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 140753058463776) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4764917767) (lf 3490073) (lf 8781695115361749106744) (lf 4764917767)) (node (lf 10847144912192706764806) (lf 7526974227183351070744) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4094074925) (lf 1130493675819008012) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818464) (lf 1153002877594271752) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 25840603750411) (lf 3195205) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941055082509) (lf 9297915703657241051164) (lf 26941055082509) (lf 26941055082509)) (node (lf 126458200121478) (lf 1130534358286712852) (lf 126458200121478) (lf 126458200121478)) (node (lf 7584161833) (lf 140751985016844) (lf 7584161833) (lf 7584161833))) (node (node (lf 47830836371463) (lf 3195253) (lf 47830836371463) (lf 47830836371463)) (node (lf 1089971177462849682) (lf 6641611585233067819048) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14430150867) (lf 137999849750566) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695729) (lf 1071975468637208598) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269899) (lf 105564391079976) (lf 1269899) (lf 1269899)) (node (lf 35737953558553) (lf 138550679928886) (lf 35737953558553) (lf 35737953558553)) (node (lf 778333) (lf 1071964473856475204) (lf 778333) (lf 778333)) (node (lf 206715971502136) (lf 118758262046756) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 1188972292462395396) (lf 3227941) (lf 1062977069904658536) (lf 1188972292462395396)) (node (lf 26940786663461) (lf 7822176175558769311768) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564735) (lf 1098963530625744908) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 6789140484234552836104) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3490127) (lf 12013707411) (lf 12013707411)) (node (lf 1062952877763674252) (lf 7822338307344378200092) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1777801) (lf 1044920335768289302) (lf 1777801) (lf 1777801)) (node (lf 62129722712141) (lf 9002839848374808018958) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 118208171532435) (lf 3441021) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447589) (lf 116559507521576) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 1130537658029604902) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 1062939679260966944) (lf 1990771) (lf 1990771))) (node (node (lf 18144022421519) (lf 138550008840236) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115288719541) (lf 138554572243056) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 1098987171132375110) (lf 1827027) (lf 1827027)) (node (lf 141304224653533) (lf 828753594659766310) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 2483101701) (lf 3260675) (lf 1153052357631524902) (lf 2483101701)) (node (lf 53328528777241) (lf 138550679928886) (lf 53328528777241) (lf 53328528777241)) (node (lf 1007677) (lf 1130494775062216712) (lf 1007677) (lf 1007677)) (node (lf 8389369885) (lf 1099005862830047336) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624270987) (lf 3522863) (lf 9076870070726705397868) (lf 13624270987)) (node (lf 89464347826477860678565896) (lf 105563317338136) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 11806208975238779502624) (lf 1130531059349127182) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443547813) (lf 8781478916191355863048) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657363) (lf 3375457) (lf 86321931657363) (lf 86321931657363)) (node (lf 1071961176664260750) (lf 94568603549726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12249124504285601153036) (lf 14496784416) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127590573) (lf 738671705970737172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31338296188949) (lf 92369446043676) (lf 31338296188949) (lf 31338296188949)) (node (lf 65424633159703) (lf 117659287601196) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672278) (lf 138005084799024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 134706483601589) (lf 1107993268392067104) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221666949) (lf 3522827) (lf 1099009158747635760) (lf 13221666949)) (node (lf 125905692565637) (lf 1736788) (lf 125905692565637) (lf 125905692565637)) (node (lf 1466539) (lf 1130534357481406472) (lf 1466539) (lf 1466539)) (node (lf 778327) (lf 1130537662861443182) (lf 778327) (lf 778327))) (node (node (lf 112711552835723) (lf 3391803) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154485291) (lf 6346391615862070296604) (lf 3154485291) (lf 3154485291)) (node (lf 1459221260487139332) (lf 137998641790996) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15638257831) (lf 738667307118886924) (lf 15638257831) (lf 15638257831))) (node (node (lf 6641530511650192507012) (lf 3359083) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124835161333661736) (lf 123155906297886) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1504253957554880526) (lf 118758262923300) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 132507192090799) (lf 972867689532129302) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 972861642219094152) (lf 100066161770526) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7010591510958326464662) (lf 117659824472116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1130534360702631992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259798) (lf 140753461166112) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 9076870042139403075640) (lf 11208302727)) (node (lf 127005338443943) (lf 85772107743256) (lf 127005338443943) (lf 127005338443943)) (node (lf 8389107757) (lf 828747552983023628) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 8781325793804024987656) (lf 17248821471) (lf 17248821471))) (node (node (lf 9961448981879698046982) (lf 3342661) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 90671650296583557193433100) (lf 7822194192156302082076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13356277897) (lf 85222217744406) (lf 13356277897) (lf 13356277897)) (node (lf 15638241449) (lf 1153003977508569102) (lf 15638241449) (lf 15638241449))) (node (node (lf 84023517546404981246148614) (lf 3375481) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 64325255864341) (lf 7084360464600666636328) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1130511269750145062) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921200) (lf 9076843001849941131286) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 51129505521677) (lf 123156577386536) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825655833) (lf 116561118134336) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 1107993270875504708) (lf 761883) (lf 761883)) (node (lf 1007723) (lf 972878685588095012) (lf 1007723) (lf 1007723)))) (node (node (node (lf 92919001325703) (lf 3211559) (lf 140753059381352) (lf 92919001325703)) (node (lf 31339370061863) (lf 7084324427007554584600) (lf 31339370061863) (lf 31339370061863)) (node (lf 4228309039) (lf 698139315632504846) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 9076536749378697986056) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189316623) (lf 116558702215196) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 1071941933532561430) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 140751985033230) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782210711) (lf 3383707) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702591025317) (lf 138549740404776) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 140754334040102) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 118758396182560) (lf 16443662515) (lf 16443662515))) (node (node (lf 86441664369572614550798350) (lf 105564793733166) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 106115288719513) (lf 107762542403652) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 140754334302278) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 1098969576328527910) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 141304224555201) (lf 1153022670817132582) (lf 1161938600137375748)) (node (lf 999886538786652302) (lf 1425454) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288604825) (lf 698134917183275016) (lf 106115288604825) (lf 106115288604825)) (node (lf 9224371956932425629850) (lf 130856380489838) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11342520453) (lf 3457321) (lf 1099009165458571374) (lf 11342520453)) (node (lf 57727112241161) (lf 9297933715856727310360) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575583) (lf 1130494775464869902) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509587) (lf 3408215) (lf 46731190509587) (lf 46731190509587)) (node (lf 34637770711055) (lf 138548935098396) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 140747554906134) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630988) (lf 9076897040647423164430) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7896026202252887867526) (lf 95667712540696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6936804533563976614036) (lf 9297969755648862617644) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 108862053597232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 14495907872) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 118760543928368) (lf 2483200005)) (node (lf 29140078370853) (lf 123158187999296) (lf 29140078370853) (lf 29140078370853)) (node (lf 417835) (lf 882790748243132424) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 140754334580840) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932939) (lf 3391797) (lf 9076897093423981297774) (lf 42333143932939)) (node (lf 128105521160359) (lf 112160387203096) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115624304824) (lf 1107970730014720014) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986815079) (lf 1062968268442927112) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136283283) (lf 3514795) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622121) (lf 7527136360068471586846) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480325) (lf 138005084799008) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 1044953870738718740) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330428900450345598984) (lf 105563585773596) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101717107957927) (lf 105564793733166) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 882806692436803640) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980628) (lf 127557845188640) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1543577607) (lf 3244303) (lf 972886383511781432) (lf 1543577607)) (node (lf 1026919682631049348) (lf 138554572243056) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2056347) (lf 140747891343368) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 1130538762775740532) (lf 14967038111) (lf 14967038111))) (node (node (lf 774704907278172292) (lf 3408193) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15772000427) (lf 86871887822876) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 891797948303196180) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 972867688861040652) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7717969971) (lf 6641602578033813061672) (lf 7717969971) (lf 7717969971)) (node (lf 1974497) (lf 1130533259848810532) (lf 1974497) (lf 1974497)) (node (lf 131957436268718) (lf 8781478923887937257494) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1269787) (lf 131951999451166) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 1130512371275055172) (lf 123709622509721) (lf 123709622509721)) (node (lf 1112522164304265398) (lf 6789149506826970382372) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 140751985475652) (lf 11208417415)) (node (lf 127005338427527) (lf 7895918115857467949080) (lf 127005338427527) (lf 127005338427527)) (node (lf 16980123837) (lf 138003205947404) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 828737101985218568) (lf 843877) (lf 843877))) (node (node (lf 95667109314694) (lf 3391821) (lf 95667109314694) (lf 95667109314694)) (node (lf 90673421238059478307602444) (lf 7822239228152575868956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564253833) (lf 137998776008726) (lf 14564253833) (lf 14564253833)) (node (lf 16040960235) (lf 1071934784021987342) (lf 16040960235) (lf 16040960235))) (node (node (lf 87421443301511) (lf 3506553) (lf 87421443301511) (lf 87421443301511)) (node (lf 93091568025198314593222676) (lf 7084369471799921393704) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 1044926383417786406) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194345) (lf 1153052356557783062) (lf 16175194345) (lf 16175194345))) (node (node (lf 121506572181645) (lf 98967589650476) (lf 121506572181645) (lf 121506572181645)) (node (lf 3825639465) (lf 138552156323916) (lf 3825639465) (lf 3825639465)) (node (lf 1007699) (lf 138003206422598) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675347548) (lf 1044953871812460580) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138823) (lf 141304157438144) (lf 1062968270456193062) (lf 1138823)) (node (lf 18144022470681) (lf 116560312827956) (lf 18144022470681) (lf 18144022470681)) (node (lf 833265998702641304) (lf 1130484879457419272) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389402717) (lf 135254427000950) (lf 8389402717) (lf 8389402717))) (node (node (lf 1006739467) (lf 3457325) (lf 140753864687732) (lf 1006739467)) (node (lf 31338833158153) (lf 6715425574329711493144) (lf 31338833158153) (lf 31338833158153)) (node (lf 864796144030826654) (lf 882790748645785614) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443580645) (lf 828737101985349640) (lf 16443580645) (lf 16443580645))) (node (node (lf 29138736029701) (lf 3539287) (lf 29138736029701) (lf 29138736029701)) (node (lf 131403384971431) (lf 8264898036627138740254) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 90170355646496) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 1153003977911222292) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143619768341) (lf 112160387203096) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857884217955877012) (lf 105564659515436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 127553751547952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 135247849455648) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 134154915053616) (lf 10000343173)) (node (lf 10773348927599102173188) (lf 116561923440716) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1548459) (lf 118757658787848) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 1108015258624950299) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3408183) (lf 42334217805837) (lf 42334217805837)) (node (lf 128105521160329) (lf 8855401009271242670104) (lf 128105521160329) (lf 128105521160329)) (node (lf 140750441922744) (lf 698140415546802196) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927719) (lf 9003056017858387312648) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190661) (lf 3309923) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695672361) (lf 105563719991326) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854107422429315212) (lf 1130494776941264932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 9076861015148939018260) (lf 1957999) (lf 1957999))) (node (node (lf 101715094462601) (lf 131951865233436) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505339063) (lf 7084369478396991160372) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 118759605100600) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041811574325428) (lf 135254426697760) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2617368583) (lf 3162391) (lf 1098997068683182136) (lf 2617368583)) (node (lf 10846928735012546469894) (lf 6198808653873847435288) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4362575917) (lf 698140415009931276) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348640) (lf 5534689829625983565832) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 7527046286980775231620) (lf 3522881) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 6715371533333206204444) (lf 1417261) (lf 1417261)) (node (lf 1468229559387742214) (lf 1044920335634071572) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7584161895) (lf 972878683977482252) (lf 7584161895) (lf 7584161895))) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 8855211866882985787432) (lf 12282388627) (lf 12282388627)) (node (lf 7718215763) (lf 1130538757407031332) (lf 7718215763) (lf 7718215763)) (node (lf 62129856946281) (lf 1153030366324899862) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286299) (lf 95668786282536) (lf 1286299) (lf 1286299)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368537) (lf 1130531062973005892) (lf 14564368537) (lf 14564368537)) (node (lf 7852597305) (lf 9076545771971115532324) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1122313) (lf 3244321) (lf 1098997069622706246) (lf 1122313)) (node (lf 1035927981128999046) (lf 6641584554839210524696) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12684992669) (lf 1130533258238197772) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 140746615422984) (lf 1990885) (lf 1990885))) (node (node (lf 1204243) (lf 3359055) (lf 1204243) (lf 1204243)) (node (lf 846771849111306380) (lf 7896071240443822080028) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638143173) (lf 891797948437413910) (lf 15638143173) (lf 15638143173)) (node (lf 15772246187) (lf 1153012773601722382) (lf 15772246187) (lf 15772246187))) (node (node (lf 118207768879239) (lf 3375485) (lf 118207768879239) (lf 118207768879239)) (node (lf 99517816152213) (lf 105564391079976) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879364) (lf 1071947981182058534) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248952557) (lf 828752495148040224) (lf 17248952557) (lf 17248952557))) (node (node (lf 990895282651873420) (lf 116559775957036) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543129) (lf 131955623329876) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 1130533262130511942) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 9003056033251550101540) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 9076861025044543668262) (lf 1089541)) (node (lf 53328528793625) (lf 112162400469046) (lf 53328528793625) (lf 53328528793625)) (node (lf 499763) (lf 738675560167014408) (lf 499763) (lf 499763)) (node (lf 6241820701) (lf 1130533264412213352) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476770955) (lf 3408175) (lf 1153052362060709992) (lf 11476770955)) (node (lf 57728186064937) (lf 7822284261949826400280) (lf 57728186064937) (lf 57728186064937)) (node (lf 96716463925156082222497824) (lf 118757658837006) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906676933) (lf 140746615554056) (lf 15906676933) (lf 15906676933))) (node (node (lf 83417800140907063963435012) (lf 3473755) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855780147877691534) (lf 7822194193255813709854) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249124504285601153092) (lf 16844718112) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091565) (lf 1098959680723746836) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 31338296188951) (lf 138548666662936) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339772698647) (lf 112161729380396) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 130852286480432) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434676543674628493180980) (lf 1107986671322202144) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 140753058463792) (lf 11074117765)) (node (lf 99517145063557) (lf 123159530176596) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564843) (lf 1062934733338279944) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 140753327317100) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887797121271134789636) (lf 3522871) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8560118005452542083208) (lf 131951596797976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1459221260487196741) (lf 747682760227078164) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 16040927463) (lf 9076870015751124008968) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670533) (lf 3228009) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494649641645491191848) (lf 9298113863140357341214) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6375923727) (lf 882795697320525860) (lf 6375923727) (lf 6375923727)) (node (lf 7584210991) (lf 828744798566613014) (lf 7584210991) (lf 7584210991))) (node (node (lf 119309428007061) (lf 94568603549726) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968418983) (lf 9298077846437966217268) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 1062950677531951160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 1108015258624950304) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4765048839) (lf 3522841) (lf 9003056044246666379320) (lf 4765048839)) (node (lf 10847144912193109417990) (lf 7895909108658213191704) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4094074909) (lf 747682759690207244) (lf 4094074909) (lf 4094074909)) (node (lf 193520556802080) (lf 675614713043927048) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 2080497675) (lf 3227973) (lf 2080497675) (lf 2080497675)) (node (lf 59926672416805) (lf 92369446043676) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630405) (lf 1098963531162615828) (lf 1630405) (lf 1630405)) (node (lf 13282160193960349040680) (lf 8707908114877520871436) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 47832447049751) (lf 3277173) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 7822203205952626606120) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 828753601303609382) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662171752) (lf 1098997066401480726) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1286173) (lf 112161460944936) (lf 1286173) (lf 1286173)) (node (lf 4362543159) (lf 7822338327135587500096) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 1130534361507938372) (lf 761939) (lf 761939)) (node (lf 2056315) (lf 1044925280483147812) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9740061028098481635332) (lf 3309861) (lf 1071984269159415912) (lf 9740061028098481635332)) (node (lf 31338833174565) (lf 8264898033328603856920) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592311) (lf 1130537656284774412) (lf 4362592311) (lf 4362592311)) (node (lf 133056612319460) (lf 972867688592605192) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 14161191059) (lf 3539279) (lf 14161191059) (lf 14161191059)) (node (lf 8707709974640019669132) (lf 9298077833243826683932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1908873) (lf 1130531059885998102) (lf 1908873) (lf 1908873)) (node (lf 68726792478797) (lf 1071975468100337678) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782145171) (lf 3473789) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447573) (lf 117659019165736) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319253) (lf 1107976778201088038) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896979) (lf 140748494503968) (lf 7986896979) (lf 7986896979))) (node (node (lf 86440483642843358226989070) (lf 1409068) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 101717107974313) (lf 85221547401228) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 1130537660177088582) (lf 1827019) (lf 1827019)) (node (lf 141304224653501) (lf 118758396264486) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 1153055656166457382) (lf 4630585349)) (node (lf 53330676293661) (lf 1490998) (lf 53330676293661) (lf 53330676293661)) (node (lf 516147) (lf 85221278351368) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 1130537662458789992) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624500363) (lf 3178801) (lf 1153052362329145452) (lf 13624500363)) (node (lf 101716168335525) (lf 7822338305145354944536) (lf 101716168335525) (lf 101716168335525)) (node (lf 11806208975238511067168) (lf 1062934733740933134) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15369543845) (lf 9076626821371245559816) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 3408225) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071961176664227982) (lf 8264925058224903012382) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12249124504285601103884) (lf 16846094368) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307497500845) (lf 1044916484390125588) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759285257) (lf 94568469331996) (lf 31337759285257) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 9298239971626505338924) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104419007622332438) (lf 135250333057072) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664461525) (lf 140750642249760) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 1108016358136594480) (lf 13221798021)) (node (lf 810742502202318980) (lf 1753174) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1466523) (lf 1098963530357309448) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 1108016360619688046) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049477) (lf 3506491) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468875) (lf 7084261378811794538524) (lf 3154468875) (lf 3154468875)) (node (lf 11953940565911115702276) (lf 828747553519894548) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16577847527) (lf 76969035431948) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822122132367603810436) (lf 3391851) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 9298239963929923944478) (lf 1466419) (lf 1466419)) (node (lf 1504262754990112782) (lf 138003206144036) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 132507192058031) (lf 1153011674626949142) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 972878684850667668) (lf 105563719991326) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925158) (lf 9298167918430513791028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 1130537659237564472) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805928259766) (lf 1108019656671526944) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 1153055657374416952) (lf 13355786375)) (node (lf 100616656707719) (lf 6346391613663047041048) (lf 100616656707719) (lf 100616656707719)) (node (lf 8389107741) (lf 882790748511567884) (lf 8389107741) (lf 8389107741)) (node (lf 15101305049) (lf 1153003977105915912) (lf 15101305049) (lf 15101305049))) (node (node (lf 96217938911371) (lf 3162439) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238059478307651620) (lf 9297933718055750565916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1777863) (lf 738675561106538518) (lf 1777863) (lf 1777863)) (node (lf 16175145129) (lf 747675606019473422) (lf 16175145129) (lf 16175145129))) (node (node (lf 84023517546408279781031942) (lf 3408249) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 64324987297813) (lf 7822230227550390878248) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 891803996086911014) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 1153049058022850582) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127537679366701088780) (lf 131952670539816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35737953542185) (lf 123158187999296) (lf 35737953542185) (lf 35737953542185)) (node (lf 778323) (lf 1130538759554515012) (lf 778323) (lf 778323)) (node (lf 2072827) (lf 8560118002699601379364) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10268778631) (lf 3227943) (lf 1071986468182671468) (lf 10268778631)) (node (lf 26940786663433) (lf 7527046284777389129752) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228309023) (lf 698140415144149006) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 1153011673687425032) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 3424597) (lf 1220629) (lf 1220629)) (node (lf 61026184060967) (lf 9298122869240100470812) (lf 61026184060967) (lf 61026184060967)) (node (lf 630859) (lf 1130534358420930582) (lf 630859) (lf 630859)) (node (lf 68727060930605) (lf 8781695092272004923406) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782145159) (lf 85772107743256) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702591025301) (lf 7527055302971760164908) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 101165472088112) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 1044926379994693664) (lf 16577880275) (lf 16577880275))) (node (node (lf 86441664369572064459407374) (lf 116559910174766) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107875993) (lf 129752774959212) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056403) (lf 127557845606504) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 140748628820006) (lf 9445872513899808129212) (lf 9445872513899808129212)))))))
set_option maxRecDepth 524288 in
private def p36715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48de4bd90ed112723444495235857a0c2a919c69f048d48c62ba8606a45f1b9c3a1522d812a031a1d7c7790f51082e218842b0c8a082a1d5c3af07561122915c489077948a607981829277230c49d522780460b6c116522581e6050a911c1390715488604a80e6a43f0254065521d8fbe203a3e2c7790f591f063e086730f89486e390880aa1f3074487c8606a423049490852198d8e09c28b1c48522c5485e21b82f0918310a446888c09163258c45852158f6a2a52909c66f0abe132431581250b154846315849ea41f0bc417c82c5019148363df87bd077616d2905c3b50b6907be0e781eea4130254064520783aa073c06452058aae1e124aac96d12a9480e04a80e4a4030b1400a51ff8d6e1d028fec39904a947ee24284a6a3f342343e79050a3ef1b043a051f580ae133a4abc94712ad47ce1a48448a3e306cc0c151ef8f9641228f6c43108860bba8f5c6c30ced402e024804b201547a612a91e78e9220ba8f2c2a905dd478e17d80eaa3c34784508878d141d47863c787931475477e03a887390e647764b688309147256c45151db8dae094c3a48932913f25ac44f51d980ea475e46f896b105d4756008801301c9474e1618316a3a325d447fc96311fd473e33b87e10efe181a8e6c6b70dc1472e23c8498a393114424d496192ea1f44413c82712c1471e30787e6a38b25ac46f51c3a38647147bf82751ee5471614682811ed5470e7b68f8904f63de23f4c7d90fd147064c183ef13a93c2e0cd819503423c2a8dfc1f5136946f618b87448fcf1f643f351bb84b61d128dcd1b91822063c60651b98336065465751b78fb211643f451b18fc246c28dac36d089146ce33f84baa3631dec303402786b21a04013822ea35f1e8c3fe51ad81e604fa28cc209091a03aa068c4ff0c1a1462066c0cd00160342868c48b21a146ae0e5847f029607ea8d4c1cb0902036c0fe518d88f246328d3c79f0f3219da8d2c45d0e0a1fb28d1c653093a147e4928927119908260e882088a37146c2ec851e903716748a488668fff18b43ff41478fbe1ff43ff87790d2a19da0a0c141001a051a258c0310d3a0df41548244895f12c421584ae9033001c40d8818a3431bb4285519f8132148c065519d80d24672429c96310a546762d886c509a9466e1d882a704dd4666340822ca32f16042e951958aaa05123e1c3bb0f85464e34786e0a3230d44224518f86920efa8c6c4530939462e07981869173251c45c5189807e00528c3c371070611228c2c2c305dd212e4b6884a994b3294650860691b7246c46d518392da21ca3e1c7790f8546061e58a6ea2ff03d4224517d81e621e601d838502852096412887881430754050517b813a03928b5c6c10d920c62436c233002920b64368653105a24a2431d16b10c545e64148868a2ef004c0c051758dce1d028b9c6c704dd45c607c8180a2df03cc0c0485f8c4a217a8b6c46f03d945ae4be891ca2d304dc0928014a2cf04840988014a2cb19d43d4516385860c720f6c62b03d945863138588a2bf452c329515d8d9213528a2c1cf228921363648270903f207c426515b91ae210e4ad8842a2b3119c256484d909a04628a1c1cf228523be4be88eea2af251c426494392b6250a8aac7790f4d22ae41688aaa2a71f7c3ff515192da23528a7c6c904dd453625d894312b6235a482c97d120923ce42c891e905320a4479488b92e6222a8a5c971123d2436493890ca293209c4845147921a249c45a5135839e44d28a2c62f228711940f7514191b6246c43b513f88c6444285bc62f216d44f6454896310b544ee0b581c2a26b18c489a513991aa25b449a513783a20754072513588e607ba899c78f08b21faa898c2c306311c7e161871f046a0bc2897c66b0f7d44b67d387cf1f2544ae33991298cea1d02893c66b0cda1d02892c82b12f1448e05186f32221448635f87be929b20a44a650eb88b643aa88fc9712209447623184a6a20b115c882511b88c6446620384a6a22f100c85e5115887a0c82889c0c103dd444616182f4a21f141c303510d8fbe11c43908800a2171b543ad50d58fb24352884c7c91f4d441e03080e4a20b1f6430e878f0fd5440e23b90d8a203437c24d50ff918e21664b98858a1fb437c24c50fb846211a417750f981f6082287bc8c7114f25cc45350f586820d92879c54d0ae143c62a6859ca1df030c11c82f6a1db1bfc17150eb8c3a1bfc3f650e98692439e1618469089143960e4861d03c1438e07f81a2a1c31f641f1878f09321fa486fc971118d4376235812b093d436e0f781eb08d6050a86cc3410741435e1ff81c2a1ab18743f550d382660712868c1d102d20822495c8710e9325ac43d47478e6e3e32075c7470ce21d22074c0e9001e03aa467c82d119d2276416889c902f205c49586689133253c44c489592fa2252867c0f3002943360e8820aa19715542c5497192e625c2864c8c5218f25f4431486b924e21aa862c0a305e9430e21683bea183176429f50bf880242f623084a6a17711a417850b988420b8a85bc1cf018a217e23781ee905720ac42f50b58c72194a250c6750cda11cc318849f03da200409587ac83db073c09681ec893f073c0f644158942105424f50b383921844228821f03c142c60e5863b08f607ea32bc0890389195632b85d50ca942be1ea8477093d42b637884430c0d) (ReplayFast.packedGroup 6 0x2d48ad84baa5e3449c8e648bf8d6e1a343af86e083bb1a3437041db83b6077445f47f98c461fe2960c05325814bbe36084d4a5db187c2c452eb82a22062930c6e724c14ba61c98186a5cf049c07e52e58d0e12f2971c67f11a90f1e21583c6a5c3119424f52bb890e08127f5c59b1fd54a9e1a580fca53f0d3c07e529d8cce12ea945d26d099d49ae3228206a4ab141c0504d3b9a7234ec303524fa42619fc01489352473454425e5231809e0bf43558252a42719fc36b520da4d649da8f7d12b11bd47a632290cca35f1adc8ba51a58c4a07aa899c6c304d944b68ab8006a2271b1c9065103809e4952876c049249d43ae14191e8a15b073c91c497d8432490a46ac6ab11a925ce33d92a692db1afc918496b801a484a4b1c7e3215912863f184a092b71174876494fa25a3eb24a0c04525751c263a88708927f012494f493d80ae4a2a498c057253924be3e491ee831306840c449278fb24692492c7df235d07860e481e083ef072c0fb41fd839607f248dc62f22251fbe3ec87ee83c707240f141e5839207920efc1c903bd245e1e5910283ff072c0ff41fb839607ea0fcc1cb03f1244e3ec90ea91a31f6489947eb8fb21faa3f6c7d90fd9024e4688092916f234445b486191a2218242bc8d110ad2406493892491eb249c48048eb924e23d2461c92711d5215649388549047230c4114839918620e2410c91b1041238e48d88e29223253c48848e9929e23a2443c94f110d22a64b188a891f325cc47c481d92e62072214c973085120ee4b9883a91cf25cc47346e592fa1b9241ec97d107922b64be88ac90df256c437455392da154a420c96d108120564b588148dcb24f4372491192821b9247cc93f0dc919a64988668917b24bc33445e9922e17a241ec9110bd1207648985e88aa723e42a94429917a10a2049c83d0125001e40e8006902b205400348219042001a411c823000d49963f8869524c94a5e0e79296a4ef015c93b52058fc24812913c685244d1ffe3ef87fea35319048d440278522009a88ec4852239217e0e7885e81fb074c07e47858fc21e12858c219216107a60e781e883d7073c0f541f1839e07c2378c7e30de11ff63ef87fc8ff71f7c3fd47f98fbe1fe2103c1d1040d08360e8820c840b074410248018fbe200286ac45f21a945ce0339172a337019c8cd484d80d62132886c62d22194b7e21e8437077d4b762aa85b29233058400a42f98e9a1d02179c2f3085e0be245fc5e9085222fc48c48d58502235296dc6e70e4543a624490e8917f249c45f52d9859e02c296bc05d054a4a12442c8c311094a9e14b92a6a5830a1496052d5874e112246fc6bf0f79235617f875323b515ae04e80e68acf00a449a893312da25ac46a88df097612f4267856b0ace18f427f89098bd224242ce52d38116002c0735173877645ca968c3b3259f1b1c135472d8c5e1cb2966c91f11fb25cc47e52cb80d24572964d1b10c0e4b1e07d8560a58b01ac8ae526981ee181a918d2690f79160e2c19230a58715b425e52c18d564a3a90cc0670776486293ec69524f94afe03383b1231524562f489099212258c48a52bd8762453a95dc6ab253d4ae604c8606a56f019426a52b58cfe1a943a986d6a3fb1de434d91fca50b1b1c94252b38d8e1ef2958c6e90c0d4abe49c8837923620dc03a52ad8dce4aae3f88722927720e449d86d6a553237c4b5882f00014a9e3aa86d68ae715cc30352a58c4e162a422c96b10891c2616c86830a2a1c22428c04b032203c442852a390f60ce21bbc1b306ed4a8600980ec90a30e742cd885124ed22ee4be88bb08514a7e13f9274a53b0e5c93b45918ef21efa2c6c58d0bda164294dc68f25331d948e652978c5607aa94ac6b90dc14a4e370867705961cf418e489f84a60cec43dc89f10f54a4624183bd085a129a427c96b109d4a3e1cb825486ef16ac1da818486d70ddc1b584488e131b8c384528d85f6039a945c39d24ba49dc935d26b11c54a263f8880c925b25b44968668a50f477403951fd8b0a0dfc3d6407b8d6647f203cc6e70e4d000603c800100f54a161d9826ea507007c25e52818356462a93fc75f22e916ee2dd8722a4fb1de43f887a6a4f70b2c22451dda3ba235293cc7790f7949de35a8254a3371af48cd483b9076024a8f4c199072e47a403c527585fa094a939c2fb01d949c601a91aca4df237c0cc896b105e01da936d15111c149ae48d8882a4d319d43a145a58d7e1f1c33a874a8b4716942d18606a4cf0bfc12952658e4a16ee33a87a68b7316e42fa85baa4c715542db52618ef21a6c33b525f873a251a92ec6b10b36133a92dc93900ee0f1648d883687870f0c21a83c4a4b300b490f52578f4e0d343d5525585fa094c06e887f108f256c4235253801a00240c052518012060a927c28304a6479c03b49478d56014c12a485182ba22041c8c94710a10e361c8842d0719453e035914ea49b05ac32385b6a49704b4315858aa49300b4045800f0195491e7c98189833e3c520c2c189002206127b9d24724923dcc1478f94a4930a4c14d8f6ea48f39ac73382911cc1491601b823ea48711ec31d91a2a4830f941e683df1525436e78a8f9303263ce23d7c0f302791eae3d7866f0f551cb600980bb21b51ca6396866d0e5148fe27a8664a47b25dc447c94f111d48ee3c7879317b548e60f580f321b5)) (q (ReplayFast.packedGroup 6 0x45c17481d91db14d4e9a2815b1e023fac80b86b520b64cfc759838100924c44797801b00ee0f1449c90ed05f64d2636b93438e9a03aa8c3c00b0136461c1225311a6f64c421c0d33f1d660e049a0d35320b50e0699f8eb307020dec9a48f2e870306349a18f6107024c4e9898f2e87031664780803b01e60e0411f80152402025417a4599a67e3acc78080611ec24d0499f8eb31e020194839939f2126056c7f590170d6a01847b08049268a034c3978e2f1c664e8c4419277000220c441791c5099e420c2cc859702a64dd49d2d1510092007c33f8819097a12ec28186130a7e17a641485e8a7474d1499f8eb3078a4da403b53a182b63c047f590170d6a3d8499f8eb3009243ac82d539f8d26056c9bfd37f23993fae0318feaa73b1384849539b8cea1eb2444c465094d0c1e340801d0d560114418882f23061d248cc822f12824c3412a834108aa0c1418388bb11120b8a9ccc357272f06dc0a05395806e090a8a3d1470b3920de41b8882a6cb00ec9b253938c8e43329c8c2a304893c068418f01271f13cc849477d8efa0d529c6c0350b0a005426480bb02894e2e8a8933f1d660064961884104820914167803f016241a433f84bd020e2062961c6790d3e1a749619068a713019c1d8826e870300ec1c0823f08de1eba9bdc03b0d3a0e141224f01a1064dd4841933f1d6640e414c937b1e02011400f867f00ea20c48a884bb0a1a42949c3c6630a914e163408022a7071a7c01f84c8a703120c88b537f8eca42929bec4d50b52420a9bdc15b0ed242929bcc6a9003a4dce340915ca6e3007c03b536f878a24e40ad86a90dae1d3484187450b024dae33a866d0f594d7e34086a50ea64cac011534b80324276022807482b742749a5909326de056a965c0f306f6050a0add08302b60f1449c92ca82b74cfc759815b0096057e0af907282b74cfc759815b1db200649a28074a59742749a590930d4a4d149099374a2bb24ec03a456792720f1400045318a1a12ea0add34b2126056c7f98681213a1a949a285310ace0f1449c93708a6314c4839933f1d66011c0248f61202e420c2d492ca8acf4dac29ad34526bd057e26f908282b74dac9a2933f1d66056c780804500ea14c4839909d2696424c3529345078a24e481c87532426159a0adc15f1e5e00dc9b5853120e64d2c8499345267e3acc04a8065002a03bc90181f32626457403b882f0e92213c29a859302ea056c7b0515da67e3acc02380491ec2405c0ba915ca6274cfc9a48eb282bf4cfc75980370a6241cc9898f0100ca025400a80f31ec2011c9b5934500ea20bc427874901de4d2c849920301ce14d40f982fb0b26056c986815f0332405c1c9905b053e453a29ac065267e3acc07384d505f61b2429a5313806e4dac81c933f1d66011484e934b21261a949a28753060601d441983c5114624e419c92130dae0b3c834867d24660e14850456789ae41a2298d33f1d66012c84e934b21261a949a28e2f1c6614c400b8039006a41a4797867f26261b5c49c83c50ace4db60c88076a6274d2c849936f213914d698690168a63427429885391e0114c699f8eb326d2427499f8eb300964d2c84986a51f6e4db429a8531099e028c9a28e2f1c664c4c797819b00ee20c48a8918326ee41a42949209243e0b3c2379199093e3fcc315869f09914c4e84e934b21261a9499f8eb300964db426785930a6a14c405193451c5e38cc9b990830b0213a4834937711ba20e403b818d2626174a9bbc67f26cd4dce84e933f1d66012c9a590930d4a4db429a8531099e420c9a59093214219f40518e2f1c664dcc49a915126ce4dd62749068a6e74d2c84990a10cfa4274352934526e31b5c9b7c75320714db699f8eb300964d14472883900ea4dae99f8eb326d3007c83484e921054d9e25e84bb0c26153428e88e90bd1136e26d9068a6430a8c99052678d5e499a9b2c2ab0d264d8e1bd8244a6c31abc49f535b86b64d6a9afd33f00ea3aca9aec68b09754d46357801926a14d6e344822ea6b31414378535786920f029aac06125194d4e0d08fb6a6a30c249a7c075269b479c1295345a68a424c9a5c4f321054d260cd8fb6a5874b0c8505345a67e4d1475953478d9209b29a2c29920714d0e99f8eb3268306547db51d7a3ae01ca2bcc5790b454cfe27a90828047008c16a822c86b300a41ac822ea51f014c947533d8d3a091299dc34909120f0299cc587266f17ac2db53358cd6090a999c46922214cc609990caa65f059407e532d8d26090a995d183126a1b5a41fc08f05aa008c02680f103b202c440a883ea6532374412822ea64f015c35a9266a64b00ac3409325097a234c8a88749126a094c19286d6a64b0a34991c68b045a450425e53218d7a1a4c137826d048a43a4121531f8d3e091298ec32313094c6e23184a7086e0bd298cc69f04854c5e02d81af01154c56018823ea627198c85253118f9e4282987c12b08d618bc24f530d8d560a1c129530b915e0e82974c749251a49dc00992e8a51b1ad402b8749251a094a899c3150d8609c27f5c315226515ee7f58f3c8ae715ec2b9530981e2064c0ac47c38d8e1f0a983c3fd094d4c1624184a8a607194440e891ea6030d241c352ff8d8e09b297ed15109754bee1658676a5f3161426452f78ce21c8a97ac48709594bce2b185d2a2b71a0c047802505b2) (q (ReplayFast.packedGroup 6 0x1ed448b53b5a1fa1faa481c8ab12054ece1a0879526dd4ec637e8499275f437c3f653ad89fe145a9d5c6d50fa54ea6312885f093e00d405c811d00294dbe22c936ea74f11fc31f81570f6a07fc1d093a39162219a8cac0090022190c2e385b5232a06f2964c62325914e86312849ea73f018c18e539d8ab203f29c7c2791ff14e364308902a717233c4b452c990064b229bfc64101b607fa9bec2ef26eb1a64122536f86ca22a44ba87eaa6d3101c03e81c2a433486415c535388be187437987eca69308c49a093458fe20bc29a0c23107114cfe2319072a62715542da53118f261f42984c78707154bf632185c70cc94bae27f853ea5cb04cc1c552d980c60052530c66f14c14b2638b9152a58725e4480864ca5431854468528d86fe1eaa90bcc41032a34028ecd1790a7d46c632290d0a30f46c43d650cf8216078285ec97111a1429690b84a6a14318543c687eaa1271e3486a50838272127a839c485095941a6242831ca0b718949705039829e0e8280bc34111753d863218f609fe704540f24fb7880e12ba7b0c5bf0cc93cbe35e826a913b227447b4f01904e25d276cc8c312f13ace34e82409c6725d441387d49c63142c3034e2f8d2a1ea4530c6750e4522e624183f52179225e0a487b1078121e612c831690df1a4c12048358c4a450a29ac62503dd140e24183fd0955136e345802287e7261c06d8980873700c41214381808a01c215fc19f06b221cc00042238bda15dc96441db806a05140e781e70c0d057e03090ce82b71ad41294117a3b2133a077d1df0045023684184f302b64cfc759808d0086011c024804b1ec2405c83986c326f90236046815e816f007c03a409381ea0d52046d33f1d664da499f8eb321261aa41c08ff3022e4d14780815b0a6a20c441788330e92471442788a3099e136c44b81492106024c986901700c60c5414f81db2072416c1c987cf21421a7404681bb1f6e00ec1c28495048e0b3c19a408d9e0202340f9930902b23cbc07780b6811b03b4530808d25d5076e0319132816f160443c409385f60e047f990930a6a20bc8e286a9112e420c3a484cf09b620d445c883310de213c08b93451e02056c7db8093202e018c899829f072640e482d87cf092a42841f9869d06ae429405b81f301da002c04a809b048e0bd43b486630fe6118c40940b7a61205641118f2f01de075c01d85810289024e84986a90a6a20bc8e284cf112e165c3a484db0c7a0f1449c883310de20c442093451e02034c0ad872f1c5e38cc93b847d0736055c0a988150a060afc81c809303b602da049c503012623dc29f48979e02424c3548535105e471426785931ec24d143a48897202e49dc1c980611c62416c76c81870366420a76ccf61268a3c040308013251938d603092a1031502de84986a907023fcc9a2822306560c8c36b9213016e19f4834850d2142420c2be93829c634cfc08b83c90571225e780806107023fcc8498535105e1d2435491c5099e136c41a88b9106621bc4188841022e056c8998315053e40e482d88971e5e0e047f9934521261f3c850869d07263c040308fb7092a0fcc1ab8e3124423b62718c49503b2088c0f980ed0016023496c8246912f0e047f993452126045c14f905b0f9e428434e815b1e020c54361806100760e14079936f048e19fc834938d0b0a480417a846f0289136e2c983811fe6045c99f8eb309b6225c7b08e31053e4d02718d33f022e4d1480b82b924ee0e4c9409312912f045c9a2933f1d6606640a7905b24ee0a7c80b44dba68a3c040318061202e3d840a792768703045c780933f044a0e0403182b48703424c1c0907309b63b6499f8eb3268a012c81c8599803a477c9c244dba67e089408b8f0102b6025415a831501cd0e0611281171e02056c99f86c100ca13541c08ed9012a0aec15a9133062a136c1d680ed0c8e082226dd133062a05f40764381a126056c7808065267e3acc00e8225022e4d1481c938505760ad443b9133078a0ec403a80471ec1045e81c933f1d66056c7808feb202e01249a281171fe6007403a883123060e042cc8ed900464e1434584db212516662cc8f01070201949104599a67e3acc0ad8f011fd6405c0249345022e3fcc00e8075105e1d241c082fb261a4e721c0d08320e60e040ad8f011fd6405c35a933f1d66045c7f9801d00924d14069872f1c5e38cc03a8831105e460c3a4822d045e49dc1298455068211f415e8429112e0c2c1929379271d0e0608b8ff30d02424c0ad867926fd0dc697e8830822f057c0ad811721261a4c9bf42e98ada4b9208bd33f1d66056c7808feb202e01249a28381022e0ba4797803b26f60dec85082450cfa1a7c834801f00ee20c48a89083097a06dc3c98a6e85d3045c1c0815b1e023fac80b86b5267e3acc0249345003601dc418882f078a1d248e2893904a6133c17d82e906fa428433e934885d318f499f8eb300364544961815b1e023fac80b804901a61cbc7178e33048a00fc01b90691db219fc25e938b0a9a00149d241178702056c7808feb202e1ad42cc933f1d6601249a28e351c62416c9d093111e5e006c03b90ed106220bc17d915110961d248e292c324ee133c1c985930f9e42849a9867f20d200fc122824306ae0dc41c181170026461c100818a822f4cfc759801b1e0238d471880ed231208040778fb70892) (ReplayFast.packedGroup 6 0xcf4072831c8eeb1dd401f8033182d1dd661380311a6d1c261d892528acf318426f8c6486b7074c0e8818d033e064469a8cdf0762060219ed4650862110c17a856728c634943a88b7f06b6305c384833d10f634b219ec56716fe0d6c3848c170862110c17a94651a4a1d44a3180170eea250c1388963054e34d45a2883311460cf424a8d0e972f18ec1734b45802e18142fd85f30c0201d40258d3b09ca34f24b1c017182e0aec6a083b119be011c03a86a50cf61d4449d49438d461b2435e8d391a82012c33d915c8eeb07540e8947f16891c2660b827328e20a6413686bd1a810d6e5bf856706b609cca38828b051a09b435e8c3286b70d6c218844305ea51942b38d2528c61d4491388751286228ca41870903aa0744a45946328ca00f40ea81d101da10c422182f5039e31f44cf81d919010d6e5bf843108860bd4a3285671a4a518c2f985fb0c0a18044b1801718a6301c342828b045a21c43a48b9706b6315c024926686b71b8c3a88c530d0a005c145822d230624d44388431087e51e463486bd054e3174a3d88170eea19dc34786db18ea0e241ad8b84a8f71ab42708c60a8f31a9436b4b978862110c17a81d503a251e45a24b7f8862110c17a94650ace3494a318b7f18a62e5c139828d04ea31a4a3d8c56972f1a143a88017045a21d445194752906312a5bfc5f30c0a5194019852f0862110c17a85671a4a1d44a3181d503a22e5c5bf922710ea250c45187092906522e0718c8ea9070c0c19c4b7f806607540e88d370a2a2dfca3fc30301c6320a5cbc033172e520469b4b9784e600cc1468275172e14546e6947b1ab53496a3186050be631c46a48d25290630ec019852f1baa14545a6828d04ea51faa41cd2518e218140e785f305162b24a418cd3007a14bc6ea94878a2a2d32a41d48318e134963428c71002e09cc9138877078a236ca438033007a30ec66982730c0a17ec2f9860103aa07446928381291303b46524d2583363492a43cc71002e3754a42c5150975159ea32843108860bd430281d3039e17cc0ea9189007614bc2b38dd518e2334c28a82d915b6520e0ec8d24a8ff35bc70c947b8d7a09b22b3c5f30c0a07540e991890a5e5194018843108860bd42b3947b05b251fca40c515172d51fe16c8c2728fe356c13686bd1b9a0a644e6547f85fe09fc5a245678ea200ec01881d503a6462400b827328f60b64a3f8c271986159c6ad887b85fe1abc024833910f6094a2b3c27303aa074c8c4829f0546369c6e6819f0d4a159c4b9547f8a2a1a0c8a6d14d0e1151f646d84baa8f707540e88c6501da312c29c84df18c151e618180ed1895518ea3c946318d951e616a82d91a8951dea3b830305fa35baa3bc6050bf617cc3008c8505fe3292a3ac1d503a203b29a7c1d503a203b417d934ea8e711ec24d5471a8e209d41458c1aa8e334b413f8c16a8df51bc14682811a5951be6a082751acd49ce1299273193d51b60258074a8d70a349959198a8d313cc632546780ae2352a32c1d303aa0052a31c2d718a551860188014a8bf05340fc49258c5211b4492424186fa0902a2ec0af03c5516e12c83ff0571516634b86950b0d515e45888c8a8ab1f8c3768606a8a718ac04e80950c0e10cc0f754518c22433aa27d135006a504aa26c21f044225fa0bdc17502f60052a25c5550b821622a24c2c90639511e30693d2a88b1e6c3d08676a887122c323817d04115106339866b0f5950fe2458169040950f6323816b040d50ee323816b041150e62458179040950de38a852ea86b23cc329486390c61952173c82d03f90b86173841905c150ce31d8b2ea863269c10989be80f31d8c03c542f8ce61eb49088014a85b097c1e1542b8dd2142aa14c4730ff94f6e31893daa82718c4a09542784b20ac29e8c3e327a1508622783232841509634e8246a82b18c4a0a542384b60ac218fc3ff04be0ac218dc31f086e0c6a94bc12d252d4ff623593fc924f18349618926a8430af4171541f8a9a20f2a0ec2590785506e0b781c2a8331a4c123531187c64c42a0bc62521b95056095941388e6127aa08c473226a14ac3ff53ed8f1e117437f87e912ea25dc454888f27d9503e4068664a81b23a44344ef581b63bd2a05c341274d229645688a4a7ef188c9fb54098c1e2342a03c55d01f950162429118a807119c4038502a803119c8a953ff80c609a29e7c325057a1c0405782e29e3f4f3c4ba4ecb9d96076478f48ab91561f521b3c455044e0f9c1b353fd825607a29fdc69904852276185889d0a7d4c2607f9308a7f3121488b539b8d2a4e6c39353f7900e454a9fac6190fd94fce1d8806722dd4fa605193e890d721ac18553f180ce09a2435c86b11354f769ee912503c93d8630f8f60a7df14742f0864ca7db0cbc11382df27d7109c1b153e981fe07a29f3c6bf0e854f9640284aea7c7182c32653e18d3a1a6440053df857a0c9417153dd8e0a18643f753db88e6454a9ecc619124d4f5e23981eca7a31e4c22793d1118e1264210841f05c60d94454888ca7a3222c45393d0a7ab107c1b253d389fe14729e8c2e3084e0d92455c8ab12d14f3e47f8570a79b098c91553cb8e264f263858676a60f120c98353c792f6424a9e2c3fb094d4f0e4808966a7831b543ae53bf86820f449b752c988e24b229dec3df066612629ddc231070d4ee61a4838aa76f)))) (q (q (ReplayFast.packedGroup 6 0x24e44189151002e1a9c36b874d0f92366c6d18adb0ac615f425e8d8295b71fc4221843124ca1eac11c82ee908720c48c19151002e210c6c1867f097a158c56d87cd1b3d2b6e3e78d9b24fa368a421c03f007a34c40138cba904b074c0e8804b0092011c6c38d5319ca16a40c583bb0762367c3e68d7e8d0b519400b8d8b0482363c01981d503a219e434b86990d2a360c6988d9b10862b6c60f8041168a158c8b384bd11ba20e4412935b1afe01d402480470d092d1660f8d31039e2d1443b822f26b60d5c9cb8d7e968b0f1403a804b09be361a56dcd9b1a62360c21885f3087e18040178cbb0b1e0e3c2b6835f141d210e6988d9b05220a4c13d8d7f183e354c96b88428aff15fc2be8cbb06be366a421c7c91b3d1dd6346807380e61b82342cce527e6354a120c4f31b1502ce0e98439087e07440c1818b03660efa039c76b1b4500ce01180331b0613a46c5407190e601c2019c02318b2364ca3286830a2a090416d8d31007632ec0188c1f002e12ec46b88dd108620e43428073000600cc0594685807632ec0188c1f03363452120c5f30c0a12cc297802318b2364c28a868328ca005c218844305ea0904018803b183e32ec3428d7f033e1dd45c18237169a0a6c6c784bb11ba20e46c584e51b0e012c0394775997612cc66b46858d0a32ec259837d19ae2e0a342ccbb096617cc3008d9b0b1e355a120c5f30c0a12cc297802318b2364c28a9465002e10c422182f51a621a1460f804115b61dd409d837f172220041208d9a95b7307c69885150d0635fc1479227127751f443b47758a2a1a0c3ba818d03563394023928709751dd628a81d1162a1a0c0e78a7f0282158c25f88dd104a489c13c8d5327e633940a68b930b82362a342c1cf15b600bc65d803383b23452011c023006613be61b84f51c0500ce011843108860bd4a3280331ba231b400b84ef1c2a1a143ba88a19bda21d626f8e028eeb0a640ea81d100961aa403a83c501da4d3c49c8d6b256a0c547144685804610c422182f528ca00cc6e8801718da17cc302852f09de385414c867f193e4d2c1e28e0312721a1436b874d270e38da342c6a909be37b2277cdd109de351434286930c0a110c21c827304fe0a546b58db70d7a09b443d86770de23fac94946859ba213bc6a286930d0a20bc3a4877509c237b443a8d6b05461af437087711c6d21d60ea81d10d6a24fc93947759c06012c2728dec89df0a2c26d8877078a13bc70a868589c251b46f644ef8516136c43b83c5269601d49af8c9f009238a4a3a83151ad500ce0198c6c8703011c9b64033806630dc01f8d450516005c1c0883123064e1470a84ef1c050e0603a804b1c0613646f64023a8ca10c422182f50c0a17cc011838110ea00cc29788a10eea13dc2718dcd0d0a3712450c2d929011a1634288a090eb519401183810c0a17cc49d84b30a2a14bc43a493b8eea309c34284eb09ae30cc61588a18eaa0a34354932b244d21d6011843108860bd41c082d913d9159e14684f318650e06603833d89ea3192011c0230ace008ca32801710e251a463440b5809607540e880ed062a21d462b4023867a519400b843108860bd401180b500960e044388c9b28ea0c546b3887584fe1ad49a7487180961d5433d82990d5245721c0c04b05b2005c04783811286373401f803d1a82333c145922710e221d443b881510860f14058810100e10e063aa867b05321aa449d934a816b005c05a82d91bd21d5414c8b45106221f4450833905f62d1c01e8cc728ea324c91883811abe06440cf86c304e233bc640c3b11b552d1e30285f30a5e52046e24b458cf618140e985fb0be618040ea91512306489c69d9189290a371205ac6050be6135c26f852f016a44dc16c9481191d02d64a18dc8804702d41458685004621dc1e2833d28ca005c0ea81d109c203bc9a5804b00920dc66498c811abd09063c68b94816b0cf416c9465002e10c422182f50c0a074c2f9860103aa02d41208273168a462401d8693046e0aac2978b4706e214546d38d5b1986067c0248071105e1d2403d8ddd0ef21eb4279858886e309cc5c18cd7196e330c65f80490d060fa41b8807099af073c56d85f30c0204540858b9114fe173c2c44b478be618142978431039e1804400858f168e2e0c56d8b9517221e5408a8cd6968f14546d38dd919861d9c1ae8b850dfa2e1a5a2c0171a5a01241398d2509d634dc34184bb12c7477403a4241816a0b64037843108860bd412094711399090616c833d28ca10c422182f50c0a074c2f9860103aa462401d86930a5e258c5a282411002163c5a3827f1ab632dc6b985151aaf15b45c84b47969a2d4437e8767169d2d1616c8d571b4e09fca43496385b20a545a340b585b20cf4a32843108860bd430281d30be607544b18295016a2d148c486930a5e2d1e5a692990a2a37825a2c6b704da0bec14a83c905b210c421f8b451aa220cc94d88a307120cd41f18b46816b0cf415180b51a6b07540e88c81862a03b205ac96305b2519400b8c83011e32044188841016a349628a84eb1a6d3206022829516ff005c03a496392c60a8c1538d3492c70cf435b843108860bd421c8feb04da2dfc34989630cea4a4a5bfc4f31a79258e7f581d303aa462434991eb10f6322c6d389438a2a456a43dc43f0c024a141208784867b07540e884430872) (ReplayFast.packedGroup 6 0x10e42534de180661db42bf8443087244dc18e8de113cb279472189eb064a28a2721c323065627ca6f0c57f088610e418e8431140e51dc35e826d054e129a6e4d1650e49279650189e5066227f26bbc2a70dc1310e35e88f08167310c0594d73803a006462948518516136a059c033016602d42bf8c69186600646198851197e1a8c36086c32016359c03a882f269e21ea568c7630e8121ee3a4893f19352146373827304fe0a2c14a8d671a8236cc361869910f619da059c033016a15fc221843105de2b446218c691bfe006426f8de9009632fc35194650d7e1b0c01d8e211ace333c13f885100ea33d441780b3238a164c5a34d578ec648ba65fc76322e9310e0198bfb8ec646ba568c0b5022e30ca478c2a30dc1045e2798c2e816b15fc0e981d515a20a646ab8cbf231202d400c811717f623c4025807510620f148a8893917f244dc6218d4da56a320629c8c8e9887375433f84bb0a1a4e1c7214bfb822e2b442bf8cbf03aa074c8c48299002a00ec26f8ccb18862fe670392b51b912d1602284df192d23c600c81d503a6462414c81d11be2371495a867f126a24e48a883c5097a000403a8563031a01240238b451abe33bc6638181033e320208bccbf022e2b442bf80b5003200cc6ab829911e2137c8ba86a30d86357c024934f00ea324c4178749128123c66ab8cbf03aa074c8c486cd1a9914466e484df1b89045e568857f197e02d400c81d503a646246ab82990d52012c03a882f238a2d1c2c981171b92074c0e891ef1bba1f3492e8da723e233aa08bcad10afe32fc05a829900321aa40258075105e47145a3863d0b2620cc45188450e9220c4420915100661b9c39786991aae19fc25e84bb0c26153428685110e4e1c8c167811711e2023c4a080b117f21b0c3a282fb066a03741088d1d270e34a25fccd7b23de1fc46bb87c91ae523c60e3853f17f217a208bc72f038e07540e880d301da4d3c29f831511e22fec40e40b583aa074c8c4857f053200cc3798c6518be007c6f08c7109be02d463086a90096045a6f0c57f00661d4c6f040b5803e137c05a8c60997f15fc568829900661bcc221843105de44cc3a98cbf18ca314c638801d09be3184354804b00ea20bc8e28b47016a352e62f8cd78d2e335a05ac04b17ee0a640e380750c7a20c405a9151189614cc9bb4cbf8afe44cc3a9843108860bbc6ab8ad1053200cc00c8e4b1fd61aa4025859900ea34f46a48d51106220bc8a891c5168e164c2748d370cfe12f42b1926523de352c3e48cbe9c97392c2bf51338afe2b4414c9133003245747f58e4b89be392c69e515d8d52012c71b80751a7a0f1449c921309d234da899c57f0532319426f8e3a9fd70a6436686050bf617cc3008d3b0b324d7c0248045008e37c46af8c9319de3fac89983b10575456e6e28e371a6d392e14c859926be01240228e071ac634d464b4de1853237840e981d50d32462400a8c5f002e00ec6268e4b00020e040c68685189d392e41883c522a224e417492b5242631d463886a70d561b9c63c8c570ef247aa6f0c1d303aa318471d86a90096462462f801f255e484a6abcad11aae00cc3b787630e9a15fc14c86050bf617cc3008de11c76392c69d935f1be1392e3a682991c6e354271dcc5318c238de02593789bc300cc3b1857f0532074c0ea91891bc2317c6388c61003e4ad402592ae9bc307540e991890e9a0a6471b8dd51be21aa46f04e3783aa074c8c4874d053207443528de11b8a14e40728c8e9bc3006433f9213126a24e48a883c5097a000403a8563031a012c5a28cc7033634626abc0330ec61d342bf8ad10532074c0ea84df18ca381c352935f1a7a462400a8dc90076484c6658c4392720f14000819b1a392b4656884df185d2b465688c3b185614e489b8c0a95a315fc01986e7188e1d84568828118361b0c3a04ad18066311c6ab8c27185e301c2bf87610dce1b340ea81d109be30ac3548de1188638dc56880ed245e302c361805124ba133c608859301652b46568805700a2306c18a8c0a95a3074c21881cf0872074492e84cf1822164c0c1818b036606b4a2d8c23181a3054253849503b22b4271bc0250cfe23848a891830976366c3e4850d182e30fc34c92aa9bc31d846dbc6bf22e9366e14693849aaf301c2bf80330886074c21881d523120bbc60b828d26be30ec3738d570ec2311a6abc6970a4e1c9a6a6c03309f63496360917499af149c03c4cbf853231e46a6859926be01240228e3f1aee34d46534b9397261b0c35f8d76972738fc3638d6e9723012403a4b478096133a5a2c1d3039e00ec09f4adb95b645d471d4adb8d2a2b6c71f92ad1c952b6e34a877924fa390c6bd88438dce47aa412c3b30f7d15fe1208d8f1b1651942bf87c51b0e209427a8c1e904b09cc00b829305360a1c0258d311afe354c01d92851976367c412818d036633948eb925c904b012c00b81d10e12339492e819123ad1f1626f8d8a8d0b074c0e885a9030515fe6c584f50482363ca3287c50d0a005c6c58033183e209403a88430afe35fa3e2c67f0d02360c01f8d308aff20c48c19151002e2b6c6cf857f0f8a360c5a2803b19760ba46cd877906fa1eb25a2c017039e34c40209399045d1f1600b803f007a34c465d822f06ae0d7c3e28d9a8aff460c8a880170ac612f46c1803f1a6215fc1174adb878a)) (q (ReplayFast.packedGroup 6 0xcc0fa8d6304fe362a628c80b0a821c8a608c07304e621d40598009265a1a34122803303ea10e421f8c51078231b4370876b182131b6221843900c609ac45f831c98a31a3421f860106fa1e149e486e090eb00dc43a4073806609cc4a486bd00e6314462340738066252413980730d7a3544628c68d23ad01ce35e868d04e60a2c0394bff888610e4968939f25092526a388d531a6209e460f48fb8b921352450cc51032a313a43ac69905da090a277c02d002902a62959206806700cc054808528c902a60548109801200b405940a984e6022c019c4f509ee01746b18dff0502362a011c4ef24ca37440118d450d1600ac5ff81c710ea37b40258033106220bc8a89183238a12f425d86131c0613cc70a86a90526133c71d822f0c7a13fc2a68793107a4d9c47d80a90ae2042440c403390ea37b402592651ba2008c6a2802b00ea0a2c6c940238046002401b80328047008c70a84f31c05008e27788a1245e012c35492651ba2007c33f8bff038e31b40518c9f269620c441783c50a6e14cc29c91510e92471449c8e29097a12ec5a386d723ce184c2c9854d107a252493e8d6b0eb2008c0338cf923de4974046527d927e1d6264fc0a324ca012c3548dd1003e2ffc0e38c9f00ea02cc6c98831105e0f1403080630e92471449c8cf91ad62d1c95a89470b2e18f40a993a498db012c9328dd1003e073c0ea81d118da49f464f80c9226e143403184bb01d235ac46991f185f647c293ed2651ba22ffc0e392738096007c03a8831105e14dc2999151238a4d9c5a3526589d2380a917c2991b2547c63a48252a3cf1d343b392131c2946fe8f3824e93cf279c0578a0c925724ac1165195807214a4903512d888610c40e781d50192033401b82f09c97074c0ea806b002938ee345802b1b47477c1164d9b84f201d26bdc067076209a265ad46305b634c261dc67b050e1b5a61bc9c5041e26b2611c61d08be1fb2608cda304fe35ea605cd9704fe35ba603d0c909352d560359346959718743f649ab911e232a4c3c9871aa60a646b3498784fe0a1c6c7487f9c7631a22bfc0db161107d661784f303e90cd617f92a324cd07d605981f51816301c19a82fb0acf074407443359816018c60f8c33130e0ae4605898700c6306c140804300ca30ac35a825310fe228c2b38c3710fa460c6cd8c170d3201846088009039e0cd41678247080a0dec6068c1503b2063c4bf43359816018c60d82810086019461586b504a621fc4518061039e074419a8491188e30542bf82311356266c10f89c50cc630ba4d5c3c90422085410c897f135a0ffc4d19195134a0d049d389aa930f018c60d82810086019461586b504a621fc4518567186e00240e781d1196a0cd44da899d0422305241fd12d023107d605981f5185601a46088c1f00d6306c17e843901a6110c18b8e4a8acf0b643aa833883eb261c60f81f5060630ec36182fb185e301c2748c27107e2b2a0fac0b3130e019c6088c2f180e307c21881cf087207448f8825b182a07d48df899b0ace076460b8c0d16aa129c6118495137d20fe6138763107d32d61678cb4a3e302cc4c380671822392e0e88c1503ea26e24c3cc2f0996034c60f80b3088610e460d831700da0bf460381cf03a230544d089b903b2083c60681ad130d32d616a93fb182d2b2e917883f928630da19ec76d0dc102ce059833d010e51922bfc1cf03a227ac4db8211133d0cf605981cf28ca00c4017883f15960cf46298cb503b2267219ec0b328ca10c4221803105de20fc4e6802f0afe0cf416a8c4c867b2b2c41f8431088602cca32803105de15fc0e7833d05aa392a565c0b309ea347241fc0b328ca00bc018883f0afe0a346298cb51a1e10c422180b300620bbc0ec857f006610c40e78439250e267c3b7832d095a269a41fd26518d202cc2bf81d303aa2b2c89b8c9b24e634848f8927d28de35043618289107e36cc9c48cf4a50f02cc2bf844303a610c40e781d5135e0cbc00a899f00620bba939d26518d202cc0e981d51a4249cc0ec927d999e00bc00a5273a4ca31a4059857f0886074c21881cf03aa005401882ef1a820b545644acba4ca31a4059857f159644dc2218439063a499470c9475268e326c29c8de89597386422181d3087207546b3831905fe2b2ca30946e9597074c0e781d5159600540178d2103b2333a932c4f7016524ee01282d50d1624ec11651f1806251928ebc76b0dc1462630285fb0be6180463082d51a7544ce69682fd1905402e22184392015392e0ec8ac89bc3181422185fb087217cc30081d503a20c64a444b578d7a1b8208bc04904fe02d600c883724cd02ce05980b5022e03b626f8dfe816702d408b80b3088610e46f480ed226e0c725aac1d3039e00ec1bd81b7027903b605a8117016638640ea81d10a7203b464d4117822e13cc2bf8e4b088602cc21c831d16aa1af435d947722ca44cc13f8b5896ab15fc7258443016610e418e81d503a610c46f082ef23123fac0e785f30c021384899826d28ee005411c803b0b12459413f804915962d5403a8b57105e04543a48cd326c231f28b2cd6f1abe457629c8c84a267110c0ea81d30862378443682eea0170c64a3a4feb8032007c62f4e4b8862110c6f082ef00661db434680b31c9535de35e8d769c970754221843903a203b462183189bc302cc6f04e438862) (q (ReplayFast.packedGroup 6 0x199c6ea85970a5a466416780ce8ccf18f433f866709752056600863d0146071c01c80371baa352433f935d0ccf13fc9b345998066008c3a992b5015200e401b915a8aff008c0e981d5002e007c00e859709b614e496c857e816b0bb405a44db8c0a073c2fd85f30c02075469d84db1b89165e0e781d51baa136c6a4457f839e075464784db1905159e0a88cf900c644da0a8c44308720c640a88d871b2e14e42b38c8889b714b417680ce82a701240048017269d05460a8804900d2028c01981c702a6300419a8009002e00dc03a8d49060e378219ac0a90045054e02480330046073c0ea875324ce0cd444182cf078a01d400b80b482a301a40198023039e07546a98d5f1ade1d4c71b8d2d01df0bb401b80b58a56033a034c0330166010c077806309b601a46a98c57003201d41e2893918da13a46b14069806602cc077806309b601a405a806100861aac0a98feb0032006c62c8c61189e05446388c4d28ce43ac33e8c5d23fa31d20a9c6ab0166010c0198075105e0f143a48939261a054c17f87371b1613a49098d8282a702cc02180330d5601d4417874904aa4714418806101a6071c6f88cfd1802381c267863d0b2e054c27493a51ba902d605980431b1e31a46b380b51c31136e07784db00461b9c059806100c601a402180330afe16646308d5f19de006403a882f0e924c3492f82fb27ce37e22ccc0330166010c03480ef00c6018401186e709b615fc2cc8db702a116660698033003201d4418882f0e9247142cc8ce123c64c322ccc6a9099e18f401186e70e5e00cc0e3925d0b2e1664986927705f6054c9f38c051c1e4e942748ddc8b331cbc0118b9322e915fe6f48c691ace33d400c86b5127a01d4710882f23e24f9a299c8372619136e3b18022887f19f436b4151989e315c49e8c7881df01a40778de91926361c0198c6100464d2c41787492462357c6088c61192637c4019934b078a24e495a8dc509d23792077c0ef00d202cc021803302a2136c0338533003201d4418882f078a45448e289390afe322464b843f194213a46a6443f80ce31fc397843e8aff02cc03380230a7210fc6088cfc8a6f1b0c568443f8d52010c26785930492008c92e8b93087e14dc65f8e068a6f09245c9802309d232fc6ea443f84922e4c35480230d320024019843f0c0219fc90984bb097a1d3428685630afe14dc14f824506fa16643c288431c7d16668f78bfe8aff2e4c01187cf15b514de3a691751b7514ce3548033038e2fdc62588a1106220bc8a891c5099e14cc29b8c6509d23fac9bb8c5e89b7136c7f5801909d2319226dc43908860c5c03780b300da1aa40218033004618142fd85f30c02074403a882f0e924714267859309b63224642926724ee32941c981850afe329c35f8261195515fe03a882f0e9201ec64b81b31915136e35480b3008600cc03a882f238a133c2c987490872110c18b806f00da008c0e8853909b6365c6a986e724ee1d8c1c993e7030a367c03d8d8b036635fa26dc033004648c48b2876301d50ce628691b282a302cc02180331b1e31a464d801900ea20bc3a4815119ea019c6b386b5127d05460118d8f193631a405985391c3203bc034806f029201b4361815105f63894130c6e70ec21d0a0a8c023001214e470c86c30dce010c34c8151059e090c3b191ba82a3008c00c803300ea20cc45183390e9a45d2077c0690166010c0198443087207448f68d7300ea20c44179183238a136c13082fb062e0c74033825b0afe363c6a08c69193633d407782d5011e20643338b0902a2133a2bfc0b3008600cc6b98075105e21148e291ed0d52133c2bf8c8318a6337c04780dd02a220522bfc0b3008600cc03a882f238a1aa42678845106215fc6448c5919ca023c40c815101b915fe34080330d52008c0e3859917ee312c9398d4a89b737a46c39189233234e2130c0b30afe01bc15a8261008600cc03484db10fe351471b8cf90b321d4c638487f9aae008a26dc0b300de0ad41308067008600cc6b9802300ea20bc8e288312306363c6a08c69193633d426d80ef0a7249746e686891c3238849308e1c8aff00cc0348c9f0c0a17ec2f98601139e15fc6a28d3a8aff02cc0218d7300ea20c48c18cf90afe1cdc19291991c3115fe8f680b30086074443f859905aa15fc64d4d45990614e46a44cf99b0e322429c8d96993f35cc8f680b3008600cc01186e70ec6335c64f8d8f1b0601d433f883122a212ec3a2850d0cd601e264fc0230ec600cc4e791ed139a0c944ef49418d5e499c1298309191101a621c80b300ca110c035831700d2010c01980231816135c4a08d971aa632249a88c58928300cc4a08ca1193632149718c8e9283228441783c50e9224e4636894126c23862636cd671ade4ad46ad4c0b8dce1b043b18744914300049a588a080e7457c3f64033804609cc0398033130e302c43a80b300d609cc0398033181621d4059898700c631b414c8c9b1bd214e46088e1898db01cc019898704e6302c43a80b300c6361c64485391b2e30463618cbe9817302c6c782931a61302e14c828b1a8100ce039803304e607d460f8c3310ea0a3460b433d8d1a0cf2039c07304e61a343b6929480e73044019827300e621d40fa80b300ce01a403088bf181631b429c8d8704fe357a636cc8904fe3212608c4f318221af4039827310ea) (ReplayFast.packedGroup 6 0x2a40594153816a00cc2fd860100be0174040807f00b2016c2da843908860c5c0e889cf130626d44ed814d19ca338417e8c7e81df1a2c01580ee81db052c66e40b589be13d405a802703ea13a40768c2681df0ba41af932881db008c2958033039e02a40668017006a00dc1678c0d182e033c99188770ada236c61f8695188e1fc407640b589ea1d3427980270066008c0e781f5185630cc35491950a5602d461380cd006e484c1678c17126a460c06740ed80561a2c9ae84bd0a1a158c2dd40cf80561a2c11640b5839e07540638719019101c60329136804f009c2708023004e01c405a876d01da033c01983350166010c03a882f0e9203bc0318d5f24ce46bc6f840ef8bf603b42f986050c02008c013807109d6371419a8c61019e02d401980b3008601d4418918310a234ec41787490eda1a340778df11282310c6af40ed8046009c03880ed016b007400f81cf03aa13ac7f580b51a6d03b60388023015203b20a8c1d503a20c5403180e281db008c0138bfb01d903be35b86e70ebe110c21c91bd117e1adc3af86e7237602ca076c033019e009c07780ed0a7213cc64b40ef809601d441787490166018c076926709e6358a076c4f31c0d033e120802680e3033c0388d87004e13946c54071801202cc01a80cf197600dc69880391b06005c01180270066012c0388d7f01da2fec6cb900b0a723222076c6bd054e1dd2067c009016600dc01a8039002e009c0198443087203b407786bd02a2136c18e826d054e033c0258153057e0c1c0388d44860f32046ea42bf801202cc01a8cd30a7231f20a9cdbb0a72322a038c079033e01c2067cdc5198e34e40678daa82a3009c07786bd24fe008a077c0ef01da008c0138bfb0012357c6b7900b22b903be0768009004e00cc011824900922fec805947716fe20bc3a4926704a61ad46f840ed89c2009a067c68b057d01e6345835880d301a44c4810d134501a608a811112fd009e0348033004e363c03c8dcd003e03b46b380cf1bd203bc35a804900ea054c43d882e81df009c0768d67009201a403c8dcd003e01bc019802302a201d46a088310d3221d4176824722a20ae41bd837d199e0ba470e40cf804e03b46b3804900d2363c03c8dcd003e00cc01181cf03aa03bc004806502a2326c03a8d41106220bc17691510e92033c93a850d253903be013806903a607540778d41038f00dc00a40ef80d203b40138d671b1e00cc02480791b9a007c03a882f0e92499c70c86c11062460c8a8806f039e08943458151056a12f41178035199e044408a8dff11f6293a076c02700d203b401181cf03aa37a40e380ef1a81071e02580791b9a054401a8ccf0d16012c00f80330046074403a82bf106220bc6d991512306471425e82e9045e158c70e8dff06ae1a543d687791c42497467a81b30e11054603c8dcd0d16007c01981cf03aa01d471d8831059e454429880ce80f3008c01c852d240d009e034806f004605440138017003e007400d8e4b09ae0dc2013c15100d2008c03c81c7004e159c2658e4b00721442013c06902a201e401983071c9600e401a80371b0637543a98026860f01a40a88079038e00cc26b8d5b226e012403a8d8328ee0e020e3c0230a56028c01981c7039e0754004804300d6019406782ed09ae34dc03a8bfd1ab60c1c647407982a201a401980230886073c21c81d5096601e41ad80090086019418b852b1816033c16782ed00ea38ec698913307010d6e03c815100460d6c2b3c4430872302c89b831686b701e433f84b302a200cc3e2913728ee0d6c0228075070320bc1e2874912724c34636435b990a0e0402488d480f301a40a88e4b006e00d4364867f0066008c1ad807919764ad465f8cd280f300cc0a88e4b00d200d401b867f06b6008c2b3883122a2460c29582e90afe00cc01184df1a7a382c8cc8695059e01e22bfc7c50966137c5fc45679c9600d401b867f06b601ac03a8001008a066c5a28d3507024ad468a43818c0a17ec2f98601226e32921adc009126a24e48a89183078a12f403a8001008e06341ad8caf0d0a332a1adc56706b5009e0e88d3719861a046ea86a50dae24d449c9183078a009c00083811b4e06343848cea8acf044411743719a6e330c34c887505da091c1bd82b882a301a40a88371002e007c00e8023039e075429580cf05da159a1b8c3710669159e69b84e91a790dc601186e706e214ac2bf4371806e00e400480a3006618142fd85f30c020b3c1b891512306466469d85671a6d0dc61b8883100e90dc60ea81d10096012402283708aff00dc01a8039014600cc0e8857f106201d4000804b0092011c0c68dc5198e34e46af8cef0cfe0afc3848daa8aff00cc01191830afe330c8ad8d370e9a1a04117872706be1a546ec457fa306454401980230cfe12f42b18567198e34e4174822f1bea0d5c088869500021eb439383c50ef21d3449c8df90d4e484a2b3c67f0066071c02586a900ea20bc8e284cf0cce1f6c3ee881689b7002489b415180d200cc0e981cf03a205442b3857f0b2e37c4352875309b64ad433f8935127245441e284bd00ea00042b18043008e06346778181076236ac0cf9271198d136e019802303a607546e28039002a136c02193728b2f028c0198023038e073c0ea804b0d5201d4418882f078a45448c191c51272133c2cc8c01102a))))) (q (q (q (ReplayFast.packedGroup 6 0x16f2171c45d05c648f43f74c8b8692322a435c2bd10d5354e1c486991aa54c3622e90a0a6130acc15d805d04e14bfe017813ea5f318b438a88009b4f369c1714df9825e37e2971c06103014b6635e8270a5a7016404552cf8a7e17942ce52ada1be1272955c48721994656086919482fb191c0be820ca5471b143df486b8e6e21aa94ec7b50a9a055c2ce529b8d8e1efa94cc487222d4a567418e7105223a1a8c1c5ff0be216227cad1831cce3dec1438f94a5270dfca095287a1fe126a907c035241d4a163da927f8a9a1f6e31f87daa4eb20448a94fd78c2e49d27e2c63128260dfc4004e739ce63f5c9c78e929ce739cc14382931f8949f630b845124eb04340f0527380b2017418b527182da4f32932c7df08d2330c17885f306fa2002930ce971ffe09e47ed4e739ce609ec740525d821a43ca919c4690472392a918c4870955457e35c915f0f7d48be2fb80b90141488e14a829904fe400a872c45f21c93ac6758828d1cfd48869c48d310409481e7468e9705023ac28fec3490779376622f861d1bb147e61048061219947c62348135017e07a28f6c08b23ae00bc0f451e79ef23b841848f8ca3c7488410251d7805a022a8ded1bb184a0a5c61a51bb9842360414d8d90a333016c0c04e3b9c763a32640c62b190109b6363806304d9465622f90e510c24f1a8c4c05924413dae929805b01153986730828f05063daa730ce6304ee39828c1d183050a0a0c73551839efe0a6c7315165901612aa8afc66f0dc145761b78448a2b701649695159a00e3a341478fd0a267414c7ad81991d5943ae02d8186a1cf00340c350e180ba4bfa867c05d04dd420e24290bea01740b4814874f20553fee19f838e9fd712348734c698e2631a2725c0bf05dd329e3158ca69c7f4b3c426826900ce16e271dce7f04f63ac271bc47707aa126a714c2c705e138964078f909c3b114c3f54e19a43a34aa70ac2c308da1c5c400837d05e1383e4088f909c17028c703c23105e5380e37982e29bff08dc1c34df9846e0e323ffc7150ffd37d638c82f09be317b42da4ded80b201840de4de9836608226f2c16f09a616e26f0c5ed0bfa14ba6eec3ed082937663f691250a21375630490dc9ba31f8c16384489233059c48c4dcd8f0e0e326a4c0c51a9137160b0939c9b77074c1a590e69b57187422f8dab03c1357e0708d5e9b6f092c7fd4db3844a0e1a6d5d12521a9369e447885c9b2f08e49044d93a19a02546774d8f8f4e0e2a6c5c123026a0052638c6df18e1361e87f849c9b0711ec1f78c070e11329636f8ca49aff11ac9114d73a19207f258fc47908f62c7a6b7c17b041135ae2838cee9acf053c0d14d63887a10bc1c44d5f81be00526adc34d0f09355e7cc8fb50f9a3f0a6a9c3890716354601d82429a9b0d2c00a4d4ba1ce0d3433b486ba35212044354d498c5e07c26a2c875071d35063c3838e9a7b048c00a4d3b863234c418e4d39893e34b40f74d37a5f6112269ac9710a6134c6031826e9a5b00d40654cfd83de127c01a921e99f343fc20a4cf5869a112263ccc79071d330e2348cc299df08248668ceb80c2039a672d0c9092d338601c84c899bf004c0c34cd38efe19da665c05d04d1331e26085cf0b19330e1788caf86d21122655c23118c9329e09c81f093b718ac4ed4ca584b2022415c4ca18aae161a64fc2c726b1326e467849a992f11ec0fe4c9388de031417a4c8f919e1272645c48b08913226118857f070d30ae2358c2a990b055c31f81fa9907233c40c4c8188d204e406281f098ff1bf49fa4c7d87d6105263cc43d05ed31d6235849e98e30224636c231057531a6234823b18cb0b0c1784c618e7a1cfc33b42238bfa088a61dc6ab1875317e0e7945298bb182c2b84c57809243aa396c00b0e59314e31b90f0863f01f418f4c4f843a5142626c63f28bd312e3169436988f0f9c9f64c4388ae433a61fc46926811f760159322809f013c93a46e58fba1b92488c7dd122123e63ee88f89077073441d4b0988b62c22288c45f0a2130be015935c84c31afc130415b80ae056a174c02905d130ae31590828f8716ac3e14c278d264e4260bc2812461304602a925c9817121c8f44c0588a64382600d0fd236d2ffe8fc87c90f9a413a48dc1cf12350e9623281ec87031a641d2437386e60e021adc69b06b52ff601f931897f3119c9fb4bf78c6250a25c9c03f24652dfe243943a968b183432942dda7d60b72584c61b28b92b6e32285cd0cc92b460f7944f0195276e24f81ef012a45a24a0c25f00b20ad249fc13703e123ee22f861d10b225c40f0930921a9228630a810d08be078243fc46d02661e8c1c5487b84b248aa43cc46f2751214612e873f2261211631d81570b3a42c42eb882c906f052c858481b8c6e1844328481987de105240acc6718ca181a3edc81b03f51f1623581ec8eeb023c010883e8e1318fc0a681fa8d0b0cac8e54667844219522ddc80522b1166624488788b2f147c329457f887a10b411882f08acf0c6418e809525b114c622990a08a2318740f144e58e421ffa1d2c03705da091a1d1c3a5083e0e8a1c0c0f50ef90dc6024930c86b700f497c435980561a2c25e433580b603cc0d48186860f074c0ea81c6857f169c3e042418d2a16ea0a9c7f10213198c40540b5841e085c4d640a98a4e1c8a013c0b5004e30bc084802302a6) (ReplayFast.packedGroup 6 0x27844c1919513b15556aaa8e8504ea39daaaac28b04fe3f22aa9c1cf101e48743188606a9b7101409994daa65f2c4c5848abea5cf0d2c973482d86964cba0fcc63b105a07e2aa8c47b0939553ea2f80c895ef183c308860d15ed55364db832d137d552e3ce9204aa93183c3068a3295f7183c308860b15f5338634b8ce0964700bc1c74b0b96460fb41eb8b0aaa8f1144227845315bd551631d882d03f535ce23d8d72a52b2704057899a995f0dd465750038c6e19427efcfdf2a8a400c13d8293252955167ef829b050a4a52801ce75050e3f1a7efcfdf200609dc1479294a007400c13c8e9a9fbf3f7c7e582831cf15136a2689a7043a2632aa1c5ab0411408ea9889be9ff310f4217838e9d273a4c7fa8ff905363a02749d0231d260a147475023850e0a0c811554182d617242da553f80c2018c8fe5431a862087c10c899aaa7b183c3068b32aa77431c8d54d4d9a9a11227c0c30305fa3e02a9cd0df082954de339866b0f4d4ab622992ad1c3954d64dc89bf064e26d2171c2bd0f1a1c1417155338a62114c8805531936e0c8c4dc552f9d920b6c7ea552d8502056aa95c01910e12c8e58683db164554a623c918d26962c6aa93d525042e08844df5525930208644c655238c7611ec1734d8f87161de498c8d8eaa43113c22989f499bf003c66f551f802200240a241f78902072c0fb41ff8c7e055c0ff5141961243fc9a548a5914a0d9289ec48309592b2e31491a70ff90e7e22f885912e2144456580a329910c163c9913c83ef431c45688bb03ee0c141cf4be982da098c1e143a788920e9c18b4079a28201e25dfc69d0f512eee5dd8be9177d2eee3c78bbaaa3b18ac0f7551b87f610041aa551980c2060a071c0e325c5392e1198e4aaa2f02fc09481e8aa1b0ed420643b9877254329aec00b26b95456005800901c9544e12280110cde0d52875d47121d55446018808a81c7004c00880e299a7334c303550f86aa1122a86c0f92a171e041aa53a388fe4e8a7f9c4571fe553e6a09811d29f250fa7f9c6171fe507ae317812903d552460b19490aa13114c1e592a12a0f437c8e54d6f8c8e35ba6a4c46f1a9154161438ffea93f527c1aa493f8c5611bc05f893eaa07191c9314bbb8f1a2eeaa80c2271ed953b637f94ec86130c247ff54ff889a0d92a7ec6ff180953ee01d82ee83d703040f554f9a89e357aa7bc4530fd953d689a944f15a2487ca2451cf8d8a473a6b5c5f71ad553ce08890f2a9e3101c9f254ef857a115421454ed8f1e1fa2a75c71919251fbe22c87eea9d319ac34c9308a9cf002c0098142a9cb504ca278142a9c725c463f54e1a24e4b6a272c47109c933e61f08cf91885537e14f82eea9bb5204a2b83a2a98708cca6154db8b9e195aa6cc4710891447e22b911ea9af08d417954d58c4e130429754d385de1b9ca68c6990e4544f622b913d2905533e3da87d0a99b004c00880e6a99719b43d44be98f262fa2a64c6f305e5531e366806f0569531601a813ca987030c17747838f0615741aa54c188e21c84a37910ca97f1c5ca3787faa97b03fc1b054bb86a20efa1b1c34106c552e612c848922610d4e3f08353089152de009800d019152d600980c8a78b120c9e254b38dbe1dcaa58c45918fd52bea419125254152b61f09287188552ae04182baa27b045489e54a9805a032288cc4872231529e1a783c0a94b121ca51c463095951d630e9474a94302240e0549fa2560c82089c2b302260ae2a4ec48527891e4624183fb09511e2e3c587910cd1526e08a879306c9526635d867682fb122c0be54978ef251043df5495890e16ea69ec599087a21ea42dcd3d10b5447e88f88c729270f8c24d5491869e21eaa47c5590aae0d52089c0312849041608281131045372634a8dc8a91b098c18b548b85864444a44c2f1006e521e3498244a90b1a3c37086730f5151d6a3a9104a907115c30b811503c1520623b849aa247117c30e885912e2448a642c47f190951fe33587a8a247144489187eca8fb05841aa531f90b2078201fc03f263d4e8e0ab863f07424e8c0fd547b8d1e1ea2a3cc05901cd51de24284a8a27b44f41b2547592f220ac6215471801a0044045546f85ea0bc4a36c037267951a627185b4a8cb4be44085461807646b2a2fc037006a0e1aa2ec48d094d514e24285baa8a3062c0de5437889e0b7aa14c7b52061439e9f690e701954fde004813ea7eb0e2c01d8388a7e70c7418c806324054fb6007800901954fae23687a327cf18a440053cd898e04ec8b053c7891a4f1a9e4c6270a5e17f42c753a788d64e9a9e3d1ed01c2016c10253a9a70e00c41c353a782564c8c9fe53978daa4e5c85053a58ce61b829cfd16f093d4e6623091faa72f1e3471953958bae16729c8c477092d4e3e2e0855509824582392c6950e4925a645b8968a70f0e1c98c8242a70b016490153798d321c929bbc25d063549ee3f1927aa6e715542e0862726db13042c3417982f205cc00a5367a6be019c18b4cf58fc233d29b0c035006e0e329afc31d062e1b0c137535d8012039a949d29317ed4d6e3c48816a6a31de489787a6a0731ed481c534f8b82162a6ffc46b026a37fa9a5c44f09394d1e3d18d7ea683219c69ec85303451cb6615846b039e18bc987891b0e5a34f463a532b8f0e03fc8795323a6324e541c35319870e1a741c5523d8f62)) (q (ReplayFast.packedGroup 6 0x57dcaf855fb80b606340ce8d6519720cd48b785f9087617c42e08d93215a46b2afbc0572bd71f346fd55cd9a36015c68952c19b5a015c6ac51558d821d2a6c0c7cd1b6124f63a48d551b024b0467387cd1b42363427385ab1b1257343e044f185520ab43ef88d3127a36446c087cf1b3a1a743e68da11b1a13c46c291550cfe158c25e8581005232f249ec93305520a841568273087611041308db51ad2138c6f580572bd61ec449e839900f60efc7008cf7110606c4471914d0b260cd46688db5086610ec2538d23092a067454955eb855a0a8413982a9126609846b484e31bd61ad402b8e232bd6094c44188e3229a164cafb95f58d7e57d2afbc44508760c646da84330876129c691849513f957d63f087bcabdf19ac3de55eb855a388c1508d690fc60bec17f8e1b2a5b1afc3a551f78fc61f8434f86769b730bec3a542618fc6180c22385f90be209844b9869f239e57ba4b9c7e312e635646d486ab256a484c6de874d23ed25ce3f186030fc2111c2fc85f112e6473c33b86c11b724d0e3e68dde9b734ad43e68e4098a338ac95a8dd292e71a6434e89730d561f3c6ba497392e61f3c71642618fc657acafa95f904c20bec6288db91aba57c490986bf05f136e63e789731b7237bc6fb8de702a637f26dcc7e12a5a220c471914d0b2636e43e688df1bbd36e63e7897324261f343a691ef2bed3146afc87e30fbe36a4909874d0eaa449c6e18c511b710986afc82611b524d0c90955f98d521aac6b042618fc625ccafc86bf0e861d349098dd304c2378aafcc7cf12e61f34afbc08d1c8e38440a98e4cabeb1f8c3f0869f0cee1afcaf755f39ab257c63e68d78abdf57bc2788db0abdf13c4af6c7cd1c2157aeaf58df3256a371c2788de6abd71aa4af58dbd12e61f3c7158e3d1c12054c72255eb8d521d4c95a86d70cf613b4af4d5e51ba6372c0a98de2abcf1d2460b8d710a723582af2c67f0cfa376aaf1c54127051ff623387fcab87187cae155e18c0e003c2854ec785ae3b1aaefc6fd00e528c6aef8a470e0a28c2aefc7010dfe28caaeec46503d10dbe1b78092a3b71aac8ed41f788f611341a0849703ee231242dc10d10b63f5a185c4790656127420c830a90d7036c43555db88ba1bfc03942e78c76183c17355d987ae5202aebc10d043a4394479881aabab19142438208aba7104c1e055d1803e1a0c25e4a798542475a0f3c7870ac629bc0a0879503ce200453c546d86fa51b292dc01f05361aa492d9212ab9f410c13e901eab9b0e4c93b55c79d5a067c7965159a2b20a0c13b8e7e928b571c4a251f5803247d26cdc01d1b35572e02491f584fe01d28a6c6b523e93dee28a802522993dbe7b78f7b04f2399aae4c6432625571e46d84bea7ef00449fb55c588c255ec2554b518e022d42ae1c5870bea19926b7c4871add300622683310dfe3002ae0c14b08fe55123fec8070ff956fe31281f0a197187c2df90ca98f311a41188c78ab7b1874326914b21a94ac6a2c87230fc64ac2addc467100e12b2adcc331269556de36a83db0fa94b961a483f925c915be4b08e1c8a1f1e3430c87d90a9a18dc9f1891d123e23f44b8856f0fd61f9c20d850f107956d62319306ab67114c19886ff275e4d2a3acc759129a248aad8c331093156be24d95ad8a3e1952ad5c611136556a623388050ffd569e1e5849892cf24344b353598c962042386c70d26b1569638d879f1001524e2269492a3b3036c8ec55a38c9620442724f1fa5421e5478f55a188ae078294ec63f253932961ff8ca482a71dbc0a9558f842a563a0ffc47f03fd52461ff94909bf310146fc523188ca48c26e2c1211b892b6e30f8ada9aef1a3c6bb4c4f88ae313aacfc443004e1bcc21882f4a85f19aca1753258d564c92974c06125d10b7622a82dca69311a49a448458f6a2112039c60f00e5565e2618f8900295556228959686a7074c1a95223aaaa488a5d2c47908ee2e92acec45d0fd5566e22d81e2ab332164ab85597a50e078a416c11f1059565604b8448967718ec31b8b3aab2718ec4e55591a24a4f62ac7c47b0e1156360339228ab17216428880a308d20bd421e88faa18b23ec288843d2189472623d91c8ab134f644f55587891e1122ac2c00f0012031aac1c6c90ced33862968ce08de345cc2d942cd859a1bc2ac0c451234555fe22d81e0aafb11b4400557b886a10ac1c455798caa55de28f84148197004c00680caaaeb03dc09f4d9788d20bc46cb82f4a37b18c440051bba37a46ea04dc09b08914b9e006834b024e4e1a653c46b194d02d632580b49f1315649734f799cca3e241438f78aa970d34aa54c8b83a2322aab9c71727d546f68de8295053236d274dcd8b093d3a4e74d8e92aae311440f14bd78c1a182c5eb554daa9a26d2ab7c6990e554d869b0921e905b1574416556d8c1a182c517552b82e247f2633cde718ce30c4702952b1c012b463189135012a2b42ab5c68f0d260e227e2c46d1f892f6e307860b17b555a6864934aaacf1ed47ac48f591ea2332ab2c9f7140e0c8c5164af58906121442649818c2218343058af4816b02d44c0821d133502d605a9563842625faab0c8270fa5557e4e5955d842e2662aadc6110c162b4aa22c46d288a2002aacc46b026a00e40f452239faa3fdc13c8e909d37488c74d8281052e3a0a74dd2231d0e09f474d5557933a) (q (ReplayFast.packedGroup 6 0x35d421f87c91af110fe3f085a6870302a42748d64857f1f8495140a9815224cc3a4804f11020e04610825304e6462c62087c9188a30c415f8393076a251c60942bf8fc20afc8908c2d264e30f2054c04f11020e0461082530d5609cc2968c290d3e02a48c5843f188102a63f187df0e9a1d540548c388a5b013c44083811842094c355852d18821f24622867d1891169e36285a70f7919f613987e10fbe484c95a874d187a20341fd91208a5b462c44043819102462c1298c170e9224cc13988810a5a483461d8883078a01248fa86ab0fc61f7caf286d70e9a0e043e48c77102a38b21c0c253182e1d24499827319221aac36b874d00922204296920d11aa30ec44183c523ea238c8a685930cfa31ec3e086bf07ee31441c08c7298f71f8c3ef808d18f6205617693788cfb1f8c3a08dbd1c8114b61298c170e9224cc355888104e6462c296867d1b3914b61298c1711060f143a489331922238c8a68593009247d461d86030bf217c42ff852d09d238141c088148a5b47dc265825311020aac1fb82310a5a1f043e486cb19ae0232648cc170e9224cc1298273192232546c686ab1b96484c95a8c3b0e9a38246f38d251c09345e33f9282992b135c6f34c9189d2305c3a4893311060f1443e91510092094c3f187df09be36246e391f51876007c8d98c631bde143434c82ed0e55319e6fb87c91bf5305e44087e10fbe3254139888104a6319c68b92c112720f14947804904e622041298c671a2e24e41e28933238a499c60b86ab04aa0e4c1b882fb1bae3244974925f19da01848aa8dc7229a164c9408075003633128aac7e322a94ba66eb87e32a5a377a960d5e504e6012493386ab04aa0e4c1b882fb0dae1d3497487c926aa007c1b8832b2b9620c48a892c125054d563f08ddf2242375a974c0eb1c794b063ef87930f1a2f8c2008bc49a2f1aac0248d852316367433e867f126a24e48a883c525060ba49b88563197a063401d837b028603cc67381951a2d462e3f087df1929319e633918aa41b1aac3f087df0cfa32546ce467d8fbe19f436b8d8d0e9a04246d2518b89d23632675c06501cd14b634f87e30fbe0df41188e2d18ee14b43954c9980c2462a64ac37d177d319e139804924ce094c60b91f706e20bec9068939078a47d496086c10d7e319c64a8dfb18c6497c04a8ceb19e1319e8fb827304a60124933920d12664b0435f86c106e20bec44082ab009e03ac3b184e9182e38446338c9924be02549aa8cf2a41b09cc024926723ee094c44082ab241a1afc960c4e91c1148368fb92c10d824832960d1f709ae1b2a61dc755187548368fb837105f61b2c075874d0ed21d8c61d8e3884a72204155920d11020aac0278c351b9e007c9608d691b2209cc1298883078a572a129c0490fc64ba471186b304a6095417d874b0d8237aca4c95cd91ca20e4ae554998f6a4532974c7e30fc21afc890874b07260bec12752c191020aac0278c351ad201246c882731c36499c44183c5241a373c947c01f2b9548362748e009a4701dc0d08d229b7b1f843de87bf0b260e4c906914c9b731f8c3f094989ae303cc0d6818699ff067c9b84ca98fc6180c22385f90be2377c8e78dc6991b1f3c7064c87833e3332278c69f0fc21f7c2784a8b8f9e3102512c7cd188915f63ef87c91b0236fc2be9536927b0cec6e149378fbe04246c04881809e0ae434986d9073116963e58e1f1c0213c62be87a687331f8c3f08676867710cc17cc43b0fbe129c40642618b6a1f020d8c957110101eea1889c5144e08444d640539b861f347264051abda36c2027c2ad00a2013c2718dea809f0144156827309e21d241548db5054235a46c8805319ee471402b86b502b649dc8a69267009e0bec1c9807b0b26169470d40538fc6014c947839724ce1a8c1278db91c35014627891c50e920aa415082730fc610ec220893d00a20ef40d886ab05f2098467942f985f233a419d8d05073249dc2738cf08677139c678805702b6453493382fb0b26169467f42f98d561f8c130c053251e497c12992671b7a370417d952c83630a84220843b055201441de827309e224f48e284450fc217e467184e32bf2358402a8c11099e35e42c987c70d7e0c64af38c87041203a2028c2a100a2138cafc405184e60a8415484f1127a1d243f0805104c2305c12a839300f606c436285b10f8d06c68e282730e92499c12a839304a60bec3e087e30b26133c19d407b84e613c48e282a900f632342718dad229a164c6d881b125d101ee13984f10e9201ec65484e31bf602248e2914d0b2609cc974426180a209cc15082a909e224f48e284e31ac2133c2c982f92bea098217ccd59088a10cc2fc843b0be20c64af38d71190e1d4c2538d13092a03a46c9808903de513451385471451098615082a92be50146af8919d2be209cc15082a909e224f43a487e300a2015c13082f905fe0ceea968df285f3015c9608273086610ec1288393094e573424a8a8b033a379c66485ab0669098622287e108760bec18c82510d7e0e4c3e385ab1bcd014615082a9258257c413984f1127a098449b88a300621f8c222843b00a20bec18c86bf2b9a125417c833a80a357dc6b092c1086610ec25395cd00a2321c07484952886133451255f7a58210cc21d84a72b9a1254afd808913192a2e0448a8aabe30a8415484e32582) (ReplayFast.packedGroup 6 0x49dc1408cbd1b0a0ba48a889351449094e151918b127a1f8c3f085f10bfe042460b858f13261aa465887bd0f7e164c2d583930766335c02b8c91229a1d0c47282fb04a5335e6ae8cb919c60ba402a928a99630a8c08486c71afa1afc36382a3231624f40848c170be217fc2c7899319220e4c3e0859318264532648c2a32316042464a8c909827304c4704c95982621f2648c0570546462caf286a90212095c6488a25126a304e8a88c1299231cdc7224a2589ea28924c9cdcf19a20ba42b688d30e92471463d86a30d8e1afc6b48e1b00ae45342c989930f8131ee3f087bd0f7e164c1d9914d1ad1305e49e804f18120dec0db866b081e0ecc27a8c17186a35a46de8c3784fe364260bcc491afa30461438dbc944b305c36b42a380a624f4265804f0fc217e42f885ff1c02372c70886a92316161c70682a3144a3334604866b0f7a482c3df4a2589961f842ff85f92226359402b82e90ada234c3a491c5229a164c8f787c11c12264e1c982570e6e2fba151c74d1b96380402785f10bfe13ec25892d70b0e38346b282a3199a15b492782811b190a8e018837b036a51c40a14053927a132c61b80531c02264c27d4053986e24f48c584f500a60a8c61a405380a630dc512918b0a8e1ac449e804f003e325460481b70cf21a646488c7b126a24cc8a891c5250630442b1852d19f621c46734c91809e302433c81b70f62132c2fc85ff192216f467b8c1111c2454497992829923462c70f804f181219ac1bd81b7271232446b488d3081e1d241c98d9104fe49da64ac053186e28948c585470d6224f42f885ff0b1e325470f8cd105d2234c8e28c11168e33dc2c981b30ba5325600f804b23161ac433f8c7b126a24e48a883c500ea0a6464a82e91b39325614c8cbc98f71d3436b829918f5324634382e9250633442b1852c98f71f246ce4c37927a30dc6c08e0091c7383434e88e2986f30dc49e84f11c4d30de5128053127a30dc63bc4f5237530de3a686b1242624e41e287cd09ea309405bc04b016d289649e85a71b9d014e5128053186e2a2e3e48109151531ce3ef880a986f24dc51249938962264a029c93d00a6389a60bcc49050e35f2029c7b1135a462c0294c139c92378c1748cda981300ec9b14a8ba3163832512c93d1c02042471349378f6224dc02949ad9c4e1f2472441098fbe04224c9c7c91c19251e4058e12927b13cc49e8693009e17c42ff894711c6161c6c68dcb1c1a264c66693650f9636c24c9c56d05d2234c8e28c1119e62dd413f82951aca466c6d849478d261f8c3f089470d7219da4a3c4f31c21238e02787e10fbe4dec471493d89ee13cc61848e3a3061e9a46ac7e30fbe1db439147719bfa198c3ef8771101502d605a8c3713251caea268993144e086c4d64397872e12545b345a78f9a1f246d4918b1bb515f63e48e3c85471f246204253910a095a054c6931b71013e2be80a90546094c3958deb1b120a7c6d6804f04e623546f985a7256923563f186c30e82220e3b48dfc9103011c0cc93708e5702a42d2869d053e1cac05482a3102b137c700472b8e56137c6d8472b8f9e137c70646ab9c0219f66468db08afb19f412980a9053e0a8c6e38da91b9e169434e857c8cfb094c054829f05461a7c8fb85a50d8e36b4af58dea8b4f24e41e280010342346a2d2c7e30fc2560a2bec7cf1bb5013e12980a9053e0a8c02787e30fc230d46128c2d0d92169433b433b8fc61f7c9bc872305da143460480252365094e129804f0afa30a405482a3186a1aa414f8c2504e61f843ef85a70f9e31046248bbf0f4e0e1419d8563181e1d3492745a781520a8c0278253186a0a7c61285a58d3a2a2a2bec0a90546013c1298c35053e30948fb86c7144913c6219843b0cc6129c90e43818fc61b0c3a087691c4d094e05482a304a61f8c3f083810d461ac43568e231c361efc12c874a870302a4151829f04a636d4025827307021a7434f8e1f1b9e1f2c00f8e231c0210fc2c985ab168e49bc67b438181520a8c14f82531b6a012c26582730fc217e42ff83811b9e007c2788e1f0f96388c21f8593168e239441c8077222616ac0cc8cf689e3007c05482a3053e36d413987e30fc21f7c5df87a704620e142b18cd1033e01dc41891512ba212e470b850d0e550e0605482a3053e36d43f087df23ee1b1c2d28e2284a702a412991f70d8e0e043e787cd1c2213c472343818152094c8fb86c7053e15f46e042538d52012c054829f04e60e046d485a704a6484a2d3c01f255d0e061c080a9053e169c33e8e0d0d56066468087cd1c8e16ac21f46ab8096496c3a6833b1c9119f602580a904e61f843ef869d0cfa0e143559371106245443d385631a2d1aae0cf8199199a32c43e187cd19b119f63f087df177d169e1c08ddb0b4e06340cf81991b963314676858122f9169e354827325522d1c2c980a90b4e33b49a187e10d8e0eec3e345a78b261f8460892b31bbd0e06054829f07021f3c6d4438184e602a414f804b003e4abc1c0443f8fc24aca1c0c6a924261f3c129c74d127902a6139888104a602a41c08d5d087e57e46b2867d126a45442d3467d8fbe484c3a681091af9169e0548253009e30741c08d5d110209cc21f8d611aca462c6ba82e9197200ec68b8563036e0dec0a180f319c6012c49c83c526e20654689452d80764b2a21fcd652316)))) (q (q (ReplayFast.packedGroup 6 0x426027800117fa042402780a926f601546668001007e0df46d891f70d4613b427584d7186238046f38c8700360a6c0258077078a24e42a4874d0dae19ec702876f1c25042622284330a52149c17a40a980aa013c000869f0be21f7c2ff80a91812162caf193830a86251a054c0551b6200042758055191a380402ac4e90001014e22f91011845009603092028003000402980251bd6014c3b88de6804b000405488148003000401287e300aa138c61e86c10e821da4624405580a60154616402580020094029806f0d9a13ec6f98883021237f20f3c2870092476a012c4df00021f8c70486c10e821da470940018002009426f8d8c804b014c6c440018002138c000802509be30c2012c04f0532278a000c0010cf61bcc0298dc71ef6318c01292b5126a45441428c2d2ba20a8c2b1804f086651b46fb82e91bce33240db837b0a5a079c67881951a350a8e0278433087636b468d84a7092a2752142c05300ab13d46f3402580a60a5c14082991b5a358419b8c2c8003014c02780551b8e37bc43a8c631b1200941428deb000230b41518297050236b46b08337a5ae12c463342a3809e21d46318025050a37ac6c482a31be64ad449a915123661434136876f1bf90a8e3ef876304da15044058dfc8003013c43a8c63004a0a146f58d890fc60a6400092b51be61d8c13685370a1a35848d98003a3ba572a000c67f009e21d46318025126a24e48a88841078a0ce425e800100ea0b3c2b1818d0006011c0588cf103ae0434a308cc8850b362434c87e30fc21db427b8c2d050a358435e8676850b1f8c13f80492b9620bc3a4926723fe37ca02ac04f0fc61f8405480551b9e385c43a869918d6169433b8d91004a35a435186c11c360bfc11e84e3186908f613f8049269a572a02ac7e30fc2015436086770e821a643b48e3880ab08f414285a50d32138c02a4285850a355414384e318410a16140829909c6307211ec33b047a0a146ca833722720ce2142c7e30fbe0a8c71593790a860a12151d2b5126a45441518339809e4fec142801706710cee0298dd30d32169c654423d8fc6180c22385f90be208f419b8c51256a1a642d291cf12e639048c5857c866f1f8c30184470bf217c46cc8d950d4a1a6490991cf0e9a368449b8a8b1b4908f6027893522a208f46ca887518b600948d9850d04da1dbc6d2423d847a137c704423d926a454433f823d09be138c702869904da0cec286801f097508f63f0823d0d8a4f2c151c4df1c0908f649987490546013c22287e1086617e421d85ff16aa1b248a7806b0b4a4f2c11e84d505ea159c26f81770b6d0a8e151876f1ada138c17f837118710a8e6be82ff06e2138c62442858fc61f7cab7426d8fc61f7ca68425392c64a0a02acc3905323652029c25304da014c02a87cf1b610156029826d04a6015412984f080ab1f3c6e1405380a624f47118e011b9e094c3f0843b08820a1433587bd0f7e164c2d58cf7077a0cdc02a8db5003e066463b8077105e471426786ad0702386a142c053127a388c1298e011b9e09b43f187e1050a0a8c3638676854736d46b482a3066f13d461a42a380ae007c1418dbd0d7e386c29c8c9d054620bc69142a38e9247144989277229a33dc1c98593035a3262142cdb51b9e1e1c02787e30fc210cc2f884410bfe0e2c2c78cd1048a0d742b6803116be19dc61a86c7050635a2136c253127a0a147008c77050a24f41298e011c3e1f7c34e87e100a6388c3d382a31c2e2efc027937b1b9e36442b18cd100521a0c25e88d7114610cc2208e270cc6042490e87690e9a124470d8f7b0a7231ac64e9323059e0cdc17d82ff04da35a2151c1531c4d0a16142867f0cf657a2142c25300a61f5c3a18935126624e48a891c5078a238c1428dbf1806376c15187c309ea31023e1c6a9003e4a0c4408b470976153431e84ff0c262422142c253009e4dec14287c31b52331427a8c290096006c0cf80768f87013c9bd869d0fc21f7c3d38563097a345c01484f5181d1d0e47186a904a6013c3f087df0e861a749bd82850dae1d3408487a70ac6378c6e18cdb005212f446e88390f8613d462447c3809633fa142c04f26f61a74354825300a61f843ef82851b8236a466080290f4e158c25e88d3238a264c3e1843f19d2164c02a84ce9327356414384f518490a1614d8285144a1a743f087df09ea31143d385c1087d1d0e6df8c1105470a5c6ce425380a624f4151918b04a6387c72386a92bca20946ba87431266264c608c6d70e9a04247244993850236723a1c8251aea015c35487e1238a133c2c987bd0d7e38f4a338d9c84a70a8c029893d04a6388c6ef84f5188a007c72681090ede3684438808c84a70a8c8c5893d009e094c41287431ad2264c6688c090cd613d46de8c371869264e6e78687104a35a402b86b50be21f7c2ff80ff0ada0ba42c788d30e92471463d914d0d7e164c70d87c10726095c39c935b17e11d0e412874d0d521d0c6ae8993197215b49278d550532289627a8c1c93271d0c4128d5d009e302434c84f51ada30746aa801f10e120963f086c710491d0e8c595e50e9a013c3a187691326289414094671b7a375c33582e918123352512c04f1b0a0ba465e8c090cd613d46088c2093271aa48a889350dae0a1c14084f518411d0e124918b2bca1aa460b8c13229a164c3e08393192a) (q (ReplayFast.packedGroup 6 0x258a7c5c49b27161f4a7c0c45d2bbd3bbe397830906060bfc7774e958426520a727c2130ca223ccacd49339266393c7fe82791d293a3e7f782811f993a266728e8f04f23fd2727c28b04ea3a220cec19d1c9d06260c48e99033a394a0c4c18903363c8a786cf81032a066c7864f819ca6063c72d4f7b834206547a24e138c7e0534709457b8af63f9275fc457043652b216bc2d71d7d3dd62cb841485ab3db47ba82d51f153db616d82d91ed93de6041823305613dbe3d193309eaf1aec95b4a3184b2463a4f9d04b0f9642024f6ca3113da27cc37e89f4996b009c3798cb49e830c7442183169e3f357c18e4f138002111465482ef1da71d842b34e87801e00240644e7b890e56ea73ac15707a21ed423f90d8980f301c0fd4e6b8542433a1c5c34907f20e2a649c7211925399e24691e89cc70b2c3864c0f81fe303a730c14d2a893966079849e9ca3123470b4e458646472a720d2a122964f8a713c4650c4a14d4713849e9c7b43348fc89da9c7318dc6e34e2d814643ea713d5d51bd6302a70fc453275e1272327c54d0c9e4b342b8430785860c5c888830705dd386e37993ea9c2f19148f4815f0411384e10a847b1bfb4d040fd4dfb87de114c635c21518d537de86391a899ef47648d44c1188a20fbc9438cf68c2f185c08a8c109257053493f4255803a09e4024892b04a91e0635c87810ced37ce35a95cd168d37be042807f002937ae04a803502bd379e866842b03dd378e1c68bfd2791376e311864508e6127c29a944f23d2082404a815e9baf114c19995509b8f182c3284775a1ca1dd42884d95842a371a699c4532142437c43a4ce18c864b7262dc03919c2132434d880097831ba404c850a976f15345dac6151e3d2e1e3f085f90bfe444c02842618bf217fc15f8260970b1f842f887df0bfe1ea43d5869b0b112e0e5c38bb517061bf45c24bb58e0a1bfc5da4b87976e2e1c3808bc08e471f8c3ef868d0e4531560008c551a66316c16d8d94962b2ccc22e8b149b3701246cd4d4780020a3414c8c1898df00046994c55800231bc62a8d4698df0b5c16a8c6e847b006411e4dd38eaa1a0c01582d728d5315616c8c54983b09d41458c1c9aab00046aa8d3304f230826e7c7e11b971ae43de4dc787c231aa6e0c5550b7e161a436c2f505e202544364dbf89120b0c1a490e91b760754acf945f002a54fca464dbd88be02bc9ee4699887a10bc1c342e1844e0b8219cc3391e6e399c0c88f1286733c2c728818f1cb10cde19c8336860f1a6442140b3860e02ca6dcc00d24a136d67bc8db51cd609fc7bf4db585320a047314dad87be36ae19684149b5304ac9dd4da587f24cea6d1c44d277936764678d9988a257626c4c48b02d20fe49ab4c538f62314a6c2c9252ae620426c0c59728e535f622683e1093535d639b92ea9abb034c6ae4d25890634926b6c3f5231d0c267788309208135a624291309ac3118ca024d5d9f02479a6acc45b1fad34961fa93569a471e34ace4d1b9c7609e414990149a27039418d4d018c1e33fe96188d099f74b0c0544cf7843a3f5a678c465260d32a62228ca899db122c1044ce9851609d41468e8699cf00041774ce59f8e3f4c13f8e7499c70ff488e4cd799ca563a66ac435222d3346230894699933fc41408fd08ffb08743fe8c4e998b091c15d4cc188c6446265ec47b2b711f363e68cbd21361f2c82c4cbd8f921f3c83047cda0be42ac3e690989973101c4444cb1804e34543aa8d208eb31d6432a4ca980020bc264ec0ff1933028c0ef4c95a86a2c22648c45b05b2078a646c001088a10cc1784c87833e3c3263dc45318fd31de22991a298d7563c864947298cf053479d4c638c1e114c9214c51a9c6231a620c349270d30f6196934a98731134088879327aa126a61bd0bd123d30b638a93da9853189c2c744ab87ea12aa612c617182f1e4c8794c1388e21c5c3fd4c11a9064e342b84c0f87c61e3c22988d126de25ec20f8c9a981318a4601c8050e2e5002566c71718c92a2e4028924944b437ca394993880212ba4b9d38b0fa9258e23981f0928f0fd4982488188c2220249ec46d071524de3c68908926b0d041e887b5274524ce7ec8fcd04fe39ea498c403095d1ace35982569213114c9da48e388b243f495048d78b363d5a451c6472a81220e2bf8c3e91030d241fa838a90eb114c71b482f86920fd424183bc902b2c243fec8f30ca91f5e7308f6e8f87247c4b892a08ee3247c326476da1d2104a3b3c6430b650e061c090268e87190c2da46bf890e4e4a356c48523a51a9632286250cc91a7e246943a8cf717ac24f460385aa3b4a25dc4bb21c9169eac88b088b4b0fe4a95457d8656463229bc94d0ead14b624682088a4f1cdc278c329221512fe3c695bc8977449461144b18f0e03fc6d543ad81463762001c67f00064a0a1c0d0310b363d0203cc0290d160a2403c84be86e30eb496a435d8dce1bac18e433b8cd619c439343398222042c569433796be2b340868a6e8547012c00e8da285371d9c8e6428588ca41ca136c6450cc904263d192e48153117437f860f0fd901de25784a708ce202a02ac9010ca1013e31187fc800304242a08109009e02a49bd8055199a000401f837d1b6247dc35184ed09d6135c2a38c311c02379c1368c8700360a6c0258e0500ee19ec1e2893900a21b5c35f874f1c11) (ReplayFast.packedGroup 6 0x357a998c6250a6a127c01a932989163f0c04a91e8a64f504c6f59134a64b4f2c0e3532389060fec4444c038c62300a8bcc6410e6e036c8d4917925d53f4e1f78fd29ffb11a411883491ff94c862e98fb0a60b0b0ca5c85990e5e034c97552d587de55e207cc0f925a94bcea09811d226a513c7cd80bb12314ba61f78596a5bb42848a58dc6a5af0cac23c91a2a5ab019c0c3441986561062173c48101b60b9a965c91d1e413ace1eb85968cf708fc759867a99270b0c64952c390120a1228fc51f2bb136766ce8928a5831e1c49e52b988ce4c1a95ac37d21754ace1648178a55f0fd49cc52ad88a208440ab863f180d4aa63749152a1eb042c1f490f4a51f121c323928f0d7d49fe0f580bb0182246493f420d8c8e05ec10650f7a1ee3b7a8e2c44d2bb137b66f386e0818302ec06080149bcf1a3c34691bc98bf07b4215943a826f04dca09462b8dfe4712277c095037a37b427741378c8e155409281370c56317c0bd801509a647fa315c6470aaa18ac0e78207219a379c0bd843b25714a9e61b86508b0b16042c252a38c8e1afc243913528264a3e6f58208a51718c42aa87a302724d3a943c639124d4a169ec83232a0d4a0e2ae817502464a9a93fcded04093e6e2468d5f04090b5e30782d711a116162c28f9a9c7b11942438e3c8d2f11cc3188c5b12c600f41ad84c90d2e46f219ac1790669092e12583a2a4fb188c40386649e3b25c442c90e51e3a4352378c6430de149de8b38015098e1622937c7a322193946237885f0172127c05f8e50a4cf188c4018664a4bf1bcc3c391bca4b70f547e9c21b1fa54946261944a8c2f1e4c30b524f8f8238ea921c3d72a6548762e58664a427114ca39520d8f1a4ab2905c6fd184538762298e1d0f9651ca8ffc6472625479e23091f2912f0fbc0d188970fa1476e3c387d49a8b4fac3d18d44a2b30ccc20a41c7858610b41a782f1038e444249ec349127944569508bb512f2177c4808dc6a13b11cc31894f4a00f0f5c1ee83d115213f8e31188009f9f00d4a5a813e9f8719140bc82089f7f113cad8435980560d626c3cd8703c53eee38c913e9f67566448f4ad188e62b427d7c27f05163f3a7d1cfa31d3209e47ee4fa384ee0a0c73b4f9d802a04f40a180b92a393e5e01d94869f1f11bc0f74f83886a445229bc53712ed3c6610b95c086b30d6434593289d1b17ac1044e7185163a32144c27f1cfd09f613e82891ce13ba62fa858e9cdb1b7c15a4e3b8f6a000a20cc73701b610648854e1f842a46aa029c6fd00a537ce2c584c89a3745648038fe304f23a8261dd0111fda09e47564bfd9a3638ec7e882871fe124e61f689368f9f0f8c48447458c1e387a378c5550b7e16da36bc48d1ab908d611a8c648cff0664734467b97fa00ec2c6456da29e1bc218ac62d1001000e0018f8e82a7032ca7240b78cf60822001d20b23fe39b48ed8f9d000624e41e280b702a5000e0018f832416479c7d991db1f3a4ad47dd86c30dae0234373856d0e9a19fc18a87448cff479c7d98faf0ada3f0c331874d23b63e748ff8e6d003e482c774909d106245448d9850d0a9115b67d7920b23ce3ecc8ed8f9d0cfe15b236bcfaf2416479c7d991db1f3a19fc3aa856d8dae1aa426f8fa28007000c0a9cfa309be3eba001d1ff1cda01248ed8f9d003e482c95791e71f6647fc73691db1f3a007c26584fb187602347e181531f7e1f3c7cb8663000637cc2b1856d0b263c640db85d2a417479c7d98f8f053239b48ffc4f51f5d47de3f88240a3eb0d3ca0351dd8cea1c9a071c06123ba038a8f3c4f31f5d477607382010135476e2748faea3b3026429191a092c3183c3c7896111a146f623991bca3a70ff43e051cf86fa4cf28e5c00d0012061a8e2c45d066254e43f651bb989e23cc8aa518b87c643226ecc6fd1bb145f61f185969e473c8c0c88e98a2ab087440d4f6f8b863dba7ecc47f1fb136562268d949b7b186c6de4c25822a30927f5c1d11fd521ae192886a94f3017453c42238bea088a89cc001264132d60518cb499c316fc670512588c651da6e0c21b24f935b62418d6c993f187c6e0410988da042246ac68d11a92f0631695a48a4b14945e047118e22327a697c0011a5d30660008c189a8700046a14d3f800234fa6a7c0011a9d0e9e24483a6a2330a0499250e799be439a74dc46b1d35442e10c9522a2031154a764cf9843633e287ec33129f943ce34694e8a0730f7481c4d6787ba359a422c2191089088e3008222995f000465750df890616ea86cc3510f092dae3a98b6a991f4dec17948f78c1e2df22acc5590b11227616194ea883311e42ea85d90a7e227447b8419191d40766fb891c9ddf3bbc78282fd203935763ef94d899370f2464d42ff9aba0bfa864c61b2aa93a0e13a828d20293396672827505163a0a76fc3cb068253fa566c47115990bfe76f8ee705fe3b8285ec7630635426e0d98410a133114430d81e09e3b1e1c78e508189ae4c4a830c66520b3151c4064a3187ee28c27fec38909620e1a6c1c2151b053db613a828d20253b0e30a878d0add289622983e3144a234275ec2190c1e3fd416bd14b20050b5616a8ec31eda0b5c75e4ff58c1e38727ecc15725093f4e228928724f93f3632185b68b2f165c24d4fc78c763c8630786509e3b03fc8654eb98c1e4ab216dcf1d1d720b6c79049638c62))) (q (ReplayFast.packedGroup 6 0x34c91e8065250608ac020848b1a6501060fc84e709b2457411c81350081457606890b72a92034c91e928303f20194237920122ba07c42f88c8b1a65457606890b72a92034c91e928303f20194900846f039e457417754fd8f56540a91ed5930ca2247c4b8914d221628b28a6c9c3137e14c44e441f983f2362a6cdc66b0d72132427d4d8b8c96203c62bc0d11f6123964078fb083f3192c40785c103f21eaca8341f981a642dc2e0956d29fa07e405c85c90c96203c23780d10b26239424f856f0bda17ac91e41f981a20524a5a81f891cb37ac6c58fa51e7601640318e6f1f0a1ad48a68c5711ca3e6441c837b1b363dda88ac999147a284c0889114aa0f0344a81d1e11f8144565258a3d222a284aa7ed0b70b8255b42e480d301a23e3c2f685eb29fa15bc3d885bd029207e60fc89caa9fb0344a218d328adf28b44cc8a4b147a1e341f7856ea4ab495400a4d33945a26645258a3d1a66287aa7dc60f0c1628eaa7ad48729db00fc27d54e98f1a15c28aec00122b952d605c94b4a67b044488a51ff807e4cf42c34ceb8fbe191c2aa950323fe1e6430386c50f7e469c0be850919d549569009254a96b02fc0bd4e4b8586392aa1ac02f12c5508e0a180150172258aa0dc55b0f094fa6009855d1c61392e2378e4aa46702e441e51f1858643ec9f4923323e14fa6202823100fa508a41ec16f10794f8e0f8822b817208aa9ddc71722214dbe1a78d5ca3e302e400a51c788de17b42ae8f8f093e02fc0a151878a1619d433887bea2872fdc8de87171021363e21b91f924013176323848d219a08240ba8d5e91c3182c3068b30872f17246f240d191c2084c4d983972abe03443258c5d22864cfc4058cd599c64fe424288bd0586073ca0991351aba0474a5a4c5da286300c52580d122864fe423781ed147a461c50948e1872e272a41ec16500291ce6306878d0dfa471c4ba897712f223fc47489010c9a17842ef851d27d23172068c3972abe450c23783a527461ce45039143074a28f48a193a3107a504c08e91350172005402180a301fe0e5c4e5863b216e0e94ab68593146a284c9f18793123e23f462e85e701a120f68a183a5147a0e5c4e5863b149639045094739a1ba50540958403105a4ff42f685eb017200540b781bb00be16f466a8d8e899f1724267454fa4021122267c0151bde506a25ac63927c5034631d81cb01b613fc9f1891d123e23bc41e88e70a7e14f42a780d10e761ce425a892d11c2133a8c3c6391c81450e1cb8a2d21e708644e5504389a616d21cbc64729d211bc1cb848d0586433410480df02f602fca7d81e8872f53a41cb8647090e08240ba86bf16fe410c1b593baa087121c8fc846f01ce364c0058f9d2bb90dae3238487041205d48fc81d123e248046c991432bba17c41b54397872e407e516869d84422662250c34107964dba24ac06500290e5ea74943d02d6510c24a9043287a05aca74901f0d3a50f4a21849527fe53a4325943b086e05ac62f8647072e128440745259fbe278a1cbc5250f560e5a34ed43d288612549ff94e90c9605ac408869d2087407c205469da87610dca1e816b18be510c323869d203f4a0c09593fd0b9213ba34ed0b708de1494a1a8397a3c2417c7b4901f2086573c1cb4495a9d2192c62f90b72ada50ec23a8437086a510c3238a3d0d3a12542028a1309421e4c40787ab0b92423a34eca07143e28b44088a49065643cc2028a130a4a1f3c52544959b52128440787ab092a287450a8a090f1e0f8c82f44a1a16e11bc0e887170c6244d48de84a105e202e434e850b230d14960e88631226a4f6c5fb85250e3a461a879c4951b5311bc6d44495a1e61eac8f0904320be12541e88a0aa1e70744318913527b62fdc29290f3230d53a6a7494eb945a3f4610f89b29ce339c47e854e996fe538e4d994d9843a26629a2c699268a0e32a68c23121f60bcc3f88d629b970d446e551dd86e6024c8de866f23b952d62b394ada256024aa4cc0110012050a792c1911e4952362908548a4d706b49355139891a376a07cc0f9062d361e89c831a872311446c3422b817e00520aec22904562082003c15d0722001aa37c73724694b1e3bf92c6a8d71c743878676a8cf1e4c08894fea45f0d041e88304816f1234161846f117a02dc7cd8d5f123248bc86640b782c2047405b546188ae078aa2dc05b031551367439202a86b38bca3753dda256543a9eac42b1b254f261eb8684a53f3e6c2fa811d253d22f623795169043208445e53bd8c5e45140f592e10176047448c8f9aa18b216486253bb890e22229dac6d507ce1f529d7c45d25b94e8e09480bf2bb94e4e1ee8f48979f11dc5e751918fc246429c5c03b048939463128e50a66311bc998537187f61e44216887aa24b118483943718de6009c3468463224a0b0c8b18d690e160a9c35e8d310cee1f841b84f1f891a074438c8469058631a49998cf5191a030c6308dbb1e3d4d8e2758586a6b711ac9984bab88f22eaa74dc2c308de12340e88c6919ea48cc630831d1e3e038406f8dbb0be23a6a9aacdbb21d2061a48dd1451236484405d81791f354d3e05180ff0f0e1bcc26093c898db1004636534d87d225829a1c5d31f0d3f1e891891e986f183c61b8fc68f9f1e3c3e748aba7fe09a403392ba86cf1b541b383e711554d06044945aa6771234733820902c2) (q (ReplayFast.packedGroup 6 0x4cde2438b7f2886103c253512f8cde44ba923c5c1248d4cce3dd83c2a5ef156c3df52d584621a6487d52558d8a1642923d1a709a21b6427d50d98ab643628fac231268905de0bb91f4a1b31ee486c523d88c6191c35f91f9041205d49ae920110d9038e21e80e2a4771844909c60b15f9401e89f900705e10836009800d299a0832907d48905e9471e7d38f7d05023e1a7e4c4490f06542c2db427b9ffe40dc13d8fda9a6707141ad84fa8507471c699828f05063f228e3cfa3200145feae390529adf4d746b7510580c6016415c4d6f890e191c0e882091ade02742d150ef8586118c9be913e9edf2be437e8b049d67491c7344e858cd64bda6c3c6010f05360621e82c52a9d358e0e9917e9a9708c46b190fa954b183c3068aa49a8f351c61a4d339f463a1262bc555238d1e0e2ff878308912ece00a822b014101060208a2c8adf371c47988a08997407485a43038c523dba020c56f01a233ac2b7804109ca132c18180d11a5634a48748d330ee7170462b404181a215bc02085c11f610106181856f131a010426580d11a522ecc3b987171a5643a46998ceb8b923ec25d9c98d060603442b78d2b0e7a132c6948c690e7e352c2469593008243a46754773858611a499982f11b2e1dcc74382391b0d2b3623490ee8adf0c0c26584690082034432593591c32203c566823918ba564c2b7862d1c2a36fc675456f88d24eec566823104721c5c16180d11d0e44b490490e926be11d475943f3a7ea46b2181c0412b56132c068830317660fcc38b84e5220a15ba608c327140d0fce5d98c11008256ac26580d1220a564c92a86511252233c2e480e91dd60fcc6c083ef07ee3e625d9cbb30a860c0a8a6c9a11c3b46a44cd4bb3982217245d9456fab264954328856f1252278c46783ed082a54d4193947308a226826c0cd8107da47026c0c4152a6a51cc9098d808adf11a411883f71c0e483c644430398220104ad580d1131a4d6427285c10b9203ac2b78d331f7a510cac9923d0ca20fcc48f892907de25c44678415229a38741818a04982330442a1923aa4ab564c675d5ab19d54936099938ea20b03440209443220933ae6758650a4774d6462b4c11982226342658c39008203444f1910507f20fb47c95105974a3aca608c0d11f622ece2658c11131a55cc5d94c11808203444d98999147a281c23c8c109d6756ac4d98a1f08a218e47594ceb9252233c6754c8988d23222675c9b31b32287a5d9c64b101d282e23b8b24931b192c2a448a38c5a5112265c04101a256ac2658a0b134e115c29e8a230aaa170485a891d123e431c42c88e712e2568462781e301fe2634051938f144213fc8828a2b08e218a42c5944b0966145c3799153114626fc8888bb2914718a423885c10c9607440b58811277633aa29ec639266e520a265c0d114261134265853d1252233c1f19473139514f6020853c8997284c9f185c10aaa0104068864b03a2191ca7e84cb0fbe11c4314860725aa14f448f892910b2233c8598c4f238a48ec07f9255013a162ca25816b11464934285879909ba1b1416387bf0756070229ec6392b56541a265d4fd14264f8c2aa80412b560344a8b891d123e24a44778859119e42cc62791c5247603fc92a80d3271e228c265853d2a0628ca29ec63909fe14f2a8bc6392a0f03443295503a50628d2a7ec04113654f8e0688041142626cc9f1891f10b2520c51e53e38c7203446e38a3ca66f216448f8dc6a5534aa40a352d589ca150c4085283a6e612c49c75255a886262a91dc17d143d4576307861115e1450e308860b15d91b5e16186d6a00f00dc9044f8f828201a478d4de588a636026e8ca3d1366284ca578a4a9b0311444d8477b8f5a1dec2d94a0fa4aa02f400a406980d226a44c8810b141d31c64b8914c987310146384bb3a35227f2549c47b29252566237849e905b1c3c9b591bc8fa31bb4353c09d0a15154e35390070aa51a9e80386a68f6f05fc0bb80148eef08c485d46a787de0f8c547455395260fa45d74423a4762ecc3c68bb0808328b4020882d216e28d423780d10c96450c9458a1307c6113430684232b2636044e54423a516284c3c385550ac618c43ef81cf0b26191c0f68607133213f41f1844d0c1a18e43298597123e248420f8423084a11dc453882706ca20743e887d502061ddc2a986a712b21eda41bc3ed064e1052416c64b0082450c51e90b7146a183451687df039e034431c8653123a24a486388cf1872272c23d91a92926281c50990e9143e20dc4cc85c9105930e631c80d1216e28d430686531252233c51680410c8e30e44cc94152876284c23a9492987318e451a860d0ca624a4467891f114e28b41f78dd11872284a6e8ca35145a4b541f784ff0c72192c30686310fbe073c2a487171d36281c23c83270b2e278c20e841b0462381c98190bb0172152c1638e309b170d54339826e905b18c43cd812b105a00240b78de509a601fc0e08d9b07f21efa26cc46f039e11246e882c30e9507e61158f8e808301042e08d8a8083010485b84d9287a564caa480d103f120b6237812b105a4f8a273c5ed266d136606895491a6605f4ac981f98ca2247c4b88135945a292c2988a3c808311bc02081ed0c96203c06894fd008207e4032882d04564ff2020c1f900ca11bc4ed80d10c96203c7d880d1222a07e406890b72a92) (ReplayFast.packedGroup 6 0x1c602080e3017a0c1c38c8c8d1f76030c3a6848505860bec24880d103820a949cc8f1f0802330c9f9920325a634540a880711a2234643b280431b6a103e35a889e854b034402080e3017a0c1c44e88050549070623182c30e320bc46468fbb018612148b186ad0eca070453c914f223a103c661837b004e34546908c151a3232cc00d8870860f010405e880501c603441839443255e1d2a183c041017a038c3b984850586118c1839399195e1dbc17843078082038c88e80d10082038c05e8307100a1d2c06f86c30fea1c2c28587611ad2191c2318773058612143c1864b081e3174428829f001a4f2c31991848d87118c99b8e4b18b90c1e3b98805090a0b0c23191630d5a1cf439f87612a2244fc1788307195e4e62183c2c305e200dc1528e3102eb544c9af40bd8082038c0ba8ce302ea038c020864b060e4fe45bf84850586118c405921b017a1f7ca60913f23aa21b49f987fb02de44ac2fd86c28ff712141618463227e32349ee93f2860f0104071817527f22dfc231864b280a202c66a83072a2a51348774307890a118c8b186ad224e44ac4218307225a1fea0bac04101c6192c501939907ea05d4803898c9407010407182c30c96280c405911d07f653042a44c378b82498a501c04101c6192c501898d200e4472501c04101c605d488e47fb890a0b0c231913f191a52dca874773804e540cacf41758082038c24284632a0e2632071c04102ea038c0688b7f2b260e94ad58c9886d7281c06d89ca841b292c1cf89b282eb01040ba80e318120dac10688b91496183c0ef420d86d6083402042ff92e20bfa106c487041a191c0e884630d7e47e42538d9326ba4804a44436b808205d40718c0901a20dac3a5c9cb149630dc509436b81a201040ba80e31812191c71e82a59332292c50994751365038e02080e3054a24c402082a501c605d4068836b08c6140c6018a3d142626cc9178a1e86d701041528b7f0ee50a96071804102ea118ca5184af086e0a944c9836b0e2e4bdc17a436b8082038ca518483090e0daa152c0e302ea0104a51843708c60a9438b8c13297e1fec9b5874b2965038e02080e302ea2dfc402877381a2564ca7d8c988e8f431c5018a0681c701040ba88050e8e038c45c836ba9f6077e0ef89ca81c71d1c3b9804102ea201423180d103a2191c24386bf288608248fc84a727fe0dacaab89470ed632340718cc2928f4fd46da4773808205d440284630e8e100411890bf117210dcabd82f12a6e1dac984474782ea010440282a581a24452135cbff20f105d60688175008209ac5bf89e3131a42dcad582a48a9f1e3451e426b84d61d1c3b9426b8e8e05d4020846301a235bc665854f131a42dc7c78947149209ac36a86bd1f6935be3a384e51319332e231854f27c63ec25aacb5525a20ec42dc4bfd85263f6a4e3d4ed17f91d1e0ba804108c6034432589c710161d1c8ad8ccb0d7e00b401882f30e424df23a3c64b02ea271c40589e31aee26343ef804101a242dc31695ab054a35bc35f42a581d6564c5038651123a431c15283290e8d35de0ba804101a2192c71f8f87131a39a42418299221a01dc6bb8fa699331944503891d218e280e8d489ca938f05d44f189c722b6530a4e3c0d1109b4f8c39ccf871efa09fc734454f93be27644c189e1232a267485b873913ad0bfe9a990c4854b280c8d489c68547281c1948a4883bf287c78c899882eb01042318175264a077a150d50b0a9d077e020846302ea1e4413980d1059e12bc17f884d054a0a7c1538e6f1eee3ed47d28681054505d60ef804102ea118c1504175931a01040ef84a301d201042008407216e191c104817526ba48f479287210f563c5a388c46327890a86253848701d1077e4c6804108c6192c0ef94c3054a0a84253843724360bc20efc98d0082118c068864b298642dc35f95ab2b2603ac388921b101644349238651123a247c8638859229a3264253931b086a10dc051934903be03fc03485c9038932662038401053e01a464c82f2a48f130492354c381a20bfe07582ff140d3c5e85b80d126e601a40a08f16a9771ee4a5d537d940e29244e5917914693c5e8f08f16a02b0a6413f90149fe30a641458ff09a8f351c6105325a5ea03a2792d373271e0dfc09e4eef9e4a3d2a184ceef06114bde38b8c1328da42ea8a9d2f70b7139ae9be86e08ff7454c3fd862928811b0e161912106aa1b0c30084488e3f101c15c46c38b9216da1a9c263264a02cc22441c185861c7c12d835318c102f68b186ad0d864fe416184631016449c90d912b221a530489f82f10f5a1664a61840704b602f473585c322ce20f40e0435386a6283a932c2450ec20bc2803d21b227e0b0c24293f30186118c178880b2256449c8869265224209143d6829f0aaa1ab48ea9203200e01940308d5d0bf616f2999c2652665401e24282c308c6103c1aa912b1ad24fcca6f46338fc24a3c01c8607089218cc3be85c10b1938c6161825b046a08ac1a991ea8feb0b0c23190068e1f1fd43878e30aa231214161846324f611243a087611919541e16181d118ba530c0619489081d486e38c921aaa071bcc896532586a2099499254fda2ce0712a44ccaf05dd4fd6a8891c2a7c713d42798db4a6fb134435c85b899970174665930701154d6621e80fd2401323e3908c8f22194d165be88fb15ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83451f860d1806292c6098a131856143c51e4c138c6e33fa4c9c7b516d90fce51f8287a49e287a106c60d1b4e26cc51f821d22aa247c42c8971161227dc1068a492416292c4d9821d1b4e28fc8aa891f10b2310c5098921104e214c48e88ad07e6287c0a787b507ba0e8c0d387d300de0a1c3668c6d13c50fce6d38a3f136608748aa891f10b2310c5098c130fbe083452484631242209c491894d19160fd495783491b02281c4c989e307e21b5444887d30faa1bcc3d8878727d634941f9893c9827272c0ef8acb255e281a106c9b3043a455448f88591886284c47e891d115a08344028c09182628f43c3925c841b118c4d98a4b041a448c17f8231140e0f241fa89e32436287a1d4d1350c62119469c809701964fb456894130fbe369c51f81cf0c9620145fb91971cfe121c95d923108920ea466f4e7f900a060c86f8f5b029e26f214cc2991cfd264ea68899287cb053c3da859c85bf115419783e5044e48f416f80a3084e44b291ec32f05c1438e87192e0a45f493c592521b829e1ed412551f3a89e4894a094e3b8f8238ec5e55141829e053459250c5886a23ea565c4811595401e30795b28d870884361470388f60fbc30887029f870cbca804da7808228d2665c22713c50106020899888431c041988420974755dc85a44c5898a021c36e84fa8e7b0f54a6e404180820884038914113ee287c2278da680833f0c020873d18ba01c4862944f200d20be665830d105d1cf65d18fc30e7a4a8c5165141a8863f0a6d3c4770d85108622791410842369a542ca85161229627e1cfc31331479e2009476a3af1cfc9bb515b84b20ada7e1cfc313194566ac48a2a9f8701c40209159042e549ca298fc2a2b32d144e5915900e218348ad51cf891247ca8adc63b145a27dc23d8896a2b34564a298040a2b3247c4b880711e492d16ac98b44a29b099c18d514b9ac63e72896d4bd12c543d600081c0a03b10445858f98a02f2e4c15a4ab78f1e4efa180c7010601224619493c08603230c44893de808328d450380410602407495190169187183448088c327dd0c0687a83010082452c8a68ab70e6e18e435f80d3225945367dd914b843a085c56386bf01a62c1431c8737225b4bac4148923222b18e4306864ca1eb010480b94952039431610e89b2a03b557c180501780e2401e525928713ed3f0eac989c9124e26da7ddd56314d9369e58480af1b4d3e3e15e9016860328d4180873d9f1e292c9ec873d12f13e3e03889f69e4b292c9ec89f69e2f2d0c9ec8b1c974701c47924b8192e22eb457193d928122e0417f8ba29e273c4c2854a759cca3c440c88f3494df2a149ec8ab4949f293c53a811514dd3c165758b0917190c06020860d1e2e3e3c9ed92a301d2192c1b585490ec63bc47828a0706022e5c4e54f8f9e2e01c40668f1f1d893c964d9881513ed3c7e4d980af13ed3c5e020864b100a1522789c6ef08913ace31492509cc318e45a24e458c9601da71ed5431f6138c62278453172915be10e856e976748045d94dd187de519a1b8c76b06e1106610c84189b7f11fc95641378b8204da6a2c46d1a89193e31b864e96ab2d5471f4da983123aca6bbc45721e935be2028da899ab18e4aed4ccb8906479a661c48b1f8532661f691588cff065c33f4a0b88f6282a641c471277531f60388a3e98c701648eb4c0785861662518c4891461088e2ff8222977f447416184852b3e118ca4441f7879607da327c60b0c9d2ec623d8c06974b32346614af987ba533a565c2171cc10cde0c68336953f11a46df4a8d8432318a53cc47908f62c82501c479140d20863078820913f183c2298596912f113c97447038c761c0a410c45325d11fee22892e88feb1844381c4510b2d0ede1ea83b68def29745848a888c671bf4a7b4151866631f2020c6f702a211ec319901f151a1b0c227804117010546319815116411bde3198ba6815b144461180ad014e1bdc38188208c671fd480f87fb08f218cc30686110c1e55b45f38af90d864a2c2268bb890e31a643c380ff112d18ce3fd901f0c72194c03886328ff71fec3068bd890872b2c8d3876123791fee3fd901f02a250cc80e86528ff7054459747f58fea183455347f5953a0544536878381b6442a3b7c63b10c646aa3a2c4790e890b1e16282c70a151d96306860b153d1d2e1918a848e8b0c8c38287448e7b240432a470b88a61b0e1f795ae8d5b0c9c63e46339252233c4fb84b588f20c8c9a543b788a252020a8d44302a10d560868bb086a7113c722430787ae114c94242cd8a62452c25a417b82f6081a0a8c071203e28b4ab28ba50c7205443068a3482a3468c329844f1252320c4c240e38a120b32068c247007600dc4b1402d805a50d205ec7a30b1d01c602080e3267e010407180bd00e2054406842a59d26278a0e0c2c306a505465bf8fbb058612143b493f281a30104071807127f202f440284850586118c068877302a20ff40b88cf123224ccc9e58c8d0fea0bc422486ad0b322efc1db803f1ba215542e1933882a3010405e80e30ee601c45bf93f9090a0b0c231815123aa5454789844906aa19bc339940502eb0b0c9328d3a82a3010407180bd00e21dcc9fc84850586118c8b1873f0ec2544489f82f1006e50140ba4071808202f440280e30586118c1838fbb0e32030c1788071223a22e41fd91cf1e2d) (ReplayFast.packedGroup 6 0x348460a82931a1d1e7e3799108858f0b1c303471d8e3a1e7c8de5155886e10f41ff83bca25b153448a929ca24719ac8938d3aa2131e1c9f34f4780ce070a4b9cc9907da25ca498c80512613a7640b89530f2d1bb637691ea82430d3c090939c97272e4c15d4e5d88ee496a0bdc64702f506c60d88796832f3a740d081971cb93a7674e81951e8d35b61fa83492ad61b845ab86b91ad943fe22d93ce9f1b1cdc1928f8ca1bf0f6c9d550db8f464dca73fc46d24e9240e61289031cfd3fce1329278820f041c0034fd783f6431c46295b89f5b0fbc70948a38e36228a4d5c2bd096a26aca1b4c8984361082547c44f151d0346239863127c2034218fc61b1d7d0b161fc87770462322418f82c50f150d3621e834d1e813dd645388c706a53b661fc8daa9d3708cc0a243918c360e4273fc457293538567f9938d184936b6a2091929b570d249d341ff90ca07fa6c2c3e31f7d1a161f186848f17047c09780148e6b0cc438093d08e6718c486e93d727b64e6c5fb43df86660f7c20a47318daa1d6c3ea86e58e6a1cc43c542c18a021ccc37a82c10dc936061eb8dbe8c2f153430b4d7d8e523d8a528c45f08ba29426a5c54d29d108e611c80149a8b23f46124ce78c7a507a653ced90fcd2a3e54793de8e97329c3a58a98994f0cac1928a7c951f26ac1a94a7194e20f4c8c04a7194e20f7c54746998c3e162a258c23121f6352c2588698993b10bc1648d3898db458c9f9951521dd310ea688c9d23e930fe00191091f592006238871d0d1e20025e7c413239e104254bc2c309124dba529ca53152e045454849738daa25ca53dc3ed14f52eae87f90988eeb03c43ba4b818456217a590c46918d9245ea2b89169087210c2eb8f1892c31ed44b04ae38c1e53da493c0cb27da060a44bc3ef1ee921c60c290da908711fc3da87da902b02b451a44ab88c212aa3c4c2c9002912a621784a88da30f541d146ad8656291a2ccc3f723f9144e2348c8a87530d2409c8ca7268e0fdc6a2439f8c964c82106c29f26e9040616491ce815b08346d380ad02010b2e227844d17110406306839f044228fc50f863707aa19442cb891d082e22b481c40ad815a0834110860d1b4e0404165846b0a2628fc31b8651123a247c49490c712e2233cac789cb13ee3c943ef8c8b05920ea44f183eb1b55144e08082210c1a144c31b86511252233c4fb84b5140d144e110860d173a2eac31c88968597369c10680ad020208843068a3f0c6e194448f8929114e25c44678513140e284c4fb8f2507c236b46be841513c6107c1988a491ba228f4568825908e6166418d91d70596210a289c479096a35f45c44425963a12d45904101844218342378a3f0c6e194448e891f1252431c47e88cf2b1e04044e58c2b147a07044f186ad02a2281c74d8a4883830d241fb8231070e4cac61f4101947e183431b82210ca22474863958f1252233c48f8971039e040424482c31396284c2268425149635741a781c1149205444f18e4b1abe301a0e0c71703811096a5887ed124e2922080ca3f0c1a18dc11086511252233c5098a031af902b64d9820d0442369c05681010c1a18dc328891f10b22c244fb410184422c0440a8b9c815b183405681010c6e26cc896839f88ee287a080cb01179e3602056c2210c1a310c1a48a3f0c6e194448e891f218e2164ac78871015a1f7c0808ac71fd62b8a080c7df06920884248864b08a2078c7eb80a302023fac6c28ba882032c84acf90e8815b183431b82210ca22474863958f10e2247c4b88349015a2b1c5718b071fd6114c3f686f3191902b630686370442194448e90c72b1e21c448f834908d2124432580ad1cfe040470c8fea82030d245d68e1516b102b622882210c1a18dc328891f10b2078c051891d218e563c438834908d2437c05684690586339c7f540ad844211a430686370ca2247c48e90c72b1e21c449488cf07d6437c228885903c6028cacf849b084a11d4859810101fe0724490882712e22eb45c08ff50fda0e7c3c48513047232bc98182c50a9605e49ac8043015a1ecc36887d2a1bf2d0c8918b2090e308843288929119e24844138853069211a423c86ad21be1f7c8968ac715ae122c645823107ee21c461f512d84421fea86fc2210ca224a446786ad08f2437c4108b06a1bf194448f885908d21144859859701fe0f241c38231268939fe1a48ac716862c4470ac3f711f5360622886c2988708843068c430c6e194448f88591426313c4d94c43844218345de8b011886216448f8e609a4b4acc6454c6d84624612567c7df21d22a7c2f98e14910725c42298ff50fda165c3c386f30792220cac58ace924f1bcc0e0420d841a28b21d4c34907ee37fc0bc887a85c327ac58489a6838f358c0a141c18586122c23781cf22220bc464680b90382112418b80e1038d0a660a681a6841b0a645248c6d13ee1c046d3820d147e18dc306864d123e239c4938a4b226a028ca23429998da27dc6d3820d147e18dc306829905c2085c1d4892714950b8651f863708ca1834325865107e6247c1fa89711e4a201454587910ba6278c1f890528533369c51f8a130532085c1d48c1314950a6650983e913ee369c51f863708ca19441f982d7123e2484525888b104e18c4402913528022fdc3c880a324924914379878713c61f54113829905c131b632585491b4e)) (q (ReplayFast.packedGroup 6 0x1c44d38a2b0b4e27aa3a2c45f0c762e5c3ba95448e2f1f146d342e3858a3ae4171821315e61c5c510807108d6369c09581e9282a028c4f591590e0a230c4bc47179b4e505451542e39d72281c17182c4884b117c96e42e397ae132a166c9eb275e288a162cce71d7232045038073084a0b146158ea0858b087c38b82c52a7a0b346d389c100e211ac09581e90146408c4e182e3136d10960398a0719023ae46738717058a54f46d388e1166a1d142298479084a398417fc46908a6247c4948c9b05fd109623c8c39084a2aea3a2c74516392cd675c8073166931e63fa83c918f10b361668ac091c3369c3e28717058a01c48118e0f23191c5e1628b42884b18e419391a2858b3fd47508da706063fd447084790c72194449488cf084a1c5c1624ff5a82a369a790c21315e53bbe109821915e53b8604a80149d73150c6404ea1843e2b1a70dc60f0c222b12707cc71118d382e22e943325b90b165638b391b8e11444948597119e0fb41eb842516220b145924de38c22182c5604aaf902a2aba533c81514cd244e5268a5f122629aa59bc60f0c162cda6b3d527261e50c26a5c8632351339e0398b2e9633339c19583231631339e595832516253206039864b147e01c44f28c8119ce50c4a0a930f0e52204c4f6903a99cf28fc03889e50c96383a640ca3f00e2279432595271c1d041e196897c81b31144308847b0c76371c88585972a8a247c06c80d707ae216408381e2814b11ec308863b1b8e442c3fa9545123e01341eb8859014931e6234925d1e411dd63ba8859123e3c823bac04d0eea0782621c78b0389029622d959b014a041e0f08021020d2f16ad48814908705344214bb986d62e5a5cfc0e906d63b825c4c6d507b61934569d3c30fa51e4623187908a97189c1f28d6715f2152c07f878711d6181a039c073140d2a16192946e948f19cca3f488597122f149438bb880e701cc5094669910a19a251cd0b7102926be777819f03323c3a19ac33523124aea480ce5f1d42064c72a489b8ade226a475c5fd0c4e13042c748a1933e27bc8ca89f49103291c4d788a114711f5e5428aa284434cb43eb407380e6088494c8a2c8fd71ed450f456f920223ac860864c89cb1e34569407380e608844cc8a2d09ca26cc40a95a90c9630ac95185d30e5a28fc075856f0f82287c52487370f6a42223accc2b073d139651684e5133116561258da68adf121c1fa953f287114ee4d789b10152267a272c81509ca42dc4d944e5902a1184272824b1365139640a8a3f09ca26cc31792e101fe27dc52594fb147a11746a591d12141139661589b2849718bc970928f03dd08764b8885908be144487287ed014603fc3798de28393144487287ed269e1faa039c2211c0e01cc3088999145a0874ad48a490e6e42d448f892310b22534ad48a49043a11b430884f113c610040e489f7188613920e4c21d064a35643ac8e1b147901ce70385430c7218440e4899914962924516821d0fb2117c2b78cd50e6e42d40398a3d13ee247448f86f318fa23bc456885912e2144487287eb014603fc3c394d518f2220427e89e3143e4c0c29d83d9029e16541254b9d821a28f220dc3d708352b8e5848a82931f2e743da8b8c92ff173c7d84897843e491a41bc32306562e7a3fdc8151571153e39b8bf484430884503441d99222b8a110c2211425106e3da8ec28443088420d9415083a3f440388a3f282a56ac4bf87172006247c4948859119e20dc4d989e31c1655c220ec41b282a3f4423c84910c725594484441b8d3a12446408071147e18dc23c864b0ff6225c2a78815131e265430684ff1cc24b5c48e841d0836339c6158990912f225c703c81513311fee0388a3f0c6e56ac4cc87fb1365320634e849119022794248864b10223fd44928c8f8c1628f2640c69d08da3204306860b147a1e8c97c8815131d320624895651fe925fea0a847912fe0cac524497f80e228fc31b924713652426ad592472346113c4cf454f8c62153a44bc717018a35247038c8e8b8718b42a7c7211cfd0c1e23687a328ca2492110c4790b8611ac1838221261e07b492d954907921014525854f0e170c9c4f1454f8a9e2422110c071147e18dc23c82211d7225fa110c071147e18dc4cb8221102a031464094fb112e1ab419387191c0e2782183c70b261e43742f590d1060e292a441c32313dd1c2e441870b1d73088461582cd13211c2e23c8eb90e164c7275cc60f241a30ac38589909107548423c89970c72088444192e8860f27dc50f8307146925fe4108998910730aca7d45c39fa2292c22995ab08f2170c63e84690c6e4994193888318fa18dc23484532b563c8444f891f079225fa2e1c4912aca292c22995ab092211e424e8eb9118e23343c389711202400c51f85c32b563fd64cc8639112d220e96e9003123e227c4b883c907ae3fd417f88830f0e4b944d452658c6e114cad591a28b8704d479281330aaa170c9528a3492ff0bfc974897e9c4b192c7125263920238e292ec2ff123d496e09593fd18ea02fc05c85eb1232081ca3c81baa4a34c3c9b093fca493113c54352478c22560266bc47b19ad49162e194fca47b0d0423e94ef2615486e10d9474a3eb12049bf49699cea25a4a6751978c4e49da8c0c163294d442623d82110c3a56ca66bc21519ad0f1e21683c69a430034004818a9a1f) (q (ReplayFast.packedGroup 6 0x37683f875520ed02f61ab81c921060d5c0e481d10c9631cc08b80dd105e123410186271f12357c09d84c7041217d405e880a840713f42c9864b0ba60d5c0e480dd01c2045c3e08f392686000c2cd8fa1258a4bbc7ab91c71efa3eac7d3839d16d5045e1ab81c921060d5c0e480dd01c21cb4101846109fa164c246864b094e22e494090eb030e045c40586270fbe1e8c47590f8822f13f42c988b923960d5c0e480e101be118424681d10c96174c9a18e691a3e35349aa8311061a48b47d58f7d022e3b0206ec3570392420c23084fd0c6e164c1ab81c9091a192c06e8c2b0b520f241fa92ab257617d440587c10292472c87587a327d649bc5e093fb1ab63d0421e95ab071e194407f92811242019c429831b03464bc46da898281bb13f42c9864b0ba60d5c0e4848d03e6074417d85a907ea4aec9a18ee5101643ac734852b01ba0b0c3908ba48a5745142958fc481bb01142c98cdf239646b40638f151d82006c04780dd108e20cc39280748b530d5c0e4846128b903e621e80f889fb13f451f45a38a22566c4fa44fd8f0613f46d38a3e89fb28fc63e85a906ae072427e85ab01be03842d184610b2a195448f885912e2191c440853b114202a46ac8a3a8b4717049c786b10b450aee27984f50575191e4cb899114a24282316c461091a12b22d1c12700290aee07080df091a074415d85a3057113f627e85ab8d7e16a227ed0db0b5231f427e84610b2a0d5c0e48655123e2164323848d03a2420c104810d27323e1c2d591c71f4e0c341468caf1ee116ae27b919b0e71168e18682371a9914fe8a985b489fb0d5c0e484df09e6195448e88ef0c7213f2282c46123cd13f6069862d0fbe191c230848d03a208242d185ab09fa1414290853f2afa511439786cb061a46d49cc410daab62b5c08689828e4b2924383c32f13ed0436383810d16e91c1e56b81e108b62d4a360c3172256449c36092fa8dc70d7439245a9947e1e0c2d446838d061b8c4a287068f07150c6d345a986ae072451f864b1b4e317400b850d091a1e0c40985a88d6315549e645a98c8e082471e8fb1000616a47d286b1106f13cc27484f51f6a3e7c73791b324da2d1a3c1c64706ae0724246864b1b4e08240e887df0c5a39fc32588111f6252342d1474b808201cc0e482e71f760b9ca928c2b14da164c32585d3117206143e08a9502ae559a173c217139507260e488b905cd1c26307861114b510665378aa285cf0b9c020807314da1064863891d1c722ab440d8c2b14b915f64318c84883332144c542ff990e396a173c0410392281c039881508c2192c4e58acb05ce120c1fa878327720bfc3d18cd10a86202a17fc60b0c2218249708afc85cf272c1738c2b159618444218aea85cf2b2c3058843179907264cc81c90a8620520e4c0410c6e281c039870913860724173847905fe10642be8a5918f22ad22bec4790c6e0cac546924714b5106623c8637149a31e453542ff85ce30ac17f899506562a344cb42ff88f218dc59b8a6914d60cac63b42e794c60b9c54d41c9839228e417f8acb0e06183c20c8b0285ff11e431b8e1b200624a4467857d15860bfc59f457d88f20cac2be92471589072640a8a3922ba2b2c8018b2d157e247caeb845f10b225c40e48b288e130104503807313861c2441b874b145e11e4aa3849d118a231c86389712352244c5344a2f8c6e29f241bc709145e183c3088e1b22ba2b7c41b84812ad2563a517cacb145d1c26384874b15ee120431b8a7d153230ac5404a998c6e182c8d18a8d24912a065558aa9200e2a0253eca9914fa576c54d470995ee30ac2408709218e24744628acb1c72183c5ed84b517312bde5178c2b166d28be58c9003123e24a44b888cf2a522cac58980a91659270e02087db8b260b16325881105891e0e07f84810c6e164c565814d0bae37f43ed83c90f624d5cac6918e8083010451f42c5924a0e7a020c2c5140e270c3c1871708c214340208403042601c451782e58902072c4d989f702564ff415e80a305c928be109850d008250544d94783858a270c3c18a2e95772e8455d8ae08f07281c039878315ed0b965258f250fb2117438282e495ef01c457b8b45123e25c478b4af78a1a24c40204a85ab261942517c9c30a1a26324e1c717145e270c57b8a349137084c240863b160a036c542873711352bde9878af3842626ca4e1c9c3145e281c38b82c5146a493498795a915e52aee2128b9a946726c455d89a8938728bc38b8a071466270c2658af7060626024e1ca070e2e28bc51989c3249a2bce57d84ca93871c5c5178073140e28cc181923b13852aee9d7899e94674c3c4c64a2f8e2e0b145038073145e55746d395a91466292c9c79283027226ca519cda72b5253ec503848100e62ee2517d55d145e192c074880b01b63baa517cda721b618ec4e185d90c162fbc39b8cf6938712045dc48e1930a3c644f448c3a82a0e945998b1525ba2cc23bac9b71386564c9d7471780e6272a172c96f12ee22ec447833f1b660b92162c2c5147d0b8e40a8aa0858b0b141718a070eea1c5a3c1c60d09951dd630687828e2f0b141718a071d721c5c3ba8c7d0432281c31d8df7118a12d49658b948eeb369c18189810f051c5e6d38c7d0f8a086431d8ff51c6228cc96e8a2e85c70b14171871718563c8238bceb91b4e0b8c38b8bd90606) (ReplayFast.packedGroup 6 0x442caa28c85089e034c0a48a9528e6094453d402984ce369c1ab81c900ae00a440a82e3062a2014142431584ce369c02b8b3b102a163c328891f10b21bdc55343118e122ae454e8a5d08f61d12187c30f0c1e2ae2187c3f50692118431d8651123e25c455c8a892b3a23ec3c38d7f14b90b8e59d8ab915124ebc55642d59626382c594427b8292314a133c5430051095e5728079171500a602b802904ce2054552827b0c6e400c48f892912e2233c162825714fa106465e8a870c6629fa162ca6514d64f6452f427b902a369c5338aa1155e2a0c558863b1f01099e0148da7058a095e45c8029102a369c1ac8ab2849f20542c78da71676194440a891d123e431c42c824f04ae2a9c6428f0484af369c1718ae314ad093e5328a4d1612297a0f0c6c70b71043600e822e817b19ac33688a2805302f40868fb10b82249402b83570392449401481e104b212242cc831104874754a8c41e1947e2cec1ac81df00bb2cbc4e48a0b104100a602b850d021a02f42e08a3f09823e7c7c8835703924494aa681e103be0e4c6948d2b0ac60bec325864900523c6c09385810ae63f042838687002a12dc021826311a63e143a48257049e1abc02e8fbc805300a425c88d30e9226641c9814d1e76099c7cc83b5262e0ec40018e6f1f0a012435941e18ac60d5c00b8db9027612e479d8f1b11b203c40a6881e83bf06146338358817b04340f0864b00ae02f445c8a3f030a09ec40593eb0de6009c639864903be14842b941df80ae0d5c0e4864b021a02f484188b903c22cec51f835903be19243e081852a96202c9f586f3004e11845e087a3090a31cc12193fb1ff23d040698655123a2484863890510a6209c626854b1379090e1ac87a327d6015c1ab81c92a2a0d341bc86be83bf195448e90c703bd0786086864b21b6202a02ed2f1224e090c0f0805d07050a5e3ba89c884cf470414a82971cde13e47da410d8c960434408839f0b261434133410d9172043451f8057030a192c2e9827b9e7245041ac42679f62137c27984e909ea3e947da8f9f1cde1aa400f883683bf260c4e991ab136904fe1108f94821b0d5c0e4848508c212b4086864b10160d5c0e4852b273104360ef83570392015c45c908304ce018ca8a91d50caa4b4c09f8181123e216408686bf1331099e1ab81c900ae420c0ef951504ce4b4c42641df86ae0724242846103be12b20f0c27b0b5233220efc99906ae0724841864b10160d5c0e4848508c2078418a871b069a354c1fa852b00ae56ac0ef42678caa23cc27e41e19172192c405879b0f421fc463983570392121423080570c8e3f141bf836d06fa0b54a0386b103c218b48e68655123e216427e91c3061e099c8678d0f08911ac616a800926be4bec0048655123e216427e86b106364a6c36485b909ea1afe3928a748d634734187894685ab494c9b382c9018e0b54ad588e1136d191e32583570392121403b462da0d20c6c13392fa87130d248e78001071116ae37e93d28b533a0c13d458f8c22183452a453ba63e247a282d16b256d13f64e689d9133a35644c1438387063fc47584383a06e2ff474b437980622c8a1bad207202a541481b435d935e24021acc5930f82485400143079e36067c73742bb8b261f0490a864b0ba6424202bc0571c0d07863c4935e81f31cfc8a6405d80ba022a05ec307101d015e2a1805680f3116c30881e080af192c2a480bd00ae01e407c827309fa164c1ab81c9073e13042b18f891f3e357c1ac82371eed03e61ab81c9017a015c03c80df04e613f42c9839f1a5613042b186271f3e0d647d88f77046e357c0af80fb0b1e0e0c1be82ba80f301e41ab81c9017a015c282827309fa164c162839f01f20c46518825923de0c6a07cc3570392123486685f71a563e4410286370b26472c66f80f91fd616ac063850d098253547628f9f06ba4de449d8f7684a30fdc69e42038db21b7433b405780f2015a077d2c50d820c6a03cc0bd09fa164c3ac4057840602f427e859306ae072424681d10c9614ec06f80e11f220e7c2b1805704123cecacb8f890bea17ac7cf8d5f002e04ec78d858f01e201e47cc81930232455c2a488d90a1a12e203ccd2b06ae0de45e7837d061a3ddc7c2827506b1015e05e84fd0b26080c1ab81c90a760e7c2b18f91058a34ac07080df0c6e12340e893550b5614342608f9f00ae09440bc813b1e3601e47cc837906ea0ec47e08f771f0a09d4077407980f23ddc01885a884a3104487591cb1f3239bc0af82951e36067c4c1405783a234ac070848d26aa158c06f82fb0c5a0e4c645817906220c3400b8fbd1f0a12e435788d30e92095c1288057128e3d5c7d2462d88224b9c0c345ab902a16ac52887fa8b5720545528653123e21644b887d70ff631fc66a8a7e8a7714ec10180bd09fa164c1ab81c9091a07446958eeb1f2243341cf82050bea17ac2d590e90c8e10bc16481790276130c2c785891f3e1b8c3168fb9019a250c7624647862e0c748b983b125e2355a316c4c11f3e0d240e88d2b21d2123486685f70bd617d41028f91239e49ec16481790276163c37187a50f3a53547dc867709e600dc3518fb51ba63dda2d5c41121d63e642d4ce6f052a470229dc2030fb613f2101c0bd06ae18b40e4411792e22164ad585a30a7502f632585490c9602f440840dda01603743a8875320e9)))) (q (q (ReplayFast.packedGroup 6 0xb520efc15900622d0a0accafb0052077c10e93f908ba18ec0ac92dd15d9056631d8651123e25c422e87ed2b3a1f6448e90c7039611ec4be910b113e42c419682d101a6052427288bb04a20e540ac421d8c76194449488cf123a431c01493f915e2113c4be910b21620cb4069814915aa0944aec8ae883bf00a40ef93f915f6116c31d8651123e21644b887ed192238920efcafb03be18ec328845b123a431c4be910b21620cb406981490a3e2f541288b7c83bf00a49fc8be2839302240e140d984b21692023c349146209ec43d40178052005c02387df08da077c06c830307e503660148047282a005c023803101b2272cad589b300521f7c23681df0c761944490882713ee247c42c8403059a2c2403c80ff143e278c51a8a49017a56dc1cd8dcc81b356ac0148017008e1f7c23681df0062063408c863b0ca224a446781c90b26088406c89a7043a267206cc5930c76194449488cf0052063406c8d991459036650a80d9143108864f5899f01b227ba0e4d5ab0c76194449488cf123a431c51f81c9190a28544e9821d88f630f20e4ca3f0442072440d8e3915b9072648e8929218e233c64281c907da28520efc34907f20b8a02ac60f0c222b7a023c047006201541878c2b049d01560238031052e015418795ab0c76194448f897110b2158c1ab8029031a269c51581df21aa1d143c3847f043a0fe450a4055805256ac4e4899b136e26fc2d384031382015448f8a8480ab25c410e878700a90a5ead58047006200a4127846108060a5c31d8651123e24a4525863b146656ac42c85a312e2072c3ec845f11f6308c19f834906220b4c460847f05890c4684989ee852f00c414b424fa866093a187d3f900510b8e13393a882b31e34573413f8c762aea08fcb29275e2c4a02ad0d52b3a2af2023c04700aa30ac31d952129f60b8c1f689e125ba276202ac029008e04ac2358491002e00c4aa680551856124409f405587922c2c1a493a8808f551cad580470c7625f41718651123e21644b883ed13c2267420e89cc808f1244018954d136a0fb420a88cd2b26015200bc029002e100c51681190052011ca0a8017079211ec31d87f5133e2424196899c823300c44e54047808e00a400b84030c96203c6754047802e00c408f8029282a100c51f83f90792088402381190afa285208cc63708f61fd44d28c8510ce452442240478266158c2018a3f07f206341ab954d1f0e3c44732909b00363cd4078804702322124427924f02b1088631b89e304420c3c8a18358861f18dc23d8311061e10543fa88cd24c62b9a110d54d1bc6194449488cf082a26fa08fc029002e100c1fc83c9006228fc31b811f044230ac18a834d22ba0d66328891d218e321450a434d8c6e551c23d8bb1113e1fd40ab8ae8862b553470d86511252233c6ee89be862311ec31b81572a8a2ec4305844f13dd0c3e19689e885c718ec23d95210b2d088651f94fb0c6e0884328891d123e431c4b88c8505c62f1c5e48d2317150b8e23d889f14390886aa68b370ca2247c4948971119e37745968b29261a2c4a09fce0f0829047e47b8a3f1676194448e8929218e233c08f8b67190a2c3208fc4152a9a51cc642844f1691005e01880290c96005c0e181c5023e04bc4f182e305c21f7c2368267044205bc09f826f0cd61af46a88f7285c7005c7d842e1a732203a166c80528ed07868a781e104dd099e1a4927102021e2a110c18b04ce019c11040178052005c16642c5897e286200bc2c5005212241a4927105c21f7c23681010f1624f43cd9117069200a493881010f164e1c00b93192602122417d818d0c9602cc69b86a304ca20447378f9921da3e12170c489058a192c170846122c90b8632588131cde3e647c8829513c50b1601482c5059b17241f942c58c964e6470c803100520d2493882c508da04043c5893d26024c643cd8c61091202cc69b82651a2504060ea8100858b00a42e7864b101e39bc0148dab00622bec325880f1f323e44aa682950c76194448f897115ae2df48498b7484cf3dcc7ca8067031609bc0069334849f0b3451540fd81be03846214031891a00a4127834902d236241fc927124560994a1d90d1287e17d406f878b037603f47cd803124f20e32127c48d005250ec1f941df85c228820e4cb4b16923664564405d86620cbc4ea402986ae0724014864b00ba093c9578e190ee643a202ec02900e20d5c0e4864b03be386412790e91a520174567880e80bb00a4325805d1a39093e0148c7d00ae0d620efc02918fa015c1ab81c9255e0d6202ec81324de174a02bc815005211a41ab81c90586015c325805d0e3231f40388777159a444485d8c8d049e099c4078d29239e077c80e426798d20b0c2429399255e36ec657837d06d21f042b386010f0a3182127c2c30e3242ec23492f924de2b3c1be83850ba621c202ec815005211a41ab81c90586015c325824f10164cfc02e8c7d00e238640ef8d29239d017632583570392015c0148815049e202c99f8469058631f431b8e191a52473c02e424f8586170c8868721256a4e62014c2671b4e015c59d80290ac620541ab824f05c62a94328891f12e20b141878c2b102a0c42171c24f00520ea418a424f84ce015c0148c2b049d00a61338da700ae2cec40a876506ae07240148a9d0ca2247449490c7119e29b45598a8908f6) (q (ReplayFast.packedGroup 6 0x48c05e8a4b02b3029450f413fa5c203fc5da412fa77a28b2091d0d102d24a7a08fd2cd182d041e15e8323089a0f2c7ba83531dbe231c3c3888b1c0646f207cc331174502a63c980a8811f023c51e40ab96fe28b2047c9b3011e001c0558859049d02f60038a128157520c509408f947a02ac4c089b3017a53ac5bf8a3f00e618dc04740bd936653ac00380bd257203e205ec9b329d62dfc51f854d000e284c08a8bb5149602ac4c094eb28a602f2078c7b515d502ae91d8a3d015626cc00380f129d603e65bf8a3f0a9a284c08a8bb5149503c6ad494ea815728f407894eb16fe28fc31b80aa81e353ac2339307136653ac5bf8a3f0c6e193448f88fd017a309403940bd96fe02f451f40d987fa01da05ec467280a00c2054c3d1299d02961e88960811f19346a2891e80830d041e889028043100c8fd40078082008480f800680ab04bc04281c48043015486e85eb261e4ff46159415011e01041ab802100e6123474690cd243e4964aac8037014a02f46f4864b101e02a406ad2bd233613ea05ec08f00aa50546158357004201cc98793fd21ba17ac24690cd243e029401b925900824344325880f27da4944a9b826f1a36278a052c4051bfe37e40ac86db24ad023e3258055261e152202ac007008253aa023c7c115c22b5c5828aeb16020cbca14404180420d5c020874b090a420c230864b00aa30ac2ca93c7014a514c9cc85d3008e266440a872d0c5e038407c92e124420dec04740ab93ee292467d8a4a814b0154010804108c2165451f800706ae1d2c84193c71856192c2e980a51016011c91882bb1d5a20540cd81950e5a3cb47ad806706f602a661d89e2814b30ac23085950c96174c1ab874b21064f1c3ef9413289e44d40918f9b1a4a061c8738067017a3544047d22313c5015600394e300834a640104031949218dc50f89e30f6a2e22010c9cb000e008401881f31ace08645f18b8f250e2f62018c0210082001c0f980312abd011e24283f505c212aa018c64b0062281c987840308c2001c10982e51469010657980068063100c17084ae804300840038219042e00c4a0a8a9c8063008477780068043001caae802127f2281c4988007282a226a010c007042e26140038213282a2b82003c0d9006201541ab800700e6011c0108e1b0082281c801891f125221644b888cf096a023c596932f01522c9c2a18b2a811f0d5c003807300422b1c1ab802908061184003804100e6011c0108e1b2006247c88b90c51685015601080f0808f0d5c0038073004200a406c81090082164c91740318f8a00a2010c02901b21f1409f80310042001c503915d00aa12d46fb88c480630d5c01480d9074a008400380410b2604fc30786112702023a010c03106ae00a406c87c5020e4fac37981090f4611b40038a070902072c09980410b26176c308804700420af425a8323089e26ac46288bb044a3fea018c357005203643e281070212001c50384810ac6010431b818d172e1944aa280d5123a247c4948157218e216446780a5096a2b9412b959b015600c2052c02901b21f1408480a515b1041e01480d90c962a2c201887f086a01da06cc357000e010431b8073140e047c0dd8b370ca224a446780d9020e54c4a9440d986ae001c0398029008218dc06c811f0376077c9878b370ca2247c4b88f171185077e5608abd275e2b120ddc029023e04fc6ea8afa827f001c2658a06823f001c06c8029282a484c1ab8041140e18dc0398651123a431c70e4107823e2cb2078c357000e01cc58e40a5800e029450340d986ae001c0398a071396029630884ca811f2ba42be8afe808f2b942be8aee806307f40fd804d01e220fa00bc46b080a02940009300800f005c00394db0051001e0188007008e023c06c8b37150903662488c71123d0296202846b0692524408092711bfe0052023c007006200a404793f905aa2cb2003c007014a041c014812b08d600c432580172106011c30481f12ada53ec23587150ffe4be43cd87690a4619247319553288a15848ea91d6808f011c23d8029000e005c202812b2a8a052404481ba808f005c84180a5147e18ec328891d218e24146428029080a2f2c0238bdc814b323c00b80a5027e18ec328802901b2113c28f8a1e82b308dca55413f802e420c5164119818207c2083c0a5011e0c3c09f94fb089e041c08c413f8c762f6c328891f12e22f840548be2823311ec227863b221655144be859701a6052419881de814b18ec047830f171e2e6c5d0952125b9023e0149415000f00c40528007163900862be8ad8800f029457080a5027e11b408c84510c7618443288929119e51cc1e4891f10b242ccab880212216023c48e90c7216203c407f8149009a00a40c68d9d000e164c10e8b8c823302941878b8e814b04644d98a3d02b204fc23d845b0c2218ec2368029031a19442cb9545123e0f240a488592afe03fc1eb80a50b26287c10ec34909120e2c6d28ff30779077e5bd83d704a22f4a0acc15900524fe45ee41598c761844328891d120a00a400b840502b228fc7ec8047143d0566014840502b2287c06cc48901b10566308863b0ca2247c42c957f01fe11fcaa281490b92528209fc03102b204fc58b8031163618e40188425157904fe09f815982b200c40ef821d167234d4127c91f044318e46e3421d80524fe40ef81590062) (ReplayFast.packedGroup 6 0x16c0c14371889a4e4209fc13f16390d56529837106a90de63da8bca86e3042c0888aec86db22cc45a8829121a4b3a1b4c6371b8e182c3c992cd29e50d8e16b8ab883e711340f943158daa0c520f9c47903e50d6622b8611043e07ca1a6c16b03790cb61fc8a9e862b1ed456991148623114c9d8426787f2099a187cf0d1e290c062308d6c85fb18549d941eb889a07aa00bc12b002d0b960c68bc485c711942ca42e1889a1a1216cc21b076d0b5610891c885a7084c38142d18ebe0dc20b1c47b02c5092e232824a859b074c54b42cb83a21b5a02bc18d00ad0a8e1ab874a815b14340564297831a2052142c273138d095e3ef870e835b17bc954418783a64fa207cc6c51b3501e603c89f6817b169c51a4079817a01e407c81ad0426184431d8187074a194c48f88590136566a03cc54300f1045e2ab87a8811f0b5c51f407984ae02f426080f9035a084c30885cf0c76061c1d280070ca6247c42c811700f2028c07f808f1b92331a12bca49035a03e405e818708ce084c2e78007142621ac50394050cf63f0c4f141ad830e02f41d289b2827f089c588411593e6023205ec9f7147a061c05e8007001a284c08a87d90f2a4a844b789751152272c678845508ca287c09f81ad052d045608a8a4a827f072c50382a3143d04560c38467027e2014ad48115226a53c4142850315a24fb4134880528260a1450393e5036e40cc80882fd1df90456165813f04ae115408a89b2859704fc12b81872b520334402800d13364a5476a8e15058b172451f4257830e56a4006800704ad04fe5248007030e02f400689cb1426034416582c5226a504c08e840701121154051944f140e0c0451a80bb0182133c51f813f143e120c12f816d056e0f0c8aa83bd1bce1e044b6870c858b001c05e941301fe0b1450942cb800e061c05e8a1308ce5014a0980ff058b1e4c1b389e2817b03e405e8af30c76371c48f88591d2a26ca14bd40513c504563058115052d095e4d189bb04ae283215dc2bb2a5e0b6476342bb9fd2180c81542a388fe3e3a14bc63b042614ec328427b97e208dc5ea42578c7618340578e4e84a30f9c11386d51fc221bc82b424f81e6062a11bc79307a225a20d6c455044e06b210ec17121ad041e23d8219020d081687b81ea83e718dc8be41f1a17236120f5c4772b4d077e1ff915a830f28b40c380f9000e195449488cf08f6524c50941bb8f8638e20d9ca4919aa292a0d6c3cd06c5061e516800d21e5058e2408ba6827f072c0ab81348243058c09041078c7645f207cc00d13950366ab0894a818f18e432640ab828a074c934408f9bc24582018c16928f90036006808f13ee28fc5bf8c5f136600c431c80aa8063023c0068a3f18be26cc5bf8a2d000e284c4fb83e301f2150c524400d801a00c4047929701464f5c4fb8a351e4a292c4bb870511d2061a006c543001900c64fb800d1366184401884870c6e001c5098cff0b76292a018c637136600c4055c611146a53ac64a403193ee56ac0068007006256a431b8a1319fe292a018c007011e0034ad589b3142653ac01880a585ae292a018ca2d0c6e00c48018a1f0156247c0b490d1140e21640908f9b0bee566c26380a318950036006898c81373c7c51a400d811e00340f69297025a10b42158dc50b9e49fa006c09b090e192c06c800d143d026e047864b29d620444bf40318c22400c49488cf020e28b2006c00d0c22164c1c9828729d6121c1c98e45080e00c2023c2a313c50036006804700ef02945834047800e268a006c59307260a1c04781d1000e1f7c04d94eb090e119c0068d6b095a1fc4a6a958523c60584023877d2b2a2462023c487001606b4677400d8b260e4c143809b29d6119c243808f008e4aec10480e101be17d42fb813f001a031ca6a87f125e9011e2c98393050e53ac2339405090e192c03b81b3008d06b60b081670bea04fe2e791968137164c1c98287011e189c003809b29d6121c10485f50b9e4db204dc13f0fbe0e4c0e894eb090e119c0dd8919035a17d4a47809b219906b63138cc7035a4db20ddc627001604c42638ee919dd04fe246813f040a038406f9167198d04fe24687df07260744325816702c253ac2339405027e357c48c82c90892362ca4f413f891a04c4263858d036601da07cc611043e03e2055c479015504d623e83410c6e0f443da923d0742179c8a3412f80e618dc6804107843e4712055c323112d023e51e81350156041c0478a3f0c6e04fc039812f011e041c51f941301fe04fc03981238c6e048a0c3d447146904fe2a686370c16001c326891f11fa04fc0978007110904fe24681d10fbe504c318944f226a53e423980ff023a34e42b882c90f0e11245fb91bd1da6477209ac107011e04d451f943d0d3e510c5688073092204fc52541358922182c0478637017a193448f8971026a182c31b864d123e23f4a0980ff182d04fe50395652a12287a097ce411495041e08380ab020e023c3178a3f0c7215340978073030e292c09f8a2c830f04bc039941301fe048e3058c1711fa1dc2083c08f0c5e182c091943b0d3e510c2158073093e07bc07f80a3020e292c50f87950941041e4fb8a07020e287a091c491011e182c51f812300e6061c07f9413140e11e452595650f9d061e501800705961244305956507c6305c47a84988247023c51f81eb25e6))) (q (ReplayFast.packedGroup 6 0x1f4c0d28249298e278a022d41301fe0e94a0a8a3d0246284a014c029149626cc516880508e656a42818e06805300ac31b85930052182c006860d149656ac5168a49146a28f489a9413289e11cc1e6921101762664060821713960b8c0bc9439140e03ac19a80d30e6e065c2b783fb12a213c44f1402b801a26cc5168a3f011e0e844e583cd2ab900a652589b3145a00a45099415255e0a8a014c00d282603fca27913508e6292431b864d0246248c51e894d27ae48444cc8297042e02ec06089cb02f250e402c82e3140e03ac39b819709e20fec4f1400d815a00ac23b805708a218440228029037618dc003800d0586400c48f87f510b20f4c0f18e2d13c500ae0228007005200341618071005612340528a1e815b01140038029001a4fe41618071005612340528e3b037502962348c8b02d20fe46c4843f23f900ae02280290376003400384690056035c02b402b808a001c014800d27f2192c0dd863700e200ac30880a5149601dc2e187c11906000c05186511f660de2052c045000e1dcc0228007005200349fc864b03760b0c23483571c32054a015c045005206ec003802b001a2c1c56380770afa2baa03bc7df059a0892022ca13015a0114052807700f203140708a4a818b01dc0dd881b1252233c16b8be3238a2f5203bc1bb005601dc5754045815a0114052c0c5014903860068c7d08c6035e7e3881a818b292ca3a8998814b02b401580d7160d01160228057018a02b405281ba815b015c05680e100f206ec0388286815b015c05680e18ffa2662062ca2d018a28fca21899905a6272a062d1bb133102b6006805700f2338c00680790c2206ec40d891f10b251840518c831252233c48e88ef2b4606ec31b8a2d00f2003451a8a49260a0f7c4f14057805626ca022c00d19c601e2015c02b020e015c509402b820e02b4022802b05ae28fc3078297181e4e3a015c02b149502b6083824b0057041c02b800d052e031444e80d108e64be438a87e50e9a0634056802b020e0a5c062847325f21e1c08c8045022203841108a3c81c3041c14b80c5020611cc97c8787001a011422683e10c5e247c49488a7119e126c0bb841f02fa53fc07080ff021d04461f08b390c7204441db410388e6041c14b80c525f21e1c02b800d113a034438a87e50e9a06340568a3f0056040a062c0c50b260acc0d940c5947e0acc5248107008a0f84525860f018a18ac4fb42b3808a041c1f08491052e568c3338929119e10545248299866227da125ca3d267a292a0bbce37143d0466022810707c21134ad69472821f05dc08c402b97821e6463094130b02158c2c28f711f5200ac7d5410386b228f2022c04501af183c31c92a6808b041c0228a2d05ca292a022c045020e28b450f83cf01ae28fc047876f1395035e08382970c5e053c32a892110a6438a022c045020e015c5168a4b149231f44fb80d1020e003432a891f1242222c45388270566278c12582de808b01140838297001a28b44e582e306d228f2022ca2d149629240838057001a0a5c85b80d113ee195448e90c7189a0534490882710a6248c4a683e903460a64087810300de011406b88230736278c1fd942685c7119448d42b387f6096415884f70565092e92f93b483e725c463d412b839e04ac1fc93010002473a08fc2c30912464463082c309124644898826521ea4f2c17841079332047c006810703e64fe450941f3801a01e405b82c308de06ec0e78a13149628b44e5815302563af422080011a81041e0068079016e06ec08f838b020e338c1be411f823e0e0c23987df039e003403c81bb058602dc0a9c00d1426272c8e7857d143d047e08386391332047c0dd410782a600344cc8a3d145a01e4305844d016e041c4e541bb98fa01e2006c00d140d023e5bf82e2801b106403981f3001a023c0dd8297136646ec9418a3e83771064039933d28ea2bf2047c41900e607cc00682970376092c04741b3836631f44fb43598222193a0f9c00d03e6106403989b32b56313c42c891f216907ce0dd800d052e42dc52589f705ca29240758f8c8377003420c8073145a11e420e400d86b206ec0f9800d14ba106403994af155a1f941b1928315650d6620c807303760e7c03c41f383e606ee0068999083201cc1ab807918fa06ec248847906b106ee20c81bb00f231f4ad586370ca6248c4a68079145a292c6608c0913c6149c52441bb883201cc51e853d136500360a9841900e600341f383cd155a06ec9508ab312f60b8c4678a9d096a42dc54443e7801a07ce20c80730742023a006c00d02a70f9c4cc400d801a0f344cc400d883201cc1d0956d147e07cc5168a4b083201cc1ab9135131a300c0068152883b11343614359936628b41ac8a12805700ac34144199396352c503411f874a18c49708a3d01fe047a133ca1d18f6285a11cd46b18c9089623483f90202099c1a4930124e208e2062c60f0c6e113414b83e120063524062889f123e03fc20f88a712e20d843f6822529910f9e8b68078879b42dc03c40a98f6a43c44b380a8879703dc0a143b78c1611346e38597123e107c45394fe823f182c08f8dc687530ffc8c0822b02da50b21d0cda700e201e21cfc2d718f90e6e19793b50daa1b943ad4395982628fa1c6c2c318d90e2e16b89c8870700a44c4437187960dc2078c0f116010df649a8a1e80b7) (q (ReplayFast.packedGroup 6 0x3fc5db8bdc814b12248d8862527ae04b42e681ed252e203421786650bea1624925869b0f5244ac9f9407d808a46c405d8b410176029402291b1016e2d0ca09913501a203fc03e8b1d162202a459c40b7801a12248d886250b26073c23782c310be42dc24f80b701fe2ce41f18793018e257c45388fd29fe305c19f86131aba2cca063c793276a2c4205dca49014a0f8c02280bb234a44d440687ab17e21e4c84781b720bd02ee51e80a5018a11ec1f1844d0f260a6424c88c9104e4c443ea93b50f621b3405d880d0f562df41ff87cc817701142a080ba818b003424480450c4a164c0e7846f0586217c24f80b701fe28f43c980c5067e3574224880d0f563922062c47b07c611343c98365114e231c6d189e2814b02949eb8be2814b2f74052879317c644d40229413023a0344a27800d0b2601f405d80c104c603140db81b524462dba062c48924e22fa421e835111be159a05dc04501a201f4a09811d08e61f7c00684890c4a164c0e78cfd193a34e4399909d062e0e9c8c8809911be09942b086071bda196c135936b0e8101f6006859329220ffc05d80c100fa49c45f48dcb03bd02ee006949108e61f7c24486250b26073c64e8d390e66464404c85610cba181a052c045001a21e442f8bdd0f262f8c2c980b704c600440e7848908de0b0c8c888bd24e6159c89380a50f5a24cc5b740b7891252e48f783a8815b001c59e40a98f260d9a052c245006e04a44b1408f922e07aa03cc5d1038500360229417001a284a02bc007148500a66158007144e28dc003841b143500360478029008a0034052812d175100a6047802900f2003402b80452362029407f812d110602a2047c00d008a015c04780a58c4a19148d293d5093d01e60068057008a389c8d887e506ae45b403c80a5147902a622c878f040a2f32052c7eb07c63b0a03cc5930f821eac21183790ba2423202bca07001a0114322862500f2292c239941300ae4b249338cfd24d5024e2e886a480f300a40228079149500a600680451c4e28b2006c093001a00a453c8625014a45b4248956501261894006802914f202948b680a90f9e18642a28a34815312444f28c0514921bfc4fb40a587c6124451e8bb711c603fc4ac95648127001c4e28007001a00a458f8093039611643ec8a010f1e0f8c06d916d252e27c405182bd06460d4c3e78c05118a231c2ec86f9218e225445d888b114e20ec8fa9235068a0d0c16e81550e760572049c00706ae1f943d58bbb163e280451b83e3046e238c50d832713ba03a41ff8ef48053003451683a5008a00a423288090a06164c3e083570fca1eac3f58a3d01d21e541b58f06811f03fc5db4029940e00a4006808f20b603fc1d28bb71479023e014800d08b228a40478a2322da4a5c4f289eb01460af491b9100811f1854514862511a22edc4bb80ff111e469424f80a308de27944f582bd12b500a600680070f1e289c4e28a41074a28dc11b92a1143625d42418827276a32e44ee400d940e292c022808f001a015c40192c927ae44d4a0993db014603fc3798a3513ee28f4a1086130051023e5258a07001a011403cca4927ae28f4a0980ff05c2231c47e8c170c26150451a4057900630b2023c0932b0d00360238a2d149600344039410801b001c1d28beb19e20032023c0070c7a03a45168465074a011c02b8bf316862f9c5f8836b1012072c27f86130a9a32b4281881d03fe2f5202bc3a501d218f45a18bad17ce2fd45f8836b01d6072c2a78056808f119407483570b2644d4a09944f023a011c40294f11806140c11f93ed03160dac7768edd00f2055c09f4079971a089c5b64073999627da023c0e906d601144038fb7008e3bc2038c00717bd015e2a6861309fe35d465185e8808b001c5224029911a23fc60b400d800e2f4411b8b3c800f001c006869d005200347e88006805300a4006800700f2086405b89ca8053011402b8028808b00a4039800d000e01e40388a3f043e292c4d9941322da03fc0918a3c805300348798007800e075c014804500f228b49fc8ce300e228fc0478159142501160228073145a01e4231930700e228fc0ac808e808b0114003408f800e023ca6c800c811f001c03c808f014a28b46b0911d267e338c9fc83c91422514c05440a5801a084c38b408f80f20d5c0478a2d1ac2447499f8ce307920294054c0790586192c40594c100f201c451f8a4913c6287c18a8a34811f001c03c8a2d008a023ca5280a5900a292a047c079008a33042318a4b1492278c02386d500f201c451f86370c22193448f8923124223f44a68827184a1d749da879f1479011600682131395001e02280070053538c0064007808a00a40528a2d13320a5c85b80071426266405482970c5e4b8407f808f147e2edc51e82e30fd64d32054c2e7001902965168029008a0294aaf800c814b023c0978a3e808b01144d9405780e6183c03c80710729011603c90b7146a01e48b68a3d005201e4038850f147d00ae04082b4805300a452589b3145a300cad480791c0d00a601586370052287c52589b3145a292489a941301fe01144cc8297029e42dc05d800701a227dc50984550fd602a41f4834100ae28f406391690bae177402183e5026a241c4878905114e215c45b895d06c206941d190df0fa608a4299405787d2053c48e8921115a214c41383a321be) (ReplayFast.packedGroup 6 0xff420183c903a607546f781d129ea17242e880ad01a228fa0a9c949290e04fe4c38c3318360a0460f4135888200041c3412f9c4e0112096c4631be9047e1eb905082231bf425d40d181a2502c03d41079ce633a47e5827f1cf1040e757827f2025037e32081fa800f001c53b40d1800e2d82043c007161d01ee0038b68806f172c2c64025804a0a341498c20804b30d41458d90802700dc9a08c07297209640128013010e040c03d846301a20f1c2a491ef0b8a20347d840d181be090c40680d081bf037c0bc40d18a9217147d84037a97209640128013010e040c03d846f08c610b416190fb0912034427b82f3055648ac1df880d006d03163aa81e6810f08cc04380c4806f00dc4cc87af060e3e62062c10705e501ee01294b90026040c23782c321f601ec06882f304660aac156848904b210b41df922b09e647bc10e89990f5e062203dc0252972004c081846f058643ec60382592682152406282f3056a4b6c34a84f509da021c03d91d5027a16348f080691e55031660394b900260094081846326821524119812b00f7037c6614037a25605c446f4013a9721d8c24480252b3e0b0ca5c803718c24644231885107320d4426c90fb180e09641798233018a003c00980df023e0ffc154813d0222151c03d88e4822326643e8812d2a1a1da4088412d86a20f1c09681830f56506a096c351078e48142bc8182823f301ca5c8025006e31842448351018a003c00980df04b252ec9158ca50305031601282f3046652e401b8c6106a2301c12c811f018a48aa08fc02505e608cc244959f058652e401b8c612322118c428839906a2136487d8c0704b20ffc15482fb0ed2047c0bc83c719861ee439592b71d8a3e947c88f851cde1ad411e411f8ed2266406291d5027a04462a3807b1e363cec0c88e6e818b05e488340378e26535a012cc07012a00dc0e7846f004a044411a811e804b00dc7258c07012a03140bc8024818b09642448599018904ae4cc8a2d019308544e540c5806e4c8c0648a3f018a26640228e51024728b45098d9513950476406905b101503262448259006e392c60380950f6e166423780c52972315ca4e9443101a032408e94e118c9047601b8e4b180e02543db846f0586073c000920300ca44141d585bd0233190c02240c9806e11bc24482591c96301c04a87b70b3203144cc82c3039e52e40688c8d05e2112415682ab069e0d740a180719ec2011201bcc07297200dc231846905d6096408782b50562032403883ff13320f2436680a30232086c525851110c225ec08e920b2436283208ed21b178504664d889a30f1e3dbc2258e330fd101c64d38071241200d401c83ff224e203408c835508461eac79941198b96163489587a8821f0254a5440c9806e0bac603809504b252a47364037980e0254161810f02220bc401b80c882231bcc3898027023d043ea5c8c0704b20b0c04a8e87296e4824a54886d0466041e96d868d0569040e16194d3222100a631290dd0051038684591ef2121035e3da90f112ce437a068c68d25b5032e19483271451031e34988f0818b005c6b7834b23e103063128c7481770cc4227861b015e1c0427f851d11da233c44981f0816f0fb446382d480fb1fc42c34029805201140068a3f0b8e190c312906080af09ac3c3892f17fe41ea014c04527ae003451f8643002e44d42e39413014603fc9338541145a27dc51a8a4914261cd451e4017802e4e8c0068a3f16fe11bc0e7802905861214a028cf1267e43bc05c883d00fa0e3405d80b70ec2448464682f100ae0dbc22440bb890a361c89580bb22423f3205dc1cf18e6202c22494ad282502de337867302e900a600b93a3001a28fc5bf80450b8e21e40b79369005102a60548b730f1e2d7a054c78d0f262d8a014c00d147e05bc008800f072e134c03f84cf01d200a203ec00d058901b63b5920e80af22f4237849f03d248cc2734029a5a201b200bc0450a8e011400b8625001a28fc32185c7281d00863568a04802f003451f804510f211bc31288bd216e07b442f86430b8e316c41687df001e003451f81cf0a160e5c269807f01f213ec6f38cd2801b01f4235800d004201f4a0b80a900ae02dc0068029002e3b6205bc0a900fa505c235800d058604ac01480568153505403ec07d14250296322933a80fb01f41d2800d008a02a482d80ff1c4e029405b84590f1e2edc5e68b3906820f444528e74816f09ec5a140a9874a4b0c4038bf9009e4cfca08939a814b416c07f8465280a0e94961940319c60ff43d580a50f1e2edc5f78b7504a22e6a052cbf516fa2fc40548ba080fb01f4049c547008901f602280b70fca203404980c100fa02ec3da8b2517a6189423d80a521fa2f348b68b8c818301f41bc80bb808a164c03e87c1016e1f9440686250f1e42ac3d5812d0b9a45b494b8adb0cca17d42c4852909da032c9f69450816f01f40228a4b001a44e44e593d7143e08dc51e40a588f60f8c20d8bb711c62f4c07f8331093e11bc4f4407d816e003402280a500fa1f943d5880d23620f8c3c7905f07fe02ec5a08b390a623c0406340bb9492011400680a500fa1e3c05b847b07c6031460089f6816f003402280a500fa1f943d5880d084600345f08625016e1f945c78bdd0dfe311c5db90a316de03fc394949107fe469424f80c1085a49c205bc46f093e))))) (q (q (q (ReplayFast.packedGroup 6 0x166c82841fb9eb20654755407f80fe41ba0dcc625001a4bf451f41b5843620620d7c44f19ad04863a4873702b503c627185b880e701142a380731491021605684ed0bea4bb203fc8d7211901ce078807313c61b540d781b903f601cc0dc81af008a0b2425284a3053a100c06887ab07fa01fc0f08085036a138c27b85b90e8644bc2ae8d87048a37bc8e180971d96478414c40f1808a01cc4f186d5053a048420181b520b606e407880d10f562bf43c984f720f103c60da905b07fa06e48e980f109ee41ea0c9c309139d048602280730a8e100c5e181210daa2d92090c073008a100c2a38bc300e601143a684f70566474c271854103720ff40d78261024201fc0428403036a416c32180d105921d0c29f84a3094a15746c38e851bde0a8404b819317063b5a159c073080606bc0dc84e3046e16e45de429d80e601140d781b9036a0af40fdd1d309c628fc27b823682bb1e1c86580a880e7057403941d389ce4bf2039c073139504860ea81d31bdd01ce022854700de0a8c159808500fe07ec51f89b3145a278c524863f08a211ec1e48333092e23148638c9701a6321446488271196221c46388fd10b21b5414e87d500e60fe450f40738816284c6128a3d00e60d7c0908a0f213228d2164c643247e138c6f841fb808a151c4f18a2d008a06d415e8a3d056611ec524833307920b1c22884971192209c4638859118a431c0dc81af00fe520c50983f90c82078450f81fb09ee1b5486f839d1efd0b1e15189b2858b186418842bd8c3e13b4a2542b382ba0ab64e58281054700a4022415d808a00a40d780450c8a08242468a2d02ba1c2c503415d945a06bc02281b90a821914104847507920a8c0ae905901590a8e3228209091a499c28c829b80c240b20aec15d13ae27844ec899d0c3624da0aeca4b02ba28f2065c9d5019627f214ccf6d1d1d09ee193815c839718fc0e5423784f641aa0ddd16b046d063e0dd818e82ab11140aa40878de6021a124c2491f5503b620280ec833b190c0ce42978c3216aa0a9c27302a508fe314823e818f1af406342898b5e4b1a09ac4330269072e0e5912c84af1c8412b428787d60f841ea8b5a82f329c40bc8a72850326cc1088a2c84f73d442cd907a84d7150402242658586118c242844880c3018452442519e26181a125c4fb0a820d6a0c9c9e71345018639b8a068087010c0c9806081ef03dc07d8169837a05a2124cf55032a3aa20d3c3ef034d010e7918042847f1e64650423d86660cac5ac419383260664729423b8c46011211bd2c5256e0c5a11ac7eb147d08ce0528044845316842ef859e813b027424a4225a96e5312110c3f1272d087e2aa92b084330404a73421787ee3ff2109d08f20fa1f24848416982d22662102c3d9175d07fe31e83e4836706cc4d941eb88c6522c45f868d03d5078e0f18bc283ef171c0de41f5813e11220f8c14f276d05ce2458c8b041205cc6c740a1859251240508317224e44ac37641ed93da04520f5cb571ad103be28280ee83d319bcaf741e7948e49e20f1c78f0f262fb20efcd2f18de09fc60c4197832e498413a828883af075c0ef8b5116e1077e37f86fd1699075e5f28b4f0e0a2de20e0d1a7036d06ee0cd81951e1d063e72a818f1cbd06de64f803d219506ce10d8a2c833f3cf47ee81991ced06762df8ce107724c4a0cbce711ffd064611882f10afe517c90041838a6e308a0becfb904823f020acc45302b1055e0ab8be082f329c49208a9082ef188c400417593262dda0b4cf0d061e39a40c88f3882bb185449c415998a2375a0abc737174d055622182c6827f11a40e040ed814a399c04180fc81cb15542ae814281a3190c2e3927c818b11ec88f40c38eaa410205ac5af230e181a059c4510436216a056c61f243901ee0a5821506e207dc46285e32a75018e8678f4704dd018619c8061033a395a030c19f1e163c22021c2ff1e89001e24281d503a6110c01386f3000e136c00a806300b20c64021959f00f61da4030808793da2fe40224061a106018203dc43120e50186acf80270de618142f9852f09d6405a021c44303aa074c056800709b6005402c8061004e1bcc21881cf2b0a0bc4118813d00f602b400384db03a6073c0ea80152b0a018c03280610086009c379844308620bc4242831904e60bec248911d278a0aac0438d151a223464658840e810f009c21881cf0bf618040e880b501a2265489591210b7a28fc90a8e210eaa367a03dd1b9196630540c88cdc800f10c424284a7004e1bcc056844303a610c4242807b0ee6567c17880c318c651b4059856700c2018c04392af04760a6c09f8541000d021eacf80c3004e1bcc221843105e2074c0e7860105f6522c01f8245027a054c6148679010e0cdc5274087804e32dc65d8ccf018a303203dc0270de602b40e981cf00f644dc004806300b2561411f813d129226744e6898313a2042ca3182da80f707540e883f501ca07440e980ad25c6009c3798431039e018c02c958503ea01ec5fc80d1004e1bcc30285f313da14bc275898713be273437f89e080f7073c0e880b5000e345413f8d10800f073c0e880b5000e021c076807a82a725240a98009016503464049072815b10c424284a7080e100c01386f303a607546f784430862073c06984db002a018c0328153015a0bc491689cd28c632d462c40ad880e) (ReplayFast.packedGroup 6 0x11400b8065043a103402f802f1ca200b48bf913322de06147b09498805b011408e801700ca0874206802f08de0b0c016806d054900b610e802d10190476022801700ca0874206805f005e00b415c86df02f204748bf4179808a005c032821d081a00bc15c86dd1c96154c02f802d1ca213840af84eb030a489432180e50b660ebc64f4143a742011205eca131b2a28b202fc05f008900be022802f00bf171402f80b5808a005c4cc405f808a39440328017030a087451f840d0aa602d2021c20502f100be022802f1ca211bc31281ef270a0c6c05e805f216e00b4032821d002e050c63282a90085050e85e94e080bf0114237802f00ca087400b8e51081247b402f8042817b017c97740438aa60912017c04500ca010c00b8643011600bc07294688117011423793a08087011400b846f1ca2189472c9198805b011403280171ca2010c05e8081005a4664079941281031714022402d808a394464980bd0116011401680810286572426e84d104ed050e02286430fbe005c31282388117011401680171ed6022c2e2805f18ae1d0a05ec045002e087420685531332394405e4043808a005c032821d081a154c4cc8e51008602f651f8185016b1f0413d4043808a17140228193002e019410e840d0aa6324c4cc846f0fbe394431281cf048a190c05a819f1002392c1588043017a33842aa86b90c0e1efc2c881ad047e25ac7f18181001e095a05ec0450c86005c23792252b7e0bb48de94970ef5010e0228643017a010c9898142848b28fc0c287c10489067e02292c9002e189405a880122be39ac67091f2816b011432187df002e18940e784fb0d2e3384ae480b5001e45da0c9c4d7008a005c032821d081a154c4cc8e51059e064c351866b0d761b1426882b9147e061426f8043271641247ef819f13261a047a48e9f200a053c12a427b8fd645047a44277808a1f7c00b86250c86134c13b8239905a061ca114193808a064c00b8065043a10342a98c9313321f7c72886250472190c2698277105a061ca724277808a190c3ef8625039e1c742aa823f2896181c33b850922d108e60228017030a057a0c9c045002e172c2e284d500225392032c04503260b3400b8065180e4c9ca728045059a392c60394b908de4b243ef81cf058612248c88277037647bc1e1823913b60114237862500b225040f7849f05da172c12591bc84730aac35b823880cb064ca278045002e0194a098193808a11bc3128193093d06660788198833b217c0224193832601140ce80bf10bd09de02286430b7e02720cec045002e019610e841300c9057e0788e9880cb0114237862503de02e40e782c30912464400b8319062e057c1e183bd08820d3c0e38f9d00ca067446f426da3c2485c693421d808a1214add8a4b1426011485b8a352586292441a80a3296225dc4748296842f120c861930683cb085c14c81e51d11085e672829504f9077674281dc83cb09dc1478e8083a71e3c71991b683330b9472d4193a16e004a07cc2b1057200eca0c40978f56467c0e78d390e52025c6c386070882000407c85b309c2134426b86a1073103e689780f907321efc3bf824081e33dec7c981991e7102f62ae874280f302f40c981c9101a17240b8807901e20224870929083930ff44064193901602f602285c902e202f427087430bda4bf205ec0eb008a46c407485c902e20b240e981c3043a0ecc1ba819280bb27dc02e8a48815f266405e8093015e292422f8a1f147a0f7417e822113c6072c50940bd973a2662057ca49146a482c4bc882b08be186c4fb80af173a079205bc47b1fad00a62488a4b008a171c32180291366187405b89cb03a250ec0b591b10d3e50f421d8475143e281ca66935d013a0f5c51e893704f655940e489e2816f124402280291366292c1088217143e02dc4fb826d0179085e108847b08a60114aec9243118e3c7451e40b78922011401489b3042218745128a1308d20fe41a4821711f602dc4f1426d808a18842e389f704da1514524426d8922011401489b314961d34884880d04da272a06dc0db13f5005ea0b801685cb19fc74c4251810e1ca404641fb83f6000a120c1f504a1072e2308401217e08c4abd8241214904be02288350146416c09c8a35147a184c0978809100e292452582970dfa1e34653412f808a505c4cc8a3520b604e451e861309fe04bc4e5862519a2287c0a581cb0c86171433241cb947e06143e082351a06072a171c215145909a66bd8ced04d10a1e13f89e2840b0a1c10242e18c4a10ec2198e17093d02966088a2c8107020c05242df803a0a2c03a42dd9df61f2c77c420b9816082c7f1880c85b7190470f41af87de06ba16bc643229e15b43a141f583ea181a16ac1d702290b4e206855320990af69fb8d70856735cc16a425f875a12c20efc1df183a35520e3c2c3091243a40e3420d890a0b0c23191631ad24fcc003951522220bbc657820c844f0cbc11382988057097c015420582f208145b383cf16b908169208204801b003451f42a18b8e44ea0e4c64503a2171ca1d816b287a4d74a66842b086e10ec0e48405013a05140de84ef23c9027630f85552626027430341c982d6171c0e441178ba2187c8b384c30b12045c2c640e7812a480c62e80e685330a647ea429d811201ca14cc0450cc63f6a130c6cf0f661f4a122cf45208e)) (q (ReplayFast.packedGroup 6 0x3ac03089e30daa415477f83db01b626f217dc089012613dc08c815f04c609ac14e911d0e52292404389e30daa41d217cc11902d61462175c6150fcd038ea2a80e285bb0b74779405180a2075488742e782be1fc43948773043f046410f42e588a2554215ec5550579010e2aa811900860b862b68524843f057410f42d78502272a12dc5b100ad05de12d9255048901160bb8044802f005c02242cd85ae0112105c20b0089020e041804485931fe402241f783ee0112042c085008906e60dc8044822f045c02242bf8e86011215ed2ed0089027604e804485430a8402242b9a6620112125c24b00890a9634c80448383070402241b7836e011214ace7b008903460688044851f4d6c02240ad815a011213ed2fd008903b60768044818303040224037806e011213dce51008909de89c804484db4ca40224263a4fa011212ecfe30089096e378804484af376c02242559cce0112128c6a50089091664f80448473432c022422fa0b60112115d5d50089013e0278044844b570c022420dab760112102cc0b008907be56d804483cf505c02241df8a6a01120e4c835008906b68d88044833f196c02241998cb201120c9c5bf008906062e6804482f3172c022415f8b8e01120aec61f008904d62e88044823b200c02240f58c8a0112072c809008902fe4038044816b199402240a98cc60112037c661008901ae32f804480cb1974022405f8c4a0112028c6210089010e022861f23fd00963b3804480073ea40cd8ea6800301142f88541012600040018cfd004a03ac3ef87290085009621d80930fc611143f08317063a449c8f54003808a00942f88001093e07bc01a8003012615043ef80b905c2014402f8c8d29c2083202fc0450fbe17e42f8906080a3000c04980eb00c23822021c06113da38aa012c43b0002222402287df0bf217c40019060800301142fc85ff0be2000c33280930a8200043f184450fc21f7c02f880d004a13dc10188d509c2010c0e181c501e60194180817128f601a46e78115028a30c46d8803500a20bdc0eb40658bf217fc8af85b3186236c402881751c2101461478d3e808701142fc85ff09c2150446a87e10fc6080c27b87df012620342f881c9080601948af8069019a16cc62a898f008630c46c6828b1a9d009602287df0bf217c43328093101a1504035805100de02a4203802514921b544f140259a8600944f140a99a661aaa028c04500d61f7c2fc85f10cca024c40680a9186213b4700843b0fbe110433e8051170e02d41de8171035204d40f340b58fbe4d44897918302660eba054c29d080e351c4f1406b808a17e42f886650126138c26b80a900d630c2054c1c3233a0144700406b808a1f7c40685f90bfe07242018407057e453c0ef806b0b6e06ac5c2815d1c1901ae0ba80431bbe388c6a78d791b42158c024911880d351ec9b1405f8006024c02f80450bf217c417c866480bf01142fc85ff0be2000c332806909da017c2a0809300021f7c220806b28e202a41c7918323ee381465489ec81530dfc2c392fe80d710044064069800630c4001899900be347c0348ccd06ae34fc0ca81a1003a33cc6d8837f1c1a1a240358e01052608bc43b83c51722359441287c91c2101ae02285ff0126150400087e3088a1f842f887df040613ac46a919b0b0e38149118fcf05de075a034cd1f033630c2032c0450a821f8c22287e104062354907405f808a000c04985410be217fc02f8b85199a162c034405f8002111422385f90be21f7c2ff822502824ac417b89ed1c09010e3ef87ab015205d4723402f846a0942001c02f0006011433185d109ea172c4cc81411892336c0cd8d2a8007011401786630ba2171427a85cb09e626640218cd10f82000c11a8c44800708d4001819b032a336415e8d04808726642fc843b1a56312409581a1033608248fc8dc319b635c41bf89ad076a3932017c045005e30aca0b85f1093e07bc4cc80450cc610ec3ef8d2b09ea13cc6248195034234346e18deb251a26b48f483771c9900be02285cb008a198c0dc85f103de127c01a87df244a13d43d5826d133100b6303857307950046022862508de127c022806500d611bc16180110912358c5c04011808a017c00b821d08263944008806b245200b41378043008a1b1c00b802f13310196022805f002e08742098e51002201ac914846f23da00b40e784410fbe10ec21f8065078202e405f826f22d22664a17826c80db08ac0ce406b808a005c0459499043a017c01682630086102403580111ca2172c1224011808a11bc312849f008a00b400b8011001201ac033949901ca16fc3a14011808a00445c040658586112400091848023011402f802d043a005c00894710aba03d4079806d04de1224ae983b30b8a0192036c0450c861b1c36485bc80cb011400b81991331017e022802d04ba096c12c8e4b043a005c23782c31ca2073c2a9840d00be02d403285fd0bfe11241898bb30aba03ec2af87c7005d01960228e51043a02d4016825904b601943e085c5008a00b423782591ca2087412d80b500ca1f0432180170c4a01b49cf85b480db011401682590f82087405a8017081a154c2d884e302bd01960228017081a154c2378625273e011401786430b8a16da02fc045002e00b412d8e4b08de0b0c21a84412296022a017c27b147d00b602280171332) (q (ReplayFast.packedGroup 6 0x9ac39480cd0575002e00b80070086002c20386dd038a070c721800d01e609ac36c8399005e33040c5806f00ca003c743860728564c6a027c0352411002e1358017008601bc00b80430126013c370867100be445c3398b57017e0194049800100d2018c303850b13c6002ca43808480bf001c21c843b0946121c0e281c301e6062c037806504d65782027c093002e010c05f821d0cd61a44349806f0b0e017c251957b009d017e2c38007001a445c02f807313c5018e049877302a5017e03180d504de547c13e4043812612bc201840709d6017c3478225009e12b4021842f22463cba027c04f01264bc400384850259017e257840701264bc45ab8043090a01848454043895e101c04992f109d6001c201820d095a08742178225063204b200bc0070f821ae4003809307fa4c1c0e281c308c60eec00b81e90dc10096030907e802f22e407c4007808603440af800702ba01542aa84e109d601a401287790489001e04c8043012613dc03c800707fa100c13580d102be046402f81c908ca06e400b84a3012d0266003840713c6010c04984f7000e100c20383fd013201e4a4380d10109026635e919b04de547c0fb40798126010c003840708060ff427b80d102be002403c886f13c602148cd81e0810b36b403940798126010c0038407080636b427b80d102be07ac5aa92f113c647840309019207a09fc75a4073a3c224ca003c04309ee057c0e2807301321af4003803b00f1001e021815f01321ae435e809301a209ac03981dd09ee0874003932d0109001e021815f01321ae404980d100e613dc10e8b7f223a001c16e409981260344021807309ee057c10e81c302e22dfc370866f0132447400387bf05b90266021807301261b84349866f02be13dc0e1817100c6034413581dd043a1efc042c1e505a901e614189e280e7057c021809309ee070c0b2817102de071413580d100e61ca400b81cb223a051496c8f7880e7057c021809309ee070c0b281c504d60344039801708c6072c74d90a480e7010c36e809304d6057c27b81c301a201cc144855b0f4e07b2039c15f008613dc0e18165038a09ac000811900e6033401a919f03ce076a039c0d10086057c27080250db2024c27b81c5038605940b8826b000204640e487bf00e619d4285800b028a420c042407393da008c303806f095d010e02182fb00f1015e20380728087024c52480430806101c02b803f07fa03440af89e30daa02642aa82cd020d02663d591e11fde40d41458eae80af026402180d102be13ec1fe8407080605dc04980568133010c1fe840702be100c068809303560af402bc7ab09f6453c52491e113c61b540819034808709ac02b815f013201540e2824b09f64e0cabd80432b89015e0af809909a2070c2d885ad02e205bc0e2811900ae0e1404f82e0813302640af81c3038a03cc00080d102321eac06d81c9002e04a48cf81db0512015a06dc7ab01e6051401e825b09f502661358098813f420c13882b68087057c0e281c302de1e2c23081710002027c1358042813f075408c84fb0b5a16c4037805706e607d204cc15f038605c40e2804309f616c402b83730b5a05bc00080d10232024c0ae813300e20b9c0989245148e075407186070d4e026408481f508c6027ca1280a12611027e038815f038605bc9228171008613ec2d88057000204640ae81d50b5a042404982e701c6181c353809f16fe4d9c06d410982be070c0b792450232000402184fb0b5a05740ea8607013e026403880930b62015c17381c5026610ac57a82f51d26044c4f1404382be070c0b881c506b600f402b8109026644bc0218127090a4862093d11b1989042601e912f0991039e9cc808581260184049929901d20176075836b1ded01560c0813329b609f402e840321a601542768127057a039cada808481cf100c2308c41010b4a64a2d405d8212039c18880850f8209aca6d81e701260c0c066805d01363b32181d4db0266060413e810901ce02143e0954b03ce024c16b81ef101a4fac3d1946b0b1a130c26b84eb046603ac9f886ca84fb05a414e81be82130574049827d06062032073c3f3010b04cc0c0809302120fe4406808521a5039640680b480b30164073402f817e039401742dd86d60b72096c23502590ca621b84a8800310cc00042f3883628f215dc2f305750c9e0af834c85770aec4fb430189222032168c0f300760052132c0f519d908261038209091a4d72093c15d024e156210ed4852326100c180412d80c24784853400781d20b442318485000e0b0c9f9812d043a22fca45421d858612149cc88bf174904b68418007090a0b4416193f30d6e1b741cc826523aa545410e9209223a0aaca8d812d22550b4623180e9227e0b0ca8a82d105de2efc61391af1ad1083e4d9820f1395065e0cb89e285bf21cc16f4323826a071218ed1bf00e90c6e2288bb0862b1554aba4313901a4fac20941d7a1b219da061c1d70186427c3a9903a83af4254061c1d70e9e030a0ebd0970ea240da0a9c0270872390c88b840702a6075a0fcd41312b21ca2092c959024a07e2188c00d046a0c3e0d682d680fb01bc054806500fa4ac2184c21b13650c1e7398faf19d239f212bc2510916095c4064301a1a654da17fc15d01690bf619589b880f313dc08c815f0126098c03c8b7f053a022406dca4901d2) (ReplayFast.packedGroup 6 0x18d416b836b03fa21a48638899118a016a01fc093007e2922021c47b145900fe516826b146a010c01f80f50232009400682d7026a28fc31a85f90bea360450f832d1426185c54983e3147a231446388c911de216441393052132278c07f86d523b60a92021c03f01ea0464012800d05ae27dc210806a807f0464012800d1365005600a81c2804b024c016899905c6046451f814d004a03d401f8043030a1f0402f83ef1e6d017e5e58379272500fe016899905c6009407a80e901d60dac01f81571dcd00fe1f7803e80b703d41b58a2d149201841858a06808700b44cc82e30232016c02191ef297200b41718119147e053431a8a2d149202dc4fb405b8912009408c80f500860964a0e8a3125be0efc6dc824306420d3c603912700b6091c1584043933200b40128119147e28b452489e31f5a37ec4b980bd01fe4b04525403f81ea03a41b58ee2804b009404b83c9023228fc516802d133226cc0a68084805b03d44e5402581260664016826b004a11cc2378728804b17ac016826b03f201940128097023228fc0ef803f25262fdc8f9944126d652640a384d5008500fe01a8097023228fc9468a611d0a1ef402f83f7244a526426a807e804b025c07a85fb0bf2104c20880c108d6077c135812b007e00945cf405f823228fc07a8185005e45044cc402d805a03d408c81850762019402f83f701820dec044819680bf025c01685eb023203d46dc90ad244a25641358098805b09ac4cc8119147e024c0328199005a138c27b804323de017a04bc17900ca266404b8fb0805b00b47d84043a0e2010c8484099823203d4493402d805a06547564097945a03d4064406f82321f7c09a81d102d61a7ca1e806f0412533404e407fa3c201fa046c08d0076450451f408d800206143e08f430076024c13580971eba29243aa8753005e02347b280bf29c1025e27b84f303f50226a38805a810f123407a81d106423e0c2178445048102160598a3c80f302944f1407393fe0cac5114025804a292201cc0391dc101be08c823b0fbe05ac04482a1064e50f4104852d080a02aca8f856a80cf019c08e808114920cc47c3406b84d628d2034c0811f0d019e11d8119010202d2031c315057d015e23d8fd2807700044cc402f84d600b67ad80571ebe024c6848d0d026a05e40cc806b09ea266479d8e5f031e06847a5802f1e7e0dec01d94e7005a142ca1591a126d63d8c1648f671ed21d3c0f1402f80c604d44cc8f3b09ea063c72f84e91e9a05e402b8f5f01260a4c01794e700ce033c1678d2d1d7644d49138d7c80cf13d472f80571ebe0a4c26f8f4f009613a47a6801f23bd00be27a8e5f00ae3d7c1498081147e04d44cc8f3b03423d2c0c784e91e9a342c683835706fe00bc7b488770f92236c68b8c2f09fe18f42b290f10ad22452031c13513323cec27a8e5f03423d2c26f8f4f009613a47a6801f031e05e402b8f5f02820d5c1bd8f3f0526477c017405789e63d6a028c0932325010e2cd8f5a807f00d410c81c71a5900f62ab87bc805f1a040864015802a022427b89e3026a0a7404481bf129e4dec7c98fa705223dc200ac001055a03d404985190a5a0224000800b002a009611e80ca802b024c09a829a8017024c5244007815242a2000c1350002024c5248007260e22e4231800b13ed001e00382350f820054049806101d60094074836b1e0500960008057000e1f0411a8093002a0184075903f07e6292400680f50456121c6c981a9094e3b6c798846303b227dc19289a0802b000402b911d13ee4e640498a490017022498a89e3044e284a000c00b00021c7c0038015005e014401f87c1046a01a2000c015000e1f04028802504c600bc0058001008607441158205090e059c0b08063115634c46c58233061a291c01e8449038a12941094063880e33045c94043802a01440038043080e195c03181c280a3100c0734043800e002c9628a3f002a09ac3e0802f007e010c037805100c60e0411b857b051a278a031c067049d01460128263002a00bc00381c5037a34840339389031619ac52380fb1be5010e005802504c602b43d58212804b005400580070f820094201840700a2019402181bd0426018c9c493f1148e12141064063800e002c0288065005e00942018407007e00543e0806300d30c1c4f14063850a05d2028c4d7005d009603284ae802b0ff42578065005e0ff40e28cf1117200f40e180f3028a15d40ae816d002a4c1c23184331c864ae40d68483012601442c192b1019a45ec05080eb010e0092017c00b09f6001c962802f07fa4a448ce8216805f002c27d800700c61f04034848503760b0c135802e80d3001c3e0800b09f64b1438f809301d608d403480611d6e0a1c80d40698f8203ac030903e80c7001c00584fb012612bc1fe826b23a6018c24280eb00c208d48544063800e024c10684ad085e118c077872901d6017e0618a488087002c1258212802f19d4a65400b800e002c2f685f5016a098c51f8093002e100c20383fd23a60874270826b09d603dc02185610b1a06ac9b283810af600bc11a89e304ea0a2c0f58f2f1d15010e33793a4802f09ac0e1800700160714111801708c6447498384a70f82121c71a82dc802f070c003800b038a088c2fa826301261ca404380170229002e0038093002e002c1fe92b9001a4c1c10b8463018e)))) (q (q (ReplayFast.packedGroup 6 0x28d42138347068200241148907120a25c447c895d18f62be43e982610da6205c4a98797002b158c016400981260d041a3842704d6001c4cc814f0f6a0fbc5248a350d6a056c43e895500121b4c496863d122225dc485896518f643c43cb8af8801303643ab4007801206b450f80930012124400387e5101a00a40f782f3147d001e0498135092200240d682a31492292c0038a3f0d3e0be40308a0700de0cac4f18e3f1b6d001e00481ad0b261fac3e08007149600240d6801514260154035808913c50056049800b026a002413582330a5a01a451a8a4906ae010405d8a3d13ee130c165823f006100260498015092200bc00482a3149209ac51a89cb05ae26cc21089f7007200ec1eb83e3143e01dc509403b8126124415182d7136609ac51a8a491396010c004802f084227dc01c8015009a284c590803b13c50136049849105460b5c4d9826b146a29244e58043010a231c42c909901fe232441388cb129a2314863802f0722029c21089f7002a520c51e864101be02640a4804d01a604140278a3f1b02287c603873113c5013e00581352102017a021c09309220a8c4d9826b146a292416b842113ee002401789cb007211c400a82c30666444417789e30de608c45098a9307c6231446388ef10b2239c84c948301fe28f41358a351366186c4e58641275a4c142598a1f00be36fc51f4039812609ac51a89b31492292c060811102b2014c50980ff13c60f2496a40158126292400a832b140d005600a806908a21244017849d0e8e231200ac4910559002624882a300860a04021849105460b5c005806701521244151813504d6005414e8009040e013c0b440098126124403381ad01520054205829d026a0a8c13594b71d0e03340b582350f82020c10092090072025405982c3037613ec26282a706322fec895886d08e22034a3d800923c242aa059c00b010608046c94083835a05ac3e0823504aa001a00ac093035a0a8c1358015016e02e411a87c104aa03ac030905c80cf019c4e58083016e02ca05ccdeb021e0c8a059c135143e08d43e0811e8107002c04989cb080a09ac24882a300aa019c0418e8713c602241348a1f140e03ac0308db68113024c0058a490a5a1a7c0a48a3f0c7a287c06b8a3c8107024c524833313c5019e021849105460c3a021c09304d6124415180cd0146292451a8067008602cc03484510c360e44864957106660cac1e483d710c225ec63f80b9010606b403b82fc810704d44de89fb13a6020c044404380d2024c23d826b09220a8c0668067296e3a1c0518a49146a114430d8391219255c4199832b07920f5c42e886111d225ec63f80bd13a6010c37993d2817b09ac15180cd017a27840098a04817b01dc503406784d6028c51a806708f601a486483e3142501a624882c680cf019c0518491054609ac51a80b300d202a4864899b035a01bc1f940a987ae0f8c4dd81ad141101a60498491054629241358a3500d20f5c1f180b91bb2268a034c0931bca09ac51a8a490936432446381f31361019e04984910546028c5248067016601a419980a88167124423b80b2817327240d68a1c816700bc0d68a1e81531244151826b146a0e444cd81ad07e6102c05b40678126292424882a308f601a4199806680d309ac51a899d23162742033c47b09220a8c1358a35072226ca01dc09314923264465894d0daa11c401d825d0f0e25ca01dc09314921bcc3ae402d8166272c24880b3005e09ac4cc83ef146a184c10a8069005a28fc05e8c6b2b1e24ac4f1844f10ca08d44fb88fd027d00b6034826b133208540168a350c2600ec0548a4b00ce287c4f1847313ee0b0c0088b2104620bc405186f305b650349e940a9812609ac4cc8215149202a451a403b812609ac4cc8215149228d401d80a9a2f2281a01dc06913c600b44cc8a4b042a1f7c01d8011015101a60498999042a29241998151118a431cac78a3f042a01a2016c02d016702e44cc80c513ee07441f780c71366292c10d8fd30fbe107c50183050165031e4cc89b31cba287a05cc999018a27dc13d82b900b208d43e0800781260184075800721110166049846f03be02e40a1803504f60204a5a817b00c203ac02c8248818b0314525809304d628d4524870113320fbc89a827701462a3c50340c5812629241358a351332030e64489b2818326cc0628a4a816f05ac00a40b3a1d2284a02ec09301d2018402e40ab86122662054c06713ed00ae176802a811b08d404640a5831a0b4a050c0930625002600481168077122401d409f84220c6a04ec193043d026610882b2812f024c105408981fa0952042c21105c901fe0ae812480d704d4076406582ba5162031c0930dc1017e0c982bc802b04d400a405b82ba161a02bc09302f9010e2348190807f18f41b6403b84b211ac2cc83f7069204046ff87b6805f010c4e5402d9332272c4d980571479009611c82450326130c26b87af00c5003626b80628017002c006803b01ea083c016800d08ca0094241806509590096006811901ea1fac046400b804a002a016c119147d00960128f91004a067c7c3402580ca00340128483005a528c4fb402d801a009424180f51396000408c886b065e281c4f1937107f609641218329062d009607a89cb0232003401d8a3f029a00040c2802e801b00b401f816302320094006809301ea) (q (ReplayFast.packedGroup 6 0x28fc007801b23de1b140498a49004a278c19986d520510096049826b000e26641f784910046411c8268f930a72018410d8ef329722b444d94023876a0fdc13281228037002c0ae80b5002f024c007800d147e001c4cc8491002e26cc61582570245005e049826b000e26645248491146a086c30d8fa7187e4a243d18fa914261d5467c400d801600142aa800d09a216cc3dd8a1e801b00340384015a9721db2006c0930922203400794430016024c00787df0aaa0574003849100e2005c00a860703aa0034944801a801b08e40db82450f6e003200dc09304d628d452480230e021dcc4fb40158126002c0ae8491000e005c135812b00e2003c3ef855513320fbc5248a350c0a00549f580250fe6469c37780e3003605fc3db8eb3006a0b4417b80c313ed006e0058c3707563e4a00bc00b092201c400787df0aaa057413581cf08e6181c00a825d234e038ca2792111a7201b43db9042802b024c2aa86e900ca4a240eb400f943e00161358007133228d423b8005147e005c01f802d001e04dc020801528d64fac4d9831f14250056049800b072612440028a3f002e00fc016800f04d6001c4cc81930aaa08ec3ef81d10c0e19c4353804109a216cc8909113010e01843f28015014a0d5c00d40418126002c0028a3f002e00fc016800f04d6001c4cc81930aaa11c40e8823b02aa19d433981c10f3208e409b87df030e04f467a848d00c20d5c89587e5002a006e7d5821b0035003e2488005147e005c01f802d0726001c021928b0022123c0e784710aaa064c3ef823b04d6010433a8799047e25ac005860702aa142c1208fc9001e45c2021c00713320fbc4e5814b1366190404f40418aaa4a2c0058011039e11c43ef823b04d605540239412805b002c04989f7149209ac51a800713320fbc6448491000a28fc01f85550326005c3ef823b005a0e4c4d981cf2516181c206904b0dd20194393403f802e00ee3f2803a802f024c13580071332292451a8017006231ec4bd88cf10ea08544e580930922001451f8a4904d6001c4cc8017146a00c463d897b119e0b6443a8215008202041c9803f018d01064d48b39010200fa018c0151475005e04984771492005c4fb83310012292a00bc093001609ac2488005147e01040e8809d0aaa064c0ae8477000e26645248a35007e00c463d800912f60cac4678c8d05b2181c4d082c3091a433462e86a71b2e005c0db4031800a28fc016847704d6001c4cc8a351362186c75f82d91422231c01888e700be12cc9d64041812612440028a3f005a09ac003899907de292451a804313ee01046f2812b1c6e231c42c88e712e231ec4e489b10296027c30d90990bc203fc28b84b300bd010e0498477000e26641f78a4906623efc00488c500862722020c09304d6001451f81cf013a11dc0038999149228d40208c7b001225ec19588cf10ea08544dc8c2b0021010600389991392085402090af118a010e86382da8083024c2378a49066600844f08cab002100fe049880d04a100ee00a8a3c805b024c1358a3514921c044fb86fd002a001451f8477000e26640168039142628f418f89b3002204dc50389cb065601ea01cc09304d628d452486fd149500c600a8a3b04d6001c4cc8a3501fe04e44d8821b17560b62016c09304d628d452486fd002a1bcc52593eb1479006e10a8a13136630ac02c8b38800b024c23b800713320fbc52487b5029e0014195808f0012005401c88b5116222b448688c912ba126457c802d08961e1c018801b147900e60498477149200141958009002a1ed413580071332053c04783ef146a40e43688417068e09349e488c511920b044138af90fa61b4c74e4031812611dc5248005065609ac003899907de124451a88af1162239c4648fbf215e27dc01493d28013024c135800713320fbc52482c514690016049826b000e26640a787b508ee0fbc5248a35000a023c1628093002a00140038999029e1ed423b83ef1492002424c88c5119222b4482882720721b441148af921be1f4c1a3815b0da606c2004c015000a001c4cc87b508ee0fbc24884170896113c81c89f7115e22d445888ad11ce243442a88c912ba42bc57c87d300521e1c51e800900371bcc12e8de518562842004c09314921b4c0a7826b146a146c00488d912ae1e5c2a881fe8013345c17481a4800b024c13580071332053c3da847707de292451a8333066200e400484170926113422984512072005445788b5115a239c486885512ba08a40d181a70fa6006c025807510624544420884b1a2e046c28d80050161002604987b504d6001c4cc847707de292451a80090bc2179428083e5120e243c4828971116e257463d81f120722be43e98261068e1b4c74e8015800e0052004c093149209ac003899900720cc44fb814f0f6a11dc1f78491146a00243a987d31f1625744af890511ce00c201cc09314920ccc13580071332053c3da847707de28d437d86f50eaa1f4c4ae88ad120a40e43688229068e1ad4334815a8013024c524826b000e266419889f7029e1ed42488a3500121cf436888af116a239c486803180521474016c5d5272900a6051819d036500260498a49000e26646c18333029e1ed423b83ef001240e445788b5115a24344ae8261007e18f4881859d039a02442f384288013024c13580071332053c3da83ef1492) (ReplayFast.packedGroup 5 0x266400680111b1a2924001902913ee1dcc0ae849101ba3e1c8f7821b20621f24014902f1d9247643038577011626ca008c9f70006005400b8093000e266452483ef0eaa412c7d48215043626cc2488c2b033a24fc206801104da0bf200ac093149209ac4fb87730006006c0038999001a0fbc00a87530032007400f80211c1200f4005809302ba09ac0aa92b10fee0eac0074021812647ba00fc0930f62038200ec093003a084c84591290d2a1b9c33b401d8126124465f90890f924a248434019812645d4826401584d627dc3b98003000e26641f784912092380400a8411082643a403c40158126001c4cc800d1492000c1f7904906560ccc4fb8005002a0bb414f82a91da24034752801900920c7200ac56313323f9c3ee906309da3e9c75282b5032a066c7a892bf1e4d000e049801b0ac629243668003067a09cc01182ab09d6005401290331fda419c19887dc802b024c00d84eb09c2000c19e8023054e0abc155827304d61c8c52480071332003451f86cd0ac60fbc00e805b006e155c07f82031c261bac373801506623a4481790251fee40b400f86870242234c25e40158de6009c0028007092227dca358015004240943ee8298802b005450f4021812629241958005000e26641f7802105fa27ec0e9851313f100760498a4920de3f948138ea320121a2400e833100920b7c116402581260014135800713320fbc52487870fe21f54717895f07ee25c413340238006006c003899907de414c0498daf067a09cc2b1826b09c213ac27b9047208a01f474c8da9003e15dc0258075209e20c434392388007024c524826b000e26640068a3f0036158c1f78a350046000c82586fd0e021bec4fb84e109d613dc82390451d3236a47c98515003e133407882151d9e12f46f588dd107201d4139806300a2011404b89c88007001c4cc856309c213ac27b802520da3a9c7d4800320ca012c0ca8f29003e3d4c9b2919b1fd2403c345827904a50096049801b09d6001c248826b146a292438089f7004a4fac2388045047e104c33b82ab1c51009604983010047002c17f401b800e1244339867100361adc01180250406104c05093eb00724212012c093000e26641f78a49209a412c3a890208047024c00d86bd0d6e1ae41358007133200341f78e85067611c4011905320a241348008daf0fe208d47c986d909ee278c96f818900c23e8c1c48f968047002c0ae80b50126002c135833b1d0a11c400d8723000e12443f886d909d6003c209805b006e180409d90e902e6017200bc093000e26640068a3f20fa0fbc8248491101a003c0508023002d006e049800b02ba12440728093001a))) (q (ReplayFast.packedGroup 4 0x1c449da89e2800f024c1358a351492000c00280bf14961bf409788b91366482c4bb894d000e278c36a80330eba22440c18707140e1cbc242911d058634ec7428ba4800f024c5248003000a02fc525826b146a04bc4d9920b12ee223c37e8001133210048418a0721fe27dc85f8487041e097a002c003000a292c233913d0016000c0028a4b052a02340408262800b002c1358005143e001c4d987e50006000405680ae800f09ac51a8619000608bc09780ff156e284a002c09304d628d452486fd000a28f43c682eb12ee23a4001800113320a5c05181c91366026c22f87910442278a002c00b0159000e5168093092209ac51a8a49000e26640028003001a003c0188c7b001225d44bd841f005e22a44678a3d143e06d46e889b3051e284a007c00300750036001803b0126292419889f70666000c1358491146a00c440686fd001e00443c68057012609ac0038999149228d4001803118f625e4415849106660cc44fb800f00223704002821500190046049826b149201cc00989d8800705e4001400d9396287c15c89b28007024c13580071332003451f80051492124451a8003066232240d78a1f1396095c4d94003802a000c003899900220fbc81089f709223e1c00b8c2b033a01fc209802b0819005e00380aa802b024c005826b000e) (q (ReplayFast.packedGroup 1 0x25dc47480011366072405193d28003024c0018005017e292c0038a130f1e09ac51a861914921bf43f78975104e22a40008999021635dc6de8a1f13ee) (ReplayFast.packedGroup 0 0x9304d628d40018005017e292c30c8a490dfa001c509878f0fde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36715 : (runProg 6 (evenMask 217) (s36715,get4 s36715 0) p36715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h63 h64 h72 h80 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4045 u8 8) u63 63) u72 72) u127 127)
  have u81 := (R (R (R (R Z4046 u8 8) u63 63) u72 72) u127 127)
  have u33 := (R (R (R (R Z4047 u8 8) u63 63) u72 72) u127 127)
  have u97 := (R (R (R (R Z4048 u8 8) u63 63) u72 72) u127 127)
  have u39 := (R (R (R (R (R Z4882 u8 8) u63 63) u72 72) u103 103) u127 127)
  have good : Claims4 f s36715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3209,(R Z7581 u44 44),(R u1 Z3 1)⟩,⟨Z767,(R (R Z4821 u8 8) u72 72),Z767,Z767⟩,⟨Z1450,Z5939,Z1450,Z1450⟩,⟨(R u109 Z2324 109),(R Z6632 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u100 Z177 100),Z3503,(R Z7824 u44 44),(R u100 Z177 100)⟩,⟨Z996,Z4959,Z996,Z996⟩,⟨(R u29 Z1567 29),(R Z6110 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),(R Z6806 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z460,Z3713,Z460,Z460⟩,⟨Z1157,(R (R Z5182 u63 63) u127 127),Z1157,Z1157⟩,⟨(R u45 Z1879 45),Z6284,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2750,Z7165,Z2750,Z2750⟩⟩,⟨⟨Z559,(R (R Z4734 u8 8) u72 72),Z559,Z559⟩,⟨Z1350,(R (R Z5430 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2178,(R Z6452 u88 88),Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R Z7419 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R (R Z7636 u44 44) u88 88),(R u1 Z40 1)⟩,⟨Z796,(R (R Z4850 u8 8) u72 72),Z796,Z796⟩,⟨(R u29 Z1474 29),(R Z5984 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),Z6666,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z244,Z3546,Z7846,Z244⟩,⟨Z1018,Z5023,Z1018,Z1018⟩,⟨(R Z1632 u64 64),Z6154,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2574,(R Z6838 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z489,Z3760,Z489,Z489⟩,⟨Z1200,(R (R Z5234 u63 63) u127 127),Z1200,Z1200⟩,⟨(R u104 Z1953 104),(R Z6326 u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2780,(R Z7233 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z582,(R (R Z4754 u8 8) u72 72),Z582,Z582⟩,⟨Z1383,(R (R Z5508 u63 63) u127 127),Z1383,Z1383⟩,⟨(R Z2214 u44 44),(R Z6488 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2990,(R (R Z7454 u44 44) u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z87,Z3373,(R (R Z7684 u64 64) u88 88),Z87⟩,⟨(R Z931 u81 81),(R (R Z4894 u8 8) u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1495 93),Z6020,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6696,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z291,Z3596,Z291,Z291⟩,⟨(R u29 Z1057 29),Z5066,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u100 Z1749 100),Z6192,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2613 113),(R (R Z6939 u44 44) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z508,Z3806,Z508,Z508⟩,⟨(R u29 Z1255 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6378,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7336 u44 44) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z615,(R (R Z4775 u8 8) u72 72),Z615,Z615⟩,⟨Z1409,Z5648,Z1409,Z1409⟩,⟨(R u100 Z2270 100),Z6528,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7487 u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,(R Z7732 u64 64),(R u65 Z125 65)⟩,⟨Z972,Z4923,Z972,Z972⟩,⟨(R u93 Z1527 93),Z6066,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u104 Z2475 104),(R Z6779 u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z343,Z3644,Z343,Z343⟩,⟨Z1118,(R (R Z5101 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6242,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2676 u124 124),(R (R Z7070 u80 80) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z539,Z3860,Z539,Z539⟩,⟨Z1328,Z5347,Z1328,Z1328⟩,⟨(R Z2133 u97 97),Z6416,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2868,Z7390,Z2868,Z2868⟩⟩,⟨⟨Z694,(R (R Z4797 u8 8) u72 72),Z694,Z694⟩,⟨Z1425,(R (R Z5749 u63 63) u127 127),Z1425,Z1425⟩,⟨(R u45 Z2303 45),(R Z6566 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7519,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3310,(R Z7598 u44 44),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),(R (R Z4826 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1460,Z5956,Z1460,Z1460⟩,⟨Z2329,(R Z6640 u44 44),Z2329,Z2329⟩⟩,⟨⟨(R u100 Z187 100),Z3527,(R Z7828 u44 44),(R u100 Z187 100)⟩,⟨Z1000,(R (R Z4965 u63 63) u127 127),Z1000,Z1000⟩,⟨(R u93 Z1590 93),(R Z6122 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),Z6815,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z469,Z3719,Z469,Z469⟩,⟨Z1167,Z5193,Z1167,Z1167⟩,⟨(R u109 Z1917 109),(R Z6290 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2757,(R Z7173 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z563,(R (R Z4738 u8 8) u72 72),Z563,Z563⟩,⟨Z1355,(R (R Z5442 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2184,(R Z6460 u88 88),Z2184,Z2184⟩,⟨(R u60 Z2947 60),(R (R Z7428 u80 80) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,(R (R Z7667 u44 44) u88 88),(R u1 Z44 1)⟩,⟨Z900,(R (R Z4855 u8 8) u72 72),Z900,Z900⟩,⟨(R u29 Z1483 29),Z5992,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),Z6674,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z257,Z3566,(R Z7851 u64 64),Z257⟩,⟨Z1029,Z5038,Z1029,Z1029⟩,⟨(R Z1654 u88 88),Z6164,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2578 49),(R Z6865 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z496,Z3764,Z496,Z496⟩,⟨Z1208,Z5261,Z1208,Z1208⟩,⟨(R u104 Z1963 104),(R (R Z6346 u64 64) u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2784,(R Z7273 u44 44),Z2784,Z2784⟩⟩,⟨⟨Z593,(R (R Z4761 u8 8) u72 72),Z593,Z593⟩,⟨Z1389,(R (R Z5571 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2224,Z6496,Z2224,Z2224⟩,⟨(R Z2994 u124 124),(R (R Z7469 u44 44) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,(R Z7712 u44 44),(R u1 Z91 1)⟩,⟨Z936,(R (R (R (R Z4900 u8 8) u63 63) u72 72) u127 127),Z936,Z936⟩,⟨(R u93 Z1499 93),(R Z6028 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6708 u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R Z295 u72 72),Z3616,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1082 93),Z5073,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1763 u97 97),Z6200,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2617 113),(R (R Z6975 u44 44) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,Z3826,Z512,Z512⟩,⟨(R u93 Z1281 93),Z5315,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z6386,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7351,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4782 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1413,Z5661,Z1413,Z1413⟩,⟨(R u100 Z2277 100),(R Z6542 u44 44),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u60 Z3054 60),(R Z7494 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,Z7761,(R u65 Z129 65)⟩,⟨(R Z983 u81 81),Z4933,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u93 Z1531 93),Z6078,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z6786 u44 44) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3675,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1127,Z5136,Z1127,Z1127⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6252,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2713 113),(R Z7080 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z544,Z3864,Z544,Z544⟩,⟨Z1335,Z5358,Z1335,Z1335⟩,⟨Z2153,Z6428,Z2153,Z2153⟩,⟨(R u104 Z2874 104),(R Z7396 u64 64),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4801 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1429 60),Z5845,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2312 45),Z6578,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3180 u64 64),(R Z7547 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3315 u124 124) u127 127),(R (R Z7617 u44 44) u64 64),(R u65 Z25 65)⟩,⟨Z780,(R (R Z4836 u8 8) u72 72),Z780,Z780⟩,⟨(R Z1464 u124 124),Z5966,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2333 45),(R Z6648 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3533,(R (R Z7832 u44 44) u64 64),(R u1 Z206 1)⟩,⟨Z1004,Z4980,Z1004,Z1004⟩,⟨Z1606,Z6132,Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R (R Z6822 u44 44) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z475,Z3733,Z475,Z475⟩,⟨Z1190,(R (R Z5207 u63 63) u127 127),Z1190,Z1190⟩,⟨Z1931,(R Z6298 u80 80),Z1931,Z1931⟩,⟨Z2770,(R (R Z7190 u80 80) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z567,(R (R Z4744 u8 8) u72 72),Z567,Z567⟩,⟨Z1359,Z5474,Z1359,Z1359⟩,⟨Z2188,(R Z6472 u88 88),Z2188,Z2188⟩,⟨(R u60 Z2961 60),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R (R Z7671 u44 44) u88 88),(R u65 Z64 65)⟩,⟨Z920,(R (R Z4872 u8 8) u72 72),Z920,Z920⟩,⟨(R u93 Z1487 93),(R Z6004 u44 44),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),Z6682,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3575,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1036 u88 88),Z5045,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6172,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R Z6873 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z500,Z3774,Z500,Z500⟩,⟨Z1216,Z5278,Z1216,Z1216⟩,⟨(R u39 Z1989 39),(R Z6354 u88 88),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2790 39),Z7288,(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨Z600,(R (R Z4766 u8 8) u72 72),Z600,Z600⟩,⟨Z1394,Z5601,Z1394,Z1394⟩,⟨Z2235,(R Z6508 u44 44),Z2235,Z2235⟩,⟨Z2999,(R (R (R Z7473 u44 44) u64 64) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3427,(R Z7716 u44 44),(R u1 Z101 1)⟩,⟨(R Z958 u17 17),Z4906,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u29 Z1503 29),(R Z6042 u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6753,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R Z299 u72 72),Z3620,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1099,Z5077,Z1099,Z1099⟩,⟨(R u100 Z1799 100),Z6212,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u60 Z2637 60),(R Z7016 u44 44),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z525,Z3831,Z525,Z525⟩,⟨(R u93 Z1293 93),Z5325,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2095 45),(R Z6398 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2844,(R Z7377 u44 44),Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4786 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1417 60),(R (R Z5701 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u100 Z2286 100),Z6550,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7500 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3488,(R (R Z7781 u44 44) u64 64),(R Z162 u8 8)⟩,⟨(R Z988 u81 81),Z4940,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1535 93),Z6086,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z6793,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3682,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1143 u88 88),Z5146,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u100 Z1859 100),Z6260,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2731,(R (R Z7117 u64 64) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z548,Z3874,Z548,Z548⟩,⟨Z1342,Z5388,Z1342,Z1342⟩,⟨(R Z2159 u44 44),Z6436,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u104 Z2883 104),(R (R Z7404 u44 44) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z722,(R (R Z4808 u8 8) u72 72),Z722,Z722⟩,⟨(R u60 Z1433 60),(R (R Z5852 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2316 109),Z6586,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,(R Z7556 u64 64),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3319,Z7627,(R u1 Z36 1)⟩,⟨Z787,(R (R Z4842 u8 8) u72 72),Z787,Z787⟩,⟨(R u29 Z1470 29),Z5976,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z6658,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3540,(R Z7841 u64 64),(R u65 Z227 65)⟩,⟨Z1008,Z5008,Z1008,Z1008⟩,⟨(R Z1628 u64 64),(R Z6144 u44 44),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2555 113),(R Z6832 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z483,Z3739,Z483,Z483⟩,⟨(R Z1196 u88 88),Z5218,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1946 u40 40),(R Z6314 u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2776,(R Z7200 u80 80),Z2776,Z2776⟩⟩,⟨⟨Z573,(R (R (R (R Z4750 u8 8) u63 63) u72 72) u127 127),Z573,Z573⟩,⟨Z1369,Z5492,Z1369,Z1369⟩,⟨Z2207,(R Z6480 u88 88),Z2207,Z2207⟩,⟨Z2978,(R (R Z7443 u64 64) u80 80),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R Z7680 u88 88),(R u65 Z68 65)⟩,⟨Z926,(R (R Z4885 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1491 93),Z6012,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6688 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z281,Z3585,Z281,Z281⟩,⟨(R Z1040 u88 88),(R (R Z5056 u63 63) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1734 u33 33) u36 36),Z6184,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R u113 Z2603 113),(R Z6905 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z504,Z3799,Z504,Z504⟩,⟨(R Z1224 u8 8),(R (R Z5297 u63 63) u127 127),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u39 Z1996 39),Z6366,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2803 39),(R (R Z7300 u44 44) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z611,(R (R Z4770 u8 8) u72 72),Z611,Z611⟩,⟨Z1402,(R (R Z5624 u63 63) u127 127),Z1402,Z1402⟩,⟨Z2239,Z6516,Z2239,Z2239⟩,⟨Z3041,(R (R Z7482 u64 64) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R Z7722 u64 64),(R u65 Z115 65)⟩,⟨Z967,Z4917,Z967,Z967⟩,⟨(R u29 Z1507 29),(R Z6054 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 Z2466 104),Z6768,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u39 Z318 39),Z3637,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1111,Z5090,Z1111,Z1111⟩,⟨(R u100 Z1846 100),Z6228,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2664 100),Z7029,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z533,Z3852,Z533,Z533⟩,⟨Z1321,(R (R Z5339 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z6408,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7381 u44 44),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z682,(R (R Z4792 u8 8) u72 72),Z682,Z682⟩,⟨Z1421,(R (R Z5724 u63 63) u127 127),Z1421,Z1421⟩,⟨(R u45 Z2299 45),Z6558,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7509 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3496,(R Z7820 u44 44),(R (R Z166 u8 8) u36 36)⟩,⟨Z992,Z4950,Z992,Z992⟩,⟨(R u29 Z1555 29),Z6094,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z6800,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),Z3699,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1147 u88 88),(R (R Z5164 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u100 Z1864 100),Z6274,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2743,(R Z7155 u44 44),Z2743,Z2743⟩⟩,⟨⟨Z555,Z3878,Z555,Z555⟩,⟨Z1346,Z5413,Z1346,Z1346⟩,⟨Z2174,Z6444,Z2174,Z2174⟩,⟨(R u113 Z2921 113),(R (R Z7411 u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z746,(R (R Z4813 u8 8) u72 72),Z746,Z746⟩,⟨Z1442,Z5883,Z1442,Z1442⟩,⟨(R u109 Z2320 109),Z6594,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,(R Z7572 u88 88),Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3304,Z7582,(R u1 Z8 1)⟩,⟨Z768,(R (R Z4822 u8 8) u72 72),Z768,Z768⟩,⟨Z1451,Z5942,Z1451,Z1451⟩,⟨(R u109 Z2325 109),(R Z6634 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z181,Z3505,(R Z7825 u44 44),Z181⟩,⟨Z997,Z4960,Z997,Z997⟩,⟨(R u93 Z1580 93),Z6114,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),Z6807,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z462,Z3715,Z462,Z462⟩,⟨Z1158,Z5188,Z1158,Z1158⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6287,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2751,Z7168,Z2751,Z2751⟩⟩,⟨⟨Z560,(R (R Z4735 u8 8) u72 72),Z560,Z560⟩,⟨Z1351,Z5434,Z1351,Z1351⟩,⟨Z2180,(R Z6454 u88 88),Z2180,Z2180⟩,⟨(R u113 Z2939 113),(R Z7421 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R Z7637 u88 88),(R u1 Z41 1)⟩,⟨(R Z798 u8 8),(R (R Z4852 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u29 Z1475 29),Z5986,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),Z6668,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z247,Z3547,(R Z7847 u64 64),Z247⟩,⟨Z1019,Z5025,Z1019,Z1019⟩,⟨Z1639,Z6155,Z1639,Z1639⟩,⟨Z2575,(R Z6849 u44 44),Z2575,Z2575⟩⟩,⟨⟨Z491,Z3761,Z491,Z491⟩,⟨Z1203,Z5247,Z1203,Z1203⟩,⟨(R u104 Z1954 104),(R Z6328 u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2781,(R Z7241 u44 44),Z2781,Z2781⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4755 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1384,(R (R Z5520 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2219,(R (R Z6490 u64 64) u88 88),Z2219,Z2219⟩,⟨Z2991,(R Z7459 u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R (R Z7686 u64 64) u88 88),Z88⟩,⟨(R Z932 u81 81),(R (R Z4896 u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1496 93),Z6022,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R Z6698 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z292,Z3613,Z292,Z292⟩,⟨(R u93 Z1070 93),Z5069,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1753 100),Z6194,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2614 113),(R Z6941 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z509,Z3813,Z509,Z509⟩,⟨(R u29 Z1260 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6380,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R Z2835 u127 127),(R Z7341 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4777 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1410,(R (R Z5649 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2272,(R Z6532 u64 64),Z2272,Z2272⟩,⟨(R Z3049 u124 124),(R (R Z7488 u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R Z7748 u44 44),(R u65 Z126 65)⟩,⟨Z979,Z4926,Z979,Z979⟩,⟨(R u93 Z1528 93),Z6068,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u104 Z2478 104),(R Z6780 u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R Z347 u72 72),Z3649,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1119,(R (R Z5114 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6244,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2682 49),(R Z7071 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z541,Z3861,Z541,Z541⟩,⟨Z1329,Z5350,Z1329,Z1329⟩,⟨Z2136,(R Z6422 u44 44),Z2136,Z2136⟩,⟨(R u104 Z2869 104),(R Z7391 u64 64),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z695,(R (R (R (R Z4798 u8 8) u63 63) u72 72) u127 127),Z695,Z695⟩,⟨(R u60 Z1426 60),(R (R Z5752 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2304 45),(R Z6568 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7521 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3311 u124 124) u127 127),Z7599,(R u65 Z20 65)⟩,⟨(R Z774 u80 80),(R (R Z4827 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1461 u124 124),Z5958,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2330 45),(R Z6642 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3528,(R (R Z7829 u44 44) u64 64),(R Z188 u72 72)⟩,⟨Z1001,Z4968,Z1001,Z1001⟩,⟨(R u93 Z1591 93),Z6126,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),Z6816,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z471,Z3721,Z471,Z471⟩,⟨Z1172,Z5196,Z1172,Z1172⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6291 u64 64),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2764,Z7177,Z2764,Z2764⟩⟩,⟨⟨Z564,(R (R Z4739 u8 8) u72 72),Z564,Z564⟩,⟨Z1356,Z5443,Z1356,Z1356⟩,⟨Z2185,(R (R Z6466 u44 44) u88 88),Z2185,Z2185⟩,⟨(R u60 Z2950 60),(R (R Z7429 u80 80) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R (R Z7668 u44 44) u88 88),(R u1 Z45 1)⟩,⟨Z901,(R (R Z4857 u8 8) u72 72),Z901,Z901⟩,⟨(R u93 Z1484 93),Z5994,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z6676,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z264,Z3570,(R Z7852 u64 64),Z264⟩,⟨Z1030,Z5040,Z1030,Z1030⟩,⟨(R Z1655 u80 80),(R Z6166 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2579 49),(R Z6867 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z497,Z3765,Z497,Z497⟩,⟨Z1210,Z5264,Z1210,Z1210⟩,⟨(R u104 Z1966 104),(R (R Z6348 u64 64) u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2785,(R Z7275 u44 44),Z2785,Z2785⟩⟩,⟨⟨Z594,(R (R Z4762 u8 8) u72 72),Z594,Z594⟩,⟨Z1390,(R (R Z5576 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2225,Z6498,Z2225,Z2225⟩,⟨(R Z2995 u124 124),(R (R Z7470 u44 44) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3413,(R Z7713 u44 44),(R u1 Z92 1)⟩,⟨Z941,(R (R (R (R Z4903 u8 8) u63 63) u72 72) u127 127),Z941,Z941⟩,⟨Z1500,Z6030,Z1500,Z1500⟩,⟨Z2435,(R Z6710 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R Z296 u72 72),Z3617,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1083 93),Z5074,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,(R Z6206 u44 44),Z1765,Z1765⟩,⟨Z2626,(R Z6976 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z518,Z3828,Z518,Z518⟩,⟨(R u93 Z1286 93),Z5316,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z6390,Z2083,Z2083⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7352 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z4783 u8 8) u63 63) u72 72) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1414,(R (R Z5662 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u100 Z2279 100),(R Z6544 u44 44),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u60 Z3056 60),Z7495,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,(R Z7776 u44 44),(R u65 Z130 65)⟩,⟨(R Z984 u81 81),Z4935,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u93 Z1532 93),Z6080,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),(R Z6787 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3677,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1138,(R (R Z5137 u63 63) u127 127),Z1138,Z1138⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6254,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2714 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z545,Z3866,Z545,Z545⟩,⟨Z1336,Z5359,Z1336,Z1336⟩,⟨Z2154,Z6430,Z2154,Z2154⟩,⟨Z2877,(R Z7398 u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4802 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1430,(R (R Z5846 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u109 Z2313 109),Z6580,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3181 u64 64),(R Z7550 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3316 u124 124),Z7620,(R u65 Z28 65)⟩,⟨Z781,(R (R (R (R Z4837 u8 8) u63 63) u72 72) u127 127),Z781,Z781⟩,⟨(R Z1465 u124 124),Z5968,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2334 45),(R (R Z6652 u44 44) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z218,Z3534,Z7835,Z218⟩,⟨Z1005,Z4991,Z1005,Z1005⟩,⟨Z1620,Z6134,Z1620,Z1620⟩,⟨(R u113 Z2552 113),(R Z6823 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z476,Z3735,Z476,Z476⟩,⟨Z1191,Z5211,Z1191,Z1191⟩,⟨Z1934,(R Z6300 u80 80),Z1934,Z1934⟩,⟨Z2773,(R Z7191 u80 80),Z2773,Z2773⟩⟩,⟨⟨Z568,(R (R Z4746 u8 8) u72 72),Z568,Z568⟩,⟨Z1360,Z5475,Z1360,Z1360⟩,⟨Z2189,(R Z6474 u88 88),Z2189,Z2189⟩,⟨(R u60 Z2962 60),(R (R Z7437 u44 44) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u65 Z65 65)⟩,⟨Z921,(R (R Z4874 u8 8) u72 72),Z921,Z921⟩,⟨(R u93 Z1488 93),Z6006,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2381,Z6683,Z2381,Z2381⟩⟩,⟨⟨(R Z269 u8 8),Z3577,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1037 u88 88),(R (R Z5046 u63 63) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1712,(R Z6174 u80 80),Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6876,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z501,Z3793,Z501,Z501⟩,⟨Z1219,Z5283,Z1219,Z1219⟩,⟨(R u39 Z1990 39),(R Z6356 u88 88),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2791,(R Z7291 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z601,(R (R (R (R Z4767 u8 8) u63 63) u72 72) u127 127),Z601,Z601⟩,⟨Z1395,Z5606,Z1395,Z1395⟩,⟨Z2236,Z6510,Z2236,Z2236⟩,⟨(R u60 Z3007 60),(R Z7477 u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3434,(R (R Z7717 u44 44) u64 64),(R u1 Z102 1)⟩,⟨(R Z959 u17 17),Z4910,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1504 29),Z6046,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6757 u44 44),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩⟩,⟨⟨Z300,Z3632,Z300,Z300⟩,⟨Z1105,Z5081,Z1105,Z1105⟩,⟨(R u100 Z1800 100),Z6218,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u60 Z2639 60),(R Z7017 u44 44),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z528,Z3842,Z528,Z528⟩,⟨(R u93 Z1299 93),(R (R Z5326 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2107 u33 33),(R Z6402 u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2847,(R Z7378 u44 44),Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4787 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1418,(R (R Z5704 u63 63) u127 127),Z1418,Z1418⟩,⟨(R Z2291 u124 124),Z6552,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7501 u88 88),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3489,Z7789,(R (R Z163 u8 8) u36 36)⟩,⟨Z989,Z4941,Z989,Z989⟩,⟨(R u93 Z1536 93),Z6088,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),(R Z6794 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1144 u88 88),(R (R Z5147 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z6268 u44 44),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2734,(R Z7121 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z550,Z3875,Z550,Z550⟩,⟨Z1343,Z5401,Z1343,Z1343⟩,⟨Z2166,Z6438,Z2166,Z2166⟩,⟨(R Z2888 u88 88),(R Z7405 u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z724,(R (R Z4809 u8 8) u72 72),Z724,Z724⟩,⟨Z1434,(R (R Z5868 u63 63) u127 127),Z1434,Z1434⟩,⟨(R u109 Z2317 109),Z6588,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3197,Z7559,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3320,Z7628,(R u1 Z37 1)⟩,⟨Z789,(R (R Z4844 u8 8) u72 72),Z789,Z789⟩,⟨(R u29 Z1471 29),Z5978,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2338 45),Z6660,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3542,(R Z7842 u64 64),(R u65 Z232 65)⟩,⟨Z1009,Z5010,Z1009,Z1009⟩,⟨(R Z1629 u64 64),Z6146,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2556 113),Z6833,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z484,Z3756,Z484,Z484⟩,⟨(R Z1197 u88 88),Z5220,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1947 u40 40),(R Z6316 u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2777,(R (R Z7201 u64 64) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z576,(R (R Z4751 u8 8) u72 72),Z576,Z576⟩,⟨Z1374,(R (R Z5493 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2209,(R Z6482 u88 88),Z2209,Z2209⟩,⟨Z2979,(R (R Z7446 u44 44) u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3363,(R (R Z7681 u64 64) u88 88),(R u65 Z69 65)⟩,⟨Z927,(R (R Z4887 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1492 93),Z6014,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),Z6690,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z282,Z3589,Z282,Z282⟩,⟨(R Z1041 u88 88),Z5057,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1735 u33 33) u36 36),(R Z6186 u88 88),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R u113 Z2604 113),(R Z6931 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z505,Z3800,Z505,Z505⟩,⟨(R Z1226 u8 8),(R (R Z5302 u63 63) u127 127),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R u39 Z1998 39) u40 40),Z6368,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u39 Z2806 39),(R (R Z7306 u64 64) u80 80),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4771 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1406,Z5633,Z1406,Z1406⟩,⟨Z2240,Z6518,Z2240,Z2240⟩,⟨Z3045,(R Z7484 u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,Z7725,(R u65 Z116 65)⟩,⟨Z968,Z4919,Z968,Z968⟩,⟨(R u29 Z1508 29),(R Z6056 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2467,(R Z6772 u44 44),Z2467,Z2467⟩⟩,⟨⟨(R u39 Z320 39),Z3639,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1114,Z5093,Z1114,Z1114⟩,⟨(R u100 Z1847 100),(R Z6232 u64 64),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2667,Z7032,Z2667,Z2667⟩⟩,⟨⟨Z534,Z3854,Z534,Z534⟩,⟨Z1322,Z5340,Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z6410,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7382 u44 44) u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z685,(R (R Z4793 u8 8) u72 72),Z685,Z685⟩,⟨(R u60 Z1422 60),Z5736,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2300 45),Z6560,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7511 u64 64) u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3498,(R Z7821 u44 44),(R (R Z167 u8 8) u36 36)⟩,⟨Z993,(R (R Z4951 u63 63) u127 127),Z993,Z993⟩,⟨(R u29 Z1556 29),Z6096,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),Z6803,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3707,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1148,Z5176,Z1148,Z1148⟩,⟨(R u100 Z1868 100),Z6276,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2746,(R Z7156 u44 44),Z2746,Z2746⟩⟩,⟨⟨Z556,Z3879,Z556,Z556⟩,⟨Z1347,(R (R Z5414 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2175,(R Z6446 u64 64),Z2175,Z2175⟩,⟨(R u113 Z2927 113),(R Z7412 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z747,(R (R Z4814 u8 8) u72 72),Z747,Z747⟩,⟨Z1444,Z5903,Z1444,Z1444⟩,⟨(R u109 Z2321 109),Z6596,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,(R Z7574 u88 88),Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3305,Z7586,(R u1 Z12 1)⟩,⟨(R Z771 u80 80),(R (R Z4824 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1453,Z5947,Z1453,Z1453⟩,⟨(R u109 Z2326 109),(R Z6636 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3506,(R (R Z7826 u44 44) u64 64),(R u100 Z182 100)⟩,⟨Z998,Z4962,Z998,Z998⟩,⟨(R u93 Z1581 93),Z6118,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),(R Z6811 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z465,Z3716,Z465,Z465⟩,⟨Z1160,(R (R Z5189 u63 63) u127 127),Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z6288,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R Z7169 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z561,(R (R Z4736 u8 8) u72 72),Z561,Z561⟩,⟨Z1353,Z5439,Z1353,Z1353⟩,⟨Z2182,(R Z6456 u88 88),Z2182,Z2182⟩,⟨Z2942,(R (R Z7422 u64 64) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,(R (R Z7645 u44 44) u88 88),(R u1 Z42 1)⟩,⟨Z883,(R (R Z4853 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1476 29),Z5988,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),(R Z6670 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z255,Z3563,(R Z7848 u64 64),Z255⟩,⟨Z1023,Z5027,Z1023,Z1023⟩,⟨Z1645,Z6156,Z1645,Z1645⟩,⟨(R u49 Z2576 49),(R Z6863 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z492,Z3762,Z492,Z492⟩,⟨Z1205,(R (R Z5257 u63 63) u127 127),Z1205,Z1205⟩,⟨Z1960,(R Z6334 u80 80),Z1960,Z1960⟩,⟨Z2782,(R Z7247 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4756 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1385,(R (R Z5531 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2222,(R (R Z6492 u64 64) u88 88),Z2222,Z2222⟩,⟨Z2992,(R (R Z7460 u64 64) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,(R Z7690 u44 44),(R u1 Z89 1)⟩,⟨(R Z933 u81 81),(R (R (R (R Z4897 u8 8) u63 63) u72 72) u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1497 93),Z6024,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),(R Z6700 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z293,Z3614,Z293,Z293⟩,⟨(R u93 Z1076 93),Z5071,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1754 100),Z6196,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2615 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z510,Z3816,Z510,Z510⟩,⟨(R u29 Z1261 29),Z5313,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 Z2070 104),Z6382,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z2836 u103 103),(R Z7346 u44 44),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4779 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1411,(R (R Z5652 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u100 Z2273 100),Z6534,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7489 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R Z7749 u44 44),(R u65 Z127 65)⟩,⟨Z980,Z4928,Z980,Z980⟩,⟨(R u93 Z1529 93),(R Z6074 u44 44),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2484 u80 80),(R (R Z6781 u80 80) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3651,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1120,Z5127,Z1120,Z1120⟩,⟨(R u100 Z1852 100),(R Z6246 u88 88),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2705,(R (R Z7075 u44 44) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z542,Z3862,Z542,Z542⟩,⟨Z1330,(R (R Z5351 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2144,(R Z6424 u44 44),Z2144,Z2144⟩,⟨Z2871,Z7393,Z2871,Z2871⟩⟩,⟨⟨Z696,(R (R Z4799 u8 8) u72 72),Z696,Z696⟩,⟨Z1427,(R (R Z5813 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u45 Z2306 45),(R Z6574 u44 44),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,(R Z7532 u44 44),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3312 u124 124) u127 127),(R Z7612 u44 44),(R u65 Z21 65)⟩,⟨Z776,(R (R Z4829 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1462 u124 124),Z5962,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2331 45),(R Z6644 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z194,Z3530,(R Z7830 u44 44),Z194⟩,⟨Z1002,(R (R Z4978 u63 63) u127 127),Z1002,Z1002⟩,⟨(R u93 Z1593 93),Z6128,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),(R Z6817 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z472,Z3722,Z472,Z472⟩,⟨Z1186,Z5197,Z1186,Z1186⟩,⟨Z1924,(R Z6292 u64 64),Z1924,Z1924⟩,⟨Z2768,(R Z7181 u44 44),Z2768,Z2768⟩⟩,⟨⟨Z565,(R (R Z4740 u8 8) u72 72),Z565,Z565⟩,⟨Z1357,(R (R Z5453 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2186,(R (R Z6468 u44 44) u88 88),Z2186,Z2186⟩,⟨(R u60 Z2958 60),(R (R Z7430 u80 80) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R (R Z7669 u44 44) u88 88),(R u65 Z62 65)⟩,⟨(R Z906 u17 17),(R (R (R (R Z4858 u8 8) u63 63) u72 72) u127 127),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1485 93),Z5996,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z6680,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z265,Z3572,Z265,Z265⟩,⟨Z1031,(R (R Z5041 u63 63) u127 127),Z1031,Z1031⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6167 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z498,Z3767,Z498,Z498⟩,⟨Z1212,Z5266,Z1212,Z1212⟩,⟨Z1969,Z6350,Z1969,Z1969⟩,⟨Z2786,(R (R Z7277 u44 44) u64 64),Z2786,Z2786⟩⟩,⟨⟨Z595,(R (R Z4763 u8 8) u72 72),Z595,Z595⟩,⟨Z1391,(R (R Z5586 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2230,Z6500,Z2230,Z2230⟩,⟨(R Z2996 u124 124),(R (R Z7471 u44 44) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,(R Z7714 u44 44),(R u1 Z99 1)⟩,⟨Z954,Z4904,Z954,Z954⟩,⟨(R u29 Z1501 29),Z6034,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6712 u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R Z297 u72 72),Z3618,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1088 93),Z5075,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1783 39),(R Z6208 u44 44),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2628,(R Z6980 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z519,Z3829,Z519,Z519⟩,⟨(R u93 Z1287 93),Z5318,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z6394,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R Z7361 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4784 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1415,(R (R Z5692 u63 63) u127 127),Z1415,Z1415⟩,⟨Z2281,Z6546,Z2281,Z2281⟩,⟨(R u60 Z3061 60),Z7498,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z139,Z3467,(R Z7777 u44 44),Z139⟩,⟨(R Z985 u81 81),(R (R Z4936 u63 63) u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u93 Z1533 93),Z6082,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R Z6791 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3679,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1140,Z5141,Z1140,Z1140⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6256,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2719 113),(R Z7094 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z546,Z3868,Z546,Z546⟩,⟨Z1337,(R (R Z5362 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2156,Z6432,Z2156,Z2156⟩,⟨(R u104 Z2878 104),(R (R Z7399 u80 80) u88 88),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4804 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1431 60),Z5848,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2314 109),Z6582,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3182 u64 64),(R (R Z7551 u44 44) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3317,(R Z7622 u64 64),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z783,(R (R Z4838 u8 8) u72 72),Z783,Z783⟩,⟨(R u29 Z1468 29),(R Z5970 u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),Z6654,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3536,(R Z7836 u64 64),(R u65 Z221 65)⟩,⟨Z1006,(R (R Z5001 u63 63) u127 127),Z1006,Z1006⟩,⟨Z1623,Z6136,Z1623,Z1623⟩,⟨(R u113 Z2553 113),(R Z6826 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z478,Z3737,Z478,Z478⟩,⟨Z1193,Z5213,Z1193,Z1193⟩,⟨Z1943,(R (R Z6302 u80 80) u88 88),Z1943,Z1943⟩,⟨Z2774,(R (R Z7195 u44 44) u80 80),Z2774,Z2774⟩⟩,⟨⟨Z570,(R (R Z4747 u8 8) u72 72),Z570,Z570⟩,⟨Z1363,Z5479,Z1363,Z1363⟩,⟨Z2203,(R Z6476 u88 88),Z2203,Z2203⟩,⟨Z2965,(R Z7438 u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3355,(R Z7675 u88 88),(R u65 Z66 65)⟩,⟨Z922,(R (R (R (R Z4875 u8 8) u63 63) u72 72) u127 127),Z922,Z922⟩,⟨(R u93 Z1489 93),Z6008,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z6684,Z2382,Z2382⟩⟩,⟨⟨(R Z270 u8 8),Z3578,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1038 u88 88),Z5052,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1729,Z6178,Z1729,Z1729⟩,⟨(R u49 Z2591 49),Z6878,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z502,Z3794,Z502,Z502⟩,⟨(R Z1222 u8 8),(R (R Z5284 u63 63) u127 127),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u39 Z1994 39),Z6358,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u39 Z2793 39),(R (R Z7295 u80 80) u88 88),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z605,(R (R Z4768 u8 8) u72 72),Z605,Z605⟩,⟨Z1396,Z5621,Z1396,Z1396⟩,⟨Z2237,Z6512,Z2237,Z2237⟩,⟨(R u60 Z3009 60),(R (R Z7478 u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3437,Z7719,(R u1 Z103 1)⟩,⟨(R Z960 u17 17),Z4912,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1505 29),Z6048,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R Z6763 u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z314,Z3633,Z314,Z314⟩,⟨Z1107,Z5086,Z1107,Z1107⟩,⟨(R (R Z1817 u97 97) u103 103),Z6220,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u60 Z2646 60),(R (R Z7021 u44 44) u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z530,Z3843,Z530,Z530⟩,⟨(R Z1304 u81 81),Z5327,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2110 109),(R Z6404 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2853,(R Z7379 u44 44),Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4788 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1419,(R (R Z5707 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u45 Z2297 45),Z6554,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7505 u44 44) u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3491,(R Z7818 u44 44),(R (R Z164 u8 8) u36 36)⟩,⟨Z990,Z4945,Z990,Z990⟩,⟨Z1553,Z6090,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6795,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3686,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1145 u88 88),Z5158,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6270,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2737,Z7125,Z2737,Z2737⟩⟩,⟨⟨Z551,Z3876,Z551,Z551⟩,⟨Z1344,(R (R Z5402 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2171,Z6440,Z2171,Z2171⟩,⟨Z2893,(R Z7406 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z729,(R (R Z4811 u8 8) u72 72),Z729,Z729⟩,⟨Z1440,(R (R Z5871 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z6590,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3198,(R Z7567 u88 88),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3323,(R Z7629 u64 64),(R u1 Z38 1)⟩,⟨Z790,(R (R Z4847 u8 8) u72 72),Z790,Z790⟩,⟨(R u29 Z1472 29),Z5980,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2339 45),Z6662,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3543,Z7844,(R u65 Z233 65)⟩,⟨Z1015,(R (R Z5011 u63 63) u127 127),Z1015,Z1015⟩,⟨(R Z1630 u64 64),Z6148,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2557 113),Z6835,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z486,Z3758,Z486,Z486⟩,⟨(R Z1198 u88 88),(R (R Z5221 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1948 u40 40),(R (R Z6322 u44 44) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2778,(R Z7203 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z577,(R (R Z4752 u8 8) u72 72),Z577,Z577⟩,⟨Z1380,(R (R Z5498 u63 63) u127 127),Z1380,Z1380⟩,⟨(R Z2212 u44 44),(R Z6484 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2982,(R Z7451 u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3370,(R Z7682 u88 88),(R u65 Z70 65)⟩,⟨Z928,(R (R (R (R Z4888 u8 8) u63 63) u72 72) u127 127),Z928,Z928⟩,⟨(R u93 Z1493 93),Z6016,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6692,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z283,Z3591,Z283,Z283⟩,⟨(R u29 Z1044 29),Z5058,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6188 u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2605 113),(R Z6932 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z506,Z3801,Z506,Z506⟩,⟨(R Z1227 u8 8),(R (R Z5306 u63 63) u127 127),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z6374 u44 44),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2817,(R Z7313 u44 44),Z2817,Z2817⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4772 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1407,(R (R Z5642 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2241,Z6520,Z2241,Z2241⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7485 u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,Z7728,(R u65 Z117 65)⟩,⟨Z969,(R (R Z4920 u63 63) u127 127),Z969,Z969⟩,⟨(R u29 Z1509 29),Z6058,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 Z2469 104),Z6775,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R Z321 u8 8),Z3641,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1116,Z5095,Z1116,Z1116⟩,⟨(R u100 Z1848 100),(R Z6234 u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2670 100),(R Z7067 u64 64),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z536,Z3858,Z536,Z536⟩,⟨Z1323,Z5341,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6412,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7386,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z686,(R (R Z4794 u8 8) u72 72),Z686,Z686⟩,⟨(R u60 Z1423 60),(R (R Z5737 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2301 45),Z6562,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7515 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z175,Z3500,(R (R Z7822 u44 44) u64 64),Z175⟩,⟨Z994,Z4955,Z994,Z994⟩,⟨(R u29 Z1564 29),Z6102,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z6804,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z3708,Z455,Z455⟩,⟨Z1154,(R (R Z5177 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1871,Z6278,Z1871,Z1871⟩,⟨Z2748,(R (R Z7157 u44 44) u64 64),Z2748,Z2748⟩⟩,⟨⟨Z557,Z3881,Z557,Z557⟩,⟨Z1348,(R (R Z5417 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2176,(R Z6448 u64 64),Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R (R Z7416 u44 44) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z748,(R (R Z4815 u8 8) u72 72),Z748,Z748⟩,⟨Z1445,Z5915,Z1445,Z1445⟩,⟨(R u109 Z2322 109),(R Z6600 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,(R Z7575 u88 88),Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3306,(R Z7587 u64 64),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z772 u80 80),(R (R (R (R Z4825 u8 8) u63 63) u72 72) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1456,Z5954,Z1456,Z1456⟩,⟨(R u109 Z2328 109),(R Z6638 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u100 Z183 100),Z3512,(R Z7827 u44 44),(R u100 Z183 100)⟩,⟨Z999,Z4964,Z999,Z999⟩,⟨(R u93 Z1582 93),Z6120,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),Z6812,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z466,Z3718,Z466,Z466⟩,⟨Z1165,(R (R Z5192 u63 63) u127 127),Z1165,Z1165⟩,⟨(R u109 Z1906 109),(R Z6289 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2755,Z7170,Z2755,Z2755⟩⟩,⟨⟨Z562,(R (R Z4737 u8 8) u72 72),Z562,Z562⟩,⟨Z1354,Z5441,Z1354,Z1354⟩,⟨Z2183,(R Z6458 u88 88),Z2183,Z2183⟩,⟨Z2946,(R (R (R Z7427 u44 44) u80 80) u88 88),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,(R (R Z7653 u44 44) u88 88),(R u1 Z43 1)⟩,⟨Z894,(R (R Z4854 u8 8) u72 72),Z894,Z894⟩,⟨(R u29 Z1477 29),Z5990,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),(R Z6672 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z256,Z3564,Z7849,Z256⟩,⟨Z1024,(R (R Z5028 u63 63) u127 127),Z1024,Z1024⟩,⟨(R (R Z1653 u80 80) u88 88),Z6162,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z6864 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z495,Z3763,Z495,Z495⟩,⟨Z1206,Z5259,Z1206,Z1206⟩,⟨(R u104 Z1962 104),(R Z6340 u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2783,(R Z7272 u44 44),Z2783,Z2783⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4757 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1388,(R (R Z5541 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2223,Z6494,Z2223,Z2223⟩,⟨(R Z2993 u124 124),(R (R Z7468 u44 44) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3385,(R Z7698 u44 44),(R u1 Z90 1)⟩,⟨(R Z934 u81 81),(R (R Z4899 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1498 93),(R Z6026 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),Z6704,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3615,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1077 93),(R (R Z5072 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,Z6198,Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R Z6952 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z511,Z3823,Z511,Z511⟩,⟨(R u29 Z1267 29),Z5314,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6384,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7349,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z618,(R (R Z4780 u8 8) u72 72),Z618,Z618⟩,⟨Z1412,Z5656,Z1412,Z1412⟩,⟨Z2275,Z6536,Z2275,Z2275⟩,⟨(R Z3051 u127 127),Z7490,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R (R Z7753 u44 44) u64 64),(R u65 Z128 65)⟩,⟨Z981,Z4931,Z981,Z981⟩,⟨(R u93 Z1530 93),(R Z6076 u44 44),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),(R Z6782 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3672,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1121,Z5131,Z1121,Z1121⟩,⟨(R u100 Z1853 100),(R Z6248 u88 88),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2708 113),(R Z7078 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z543,Z3863,Z543,Z543⟩,⟨Z1333,Z5352,Z1333,Z1333⟩,⟨Z2145,Z6426,Z2145,Z2145⟩,⟨(R u104 Z2872 104),(R Z7394 u64 64),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z715,(R (R Z4800 u8 8) u72 72),Z715,Z715⟩,⟨(R u60 Z1428 60),(R (R Z5816 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2307 45),(R Z6576 u44 44),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3179 u64 64),(R Z7546 u44 44),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3313 u124 124) u127 127),(R Z7613 u44 44),(R u65 Z24 65)⟩,⟨Z778,(R (R Z4831 u8 8) u72 72),Z778,Z778⟩,⟨(R Z1463 u124 124),Z5964,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2332 45),(R Z6646 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3531,(R (R Z7831 u44 44) u64 64),(R u1 Z195 1)⟩,⟨Z1003,Z4979,Z1003,Z1003⟩,⟨(R Z1604 u127 127),Z6130,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2550 113),(R Z6818 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z473,Z3724,Z473,Z473⟩,⟨Z1187,Z5203,Z1187,Z1187⟩,⟨Z1930,(R Z6294 u80 80),Z1930,Z1930⟩,⟨Z2769,(R Z7187 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z566,(R (R Z4742 u8 8) u72 72),Z566,Z566⟩,⟨Z1358,(R (R Z5463 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2187,(R Z6470 u88 88),Z2187,Z2187⟩,⟨(R u60 Z2959 60),(R (R Z7432 u80 80) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R (R Z7670 u44 44) u88 88),(R u65 Z63 65)⟩,⟨(R Z907 u17 17),(R (R Z4869 u8 8) u72 72),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1486 93),(R Z6002 u44 44),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),Z6681,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z267,Z3574,Z267,Z267⟩,⟨Z1035,Z5043,Z1035,Z1035⟩,⟨(R (R Z1657 u80 80) u88 88),Z6170,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z6871,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z499,Z3773,Z499,Z499⟩,⟨Z1214,(R (R Z5267 u63 63) u127 127),Z1214,Z1214⟩,⟨Z1975,Z6352,Z1975,Z1975⟩,⟨Z2787,Z7285,Z2787,Z2787⟩⟩,⟨⟨Z599,(R (R Z4764 u8 8) u72 72),Z599,Z599⟩,⟨Z1393,Z5587,Z1393,Z1393⟩,⟨Z2231,(R Z6506 u44 44),Z2231,Z2231⟩,⟨(R Z2998 u124 124),(R (R Z7472 u44 44) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3422,(R Z7715 u44 44),(R u1 Z100 1)⟩,⟨(R Z957 u17 17),Z4905,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1502 29),Z6038,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2457 u40 40) u44 44),Z6748,(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩⟩,⟨⟨Z298,Z3619,Z298,Z298⟩,⟨Z1095,Z5076,Z1095,Z1095⟩,⟨(R (R Z1789 u33 33) u36 36),Z6210,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u60 Z2633 60),(R Z6985 u44 44),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z522,Z3830,Z522,Z522⟩,⟨(R u93 Z1292 93),Z5323,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2089 45),Z6396,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2841,(R Z7369 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4785 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1416,(R (R Z5697 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u100 Z2283 100),Z6548,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u60 Z3067 60),Z7499,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z141,Z3471,(R Z7779 u44 44),Z141⟩,⟨(R Z986 u81 81),Z4939,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u93 Z1534 93),Z6084,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z406,Z3680,Z406,Z406⟩,⟨(R Z1142 u88 88),Z5142,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u100 Z1858 100),Z6258,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2726 113),(R Z7106 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z547,Z3873,Z547,Z547⟩,⟨Z1341,(R (R Z5372 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2157 u44 44),Z6434,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u104 Z2880 104),(R Z7400 u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4806 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1432 60),(R (R Z5849 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2315 109),Z6584,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,Z7554,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3318,Z7625,Z35⟩,⟨Z784,(R (R Z4840 u8 8) u72 72),Z784,Z784⟩,⟨(R u29 Z1469 29),Z5974,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2336 45),Z6656,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3538,(R Z7839 u64 64),(R u65 Z226 65)⟩,⟨Z1007,Z5005,Z1007,Z1007⟩,⟨Z1627,(R Z6142 u44 44),Z1627,Z1627⟩,⟨(R u113 Z2554 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z480,Z3738,Z480,Z480⟩,⟨(R Z1195 u88 88),Z5215,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1945 u40 40),(R (R Z6304 u80 80) u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2775,(R Z7199 u80 80),Z2775,Z2775⟩⟩,⟨⟨Z571,(R (R Z4749 u8 8) u72 72),Z571,Z571⟩,⟨Z1368,(R (R Z5480 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2204,(R Z6478 u88 88),Z2204,Z2204⟩,⟨Z2971,(R Z7442 u80 80),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,(R (R Z7677 u64 64) u88 88),(R u65 Z67 65)⟩,⟨Z923,(R (R Z4884 u8 8) u72 72),Z923,Z923⟩,⟨(R u93 Z1490 93),Z6010,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R Z6686 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3579,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1039,(R (R Z5053 u63 63) u127 127),Z1039,Z1039⟩,⟨(R (R Z1733 u33 33) u36 36),Z6182,(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,⟨(R u113 Z2602 113),Z6879,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z503,Z3795,Z503,Z503⟩,⟨Z1223,Z5296,Z1223,Z1223⟩,⟨(R u39 Z1995 39),Z6362,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u39 Z2797 39),(R Z7296 u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z607,(R (R Z4769 u8 8) u72 72),Z607,Z607⟩,⟨Z1401,Z5623,Z1401,Z1401⟩,⟨Z2238,Z6514,Z2238,Z2238⟩,⟨(R Z3025 u63 63),(R Z7481 u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3439,Z7720,(R u1 Z104 1)⟩,⟨(R Z962 u17 17),Z4915,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1506 29),Z6050,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R Z6764 u80 80),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R u39 Z315 39),Z3635,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1108,(R (R Z5087 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6222,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2651 u36 36),Z7022,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z531,Z3847,Z531,Z531⟩,⟨Z1307,Z5333,Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6406,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7380 u44 44),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z671,(R (R Z4790 u8 8) u72 72),Z671,Z671⟩,⟨(R u60 Z1420 60),Z5718,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2298 45),Z6556,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3105,(R Z7506 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3495,(R Z7819 u44 44),(R Z165 u36 36)⟩,⟨Z991,Z4947,Z991,Z991⟩,⟨(R u29 Z1554 29),Z6092,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6799 u44 44),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3688,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1146,Z5163,Z1146,Z1146⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6272,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2742,(R Z7154 u44 44),Z2742,Z2742⟩⟩,⟨⟨Z554,Z3877,Z554,Z554⟩,⟨Z1345,(R (R Z5407 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2172,Z6442,Z2172,Z2172⟩,⟨(R u49 Z2907 49),(R (R Z7410 u64 64) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z745,(R (R (R (R Z4812 u8 8) u63 63) u72 72) u127 127),Z745,Z745⟩,⟨Z1441,Z5879,Z1441,Z1441⟩,⟨(R u109 Z2319 109),Z6592,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3199,(R (R Z7571 u44 44) u88 88),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3324,(R Z7631 u64 64),(R u1 Z39 1)⟩,⟨Z793,(R (R (R (R Z4848 u8 8) u63 63) u72 72) u127 127),Z793,Z793⟩,⟨(R u29 Z1473 29),(R Z5982 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),Z6664,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3545,(R Z7845 u64 64),(R u65 Z239 65)⟩,⟨Z1017,Z5022,Z1017,Z1017⟩,⟨(R Z1631 u64 64),Z6150,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2558 113),Z6837,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z488,Z3759,Z488,Z488⟩,⟨(R Z1199 u88 88),Z5230,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1950 u40 40),(R (R Z6324 u44 44) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2779,(R Z7232 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z579,(R (R Z4753 u8 8) u72 72),Z579,Z579⟩,⟨Z1381,Z5504,Z1381,Z1381⟩,⟨(R Z2213 u44 44),(R Z6486 u88 88),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2989,(R (R Z7452 u64 64) u80 80),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R Z7683 u88 88),(R u65 Z71 65)⟩,⟨(R Z930 u81 81),(R (R (R (R Z4893 u8 8) u63 63) u72 72) u127 127),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1494 93),Z6018,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),Z6694,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z290,Z3595,Z290,Z290⟩,⟨(R u29 Z1056 29),Z5062,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1737 u33 33),Z6190,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2612 113),(R (R Z6934 u80 80) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z507,Z3803,Z507,Z507⟩,⟨Z1254,Z5308,Z1254,Z1254⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z6376 u44 44),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2820,(R Z7319 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4773 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1408,Z5645,Z1408,Z1408⟩,⟨Z2269,Z6524,Z2269,Z2269⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7486 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,(R Z7731 u64 64),(R u65 Z118 65)⟩,⟨Z970,Z4922,Z970,Z970⟩,⟨(R u29 Z1510 29),Z6062,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u104 Z2472 104),(R Z6778 u64 64),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z340,Z3642,Z340,Z340⟩,⟨Z1117,Z5100,Z1117,Z1117⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6238,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u100 Z2673 100),(R Z7069 u80 80),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z538,Z3859,Z538,Z538⟩,⟨Z1327,Z5345,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z6414,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,(R Z7387 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z693,(R (R Z4795 u8 8) u72 72),Z693,Z693⟩,⟨Z1424,(R (R Z5746 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u45 Z2302 45),Z6564,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7516,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3501,(R Z7823 u44 44),(R u100 Z176 100)⟩,⟨Z995,Z4957,Z995,Z995⟩,⟨(R u29 Z1565 29),Z6106,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),(R Z6805 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z3710,Z459,Z459⟩,⟨Z1155,Z5181,Z1155,Z1155⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6280,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2749,Z7159,Z2749,Z2749⟩⟩,⟨⟨Z558,(R (R Z4733 u8 8) u72 72),Z558,Z558⟩,⟨Z1349,Z5422,Z1349,Z1349⟩,⟨Z2177,(R Z6450 u88 88),Z2177,Z2177⟩,⟨(R u113 Z2933 113),(R Z7417 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z750,(R (R Z4819 u8 8) u72 72),Z750,Z750⟩,⟨Z1447,Z5935,Z1447,Z1447⟩,⟨(R u109 Z2323 109),(R Z6630 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,(R (R Z7577 u64 64) u88 88),Z3208,Z3208⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36715 ok36715)
