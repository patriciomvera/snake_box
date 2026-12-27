import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s41288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224653501) (lf 129751499767816) (lf 57349)) (node (lf 119307280490633) (lf 13087506460) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717040857240) (lf 8855446045267516456984) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798002144061472918) (lf 8265105215404137693238) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 13745036271623) (lf 3359007) (lf 7969732111551181389844) (lf 13745036271623)) (node (lf 88859811120682653817520134) (lf 1080971124630487086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 864796144030826654) (lf 117658213859356) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589619408) (lf 1098963530357309448) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 25840603750407) (lf 3293511) (lf 129756868477016) (lf 25840603750407)) (node (lf 12819226791) (lf 16913031292) (lf 12819226791) (lf 12819226791)) (node (lf 57729259970569) (lf 819749693805658152) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 14496235547) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516071190661) (lf 878285499884830736) (lf 1153049061915164752) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 6420169582758764707864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078722576) (lf 8265105209906579554348) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419347177) (lf 1130512371275055172) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1335443) (lf 3162371) (lf 1153056753664835592) (lf 1335443)) (node (lf 10478020865789331144716) (lf 10603487262) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548459) (lf 86871887822876) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 9298167925027583557696) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 110511187370119) (lf 3309863) (lf 101166076067876) (lf 110511187370119)) (node (lf 57728185999397) (lf 864791188308672547) (lf 57728185999397) (lf 57728185999397)) (node (lf 565315) (lf 6420241643651337650206) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 828747553117241358) (lf 1990851) (lf 1990851))) (node (node (lf 11745222791) (lf 3391835) (lf 6789149506826970382372) (lf 11745222791)) (node (lf 16174669969) (lf 85771570872336) (lf 16174669969) (lf 16174669969)) (node (lf 119310502125705) (lf 1135007169977434152) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 16846340214) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327047) (lf 9664225296) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107957911) (lf 8855148807692109463576) (lf 101717107957911) (lf 101717107957911)) (node (lf 16174948497) (lf 9297978763947629002798) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 1130534361642156102) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 6789140486433576091660) (lf 11074084997)) (node (lf 122606218043535) (lf 123158389325864) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575901) (lf 9297933718055750565916) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 9298239994716249522262) (lf 2056403) (lf 2056403))) (node (node (lf 11476770955) (lf 3457327) (lf 134151559610406) (lf 11476770955)) (node (lf 1417261) (lf 1135012667535654947) (lf 1417261) (lf 1417261)) (node (lf 1876165) (lf 7379508364282998194206) (lf 1876165) (lf 1876165)) (node (lf 15638241477) (lf 1130531059751780372) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731940489) (lf 3178857) (lf 9002902910864219226148) (lf 9731940489)) (node (lf 12148170899) (lf 7379481334988652527632) (lf 12148170899) (lf 12148170899)) (node (lf 8560262142083443753096) (lf 16107044904) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980484325) (lf 1130537657895387172) (lf 16980484325) (lf 16980484325))) (node (node (lf 118208171532435) (lf 900827138058944536) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 6715398552731947221016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443400341) (lf 9298239972726016966702) (lf 16443400341) (lf 16443400341)) (node (lf 7986798679) (lf 140754334449752) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4764852231) (lf 3227925) (lf 127552879132686) (lf 4764852231)) (node (lf 55528894341157) (lf 963864884028997667) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091053) (lf 8264961085922410414108) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 738675560167014408) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743109) (lf 3408193) (lf 134153572876356) (lf 95117487743109)) (node (lf 15906218149) (lf 1008923977362178134) (lf 15906218149) (lf 15906218149)) (node (lf 1646665) (lf 105563719991326) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 11141341222) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004465171) (lf 3252619) (lf 1153056755678101542) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 7896071233846752313360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966907023) (lf 98967589650476) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 140748629696550) (lf 1974385) (lf 1974385))) (node (node (lf 48932092846103) (lf 878296495806578716) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543157) (lf 7379517368183718068248) (lf 4362543157) (lf 4362543157)) (node (lf 103366625961301253300994070) (lf 8265105214304626065460) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852466233) (lf 76974940848136) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1106053) (lf 1153060609606910140) (lf 6125057697579801018376) (lf 1106053)) (node (lf 972861642219094152) (lf 819744752982736926) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499755) (lf 131951596797976) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 123157516910646) (lf 6510288983) (lf 6510288983))) (node (node (lf 22541666230281) (lf 3490079) (lf 108861718052886) (lf 22541666230281)) (node (lf 819750800901554310) (lf 11677491246) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1441187619047702584) (lf 9298239962830412316700) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 140754333794312) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387275) (lf 3244363) (lf 17181638744) (lf 96216999387275)) (node (lf 16040583343) (lf 7084234350616960499728) (lf 16040583343) (lf 16040583343)) (node (lf 57730333745161) (lf 11543085096) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807456308923179341512744) (lf 15570526312) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10537312389) (lf 878296495001272336) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424645268) (lf 7379400274593406222360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712273) (lf 8855446056262632734764) (lf 1712273) (lf 1712273)) (node (lf 17248952557) (lf 1044942876092203076) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 872488965) (lf 3227907) (lf 90169349013516) (lf 872488965)) (node (lf 85837127663780156267462668) (lf 94568939094056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 864776894657396764) (lf 1564843) (lf 1564843)) (node (lf 15101272217) (lf 138551351017536) (lf 15101272217) (lf 15101272217))) (node (node (lf 110511187435657) (lf 3457321) (lf 118758262374436) (lf 110511187435657)) (node (lf 10920940896786378440740) (lf 1008913531129298998) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1614019) (lf 7379472335485979164702) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1044920335231418382) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 3375457) (lf 8560036937906308562980) (lf 9346855575561)) (node (lf 16174817425) (lf 7379409277394614468624) (lf 16174817425) (lf 16174817425)) (node (lf 128107668906181) (lf 1135012667535654952) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930605) (lf 2097403) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84023517438318590189256710) (lf 711652308504789016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505339063) (lf 864774695634141208) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353681) (lf 8265006131814288850990) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389566579) (lf 972891879123910736) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 8560027917512914272268) (lf 13221601413)) (node (lf 999903581552459918) (lf 327715) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107765) (lf 7379481341585722294300) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 131956428636256) (lf 6510321693) (lf 6510321693))) (node (node (lf 15944059559947) (lf 3424565) (lf 108863999754296) (lf 15944059559947)) (node (lf 59927477723173) (lf 12886237248) (lf 59927477723173) (lf 59927477723173)) (node (lf 12027736542807803314182) (lf 98966650126366) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 10403102742) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 3342697) (lf 8781623046772594769956) (lf 1204243)) (node (lf 8929043885775664726162) (lf 95667175669776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15906513037) (lf 7379481350381815316524) (lf 15906513037) (lf 15906513037)) (node (lf 1957999) (lf 828753601303609382) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 1080947480969109528) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 8264925054926368129048) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443285653) (lf 8264961099116549947444) (lf 16443285653) (lf 16443285653)) (node (lf 135805928259766) (lf 1108013062084804712) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 9597689991) (lf 3277079) (lf 1153012773601722382) (lf 9597689991)) (node (lf 99517413499013) (lf 1135001675037114412) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 7896071240443822080028) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 828747552714588168) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11611021453) (lf 3522881) (lf 118760544075846) (lf 11611021453)) (node (lf 130303739076749) (lf 14362632278) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 9298059819944828796958) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 12349038648) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004465157) (lf 3506553) (lf 8781587028970692018232) (lf 29139004465157)) (node (lf 101716973740181) (lf 7896107262643771342864) (lf 101716973740181) (lf 101716973740181)) (node (lf 130855843971214) (lf 9297978762848117375020) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129722695761) (lf 1130512370469748792) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48932092846089) (lf 819740898585133084) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953443865) (lf 7379562404179991855128) (lf 35737953443865) (lf 35737953443865)) (node (lf 122610110881991) (lf 9298167918430513791028) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338057388088) (lf 82472499068936) (lf 1693418338057388088) (lf 1693418338057388088))))) (node (node (node (node (lf 1597573) (lf 141304224555201) (lf 6789149491433807593480) (lf 1597573)) (node (lf 972878684850651272) (lf 900806791725080606) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516139) (lf 6420178592157042720796) (lf 516139) (lf 516139)) (node (lf 6510288969) (lf 8265042170506912530496) (lf 6510288969) (lf 6510288969))) (node (node (lf 79790579942186610048679940) (lf 3227941) (lf 134150485868566) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 878307492533633076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 810734797835272222) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 1130494775330652172) (lf 1876131) (lf 1876131))) (node (node (lf 96217938927759) (lf 3244369) (lf 17181769832) (lf 96217938927759)) (node (lf 131404458746023) (lf 83572547584016) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912455614661) (lf 1135002771930857512) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 16846258284) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1237015) (lf 900809545336029200) (lf 1237015) (lf 1237015)) (node (lf 65424767508519) (lf 9297861658262689251352) (lf 65424767508519) (lf 65424767508519)) (node (lf 16175079633) (lf 138550008840236) (lf 16175079633) (lf 16175079633)) (node (lf 16175145169) (lf 1130538759554515012) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 108861046964236) (lf 1409392645)) (node (lf 103364630364300) (lf 98966985670696) (lf 103364630364300) (lf 103364630364300)) (node (lf 1466523) (lf 1134992876326158364) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 117661166649416) (lf 761939) (lf 761939))) (node (node (lf 900803497552822404) (lf 3375405) (lf 135250937036836) (lf 900803497552822404)) (node (lf 3154485291) (lf 12215148598) (lf 3154485291) (lf 3154485291)) (node (lf 1459221259681833026) (lf 94568603549726) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7852630117) (lf 16845537300) (lf 7852630117) (lf 7852630117))) (node (node (lf 1224988445433233416) (lf 3490145) (lf 8560118002699601379364) (lf 1224988445433233416)) (node (lf 1080969475363537040) (lf 900799095143464976) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 119311039013001) (lf 1080973869248479272) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057873069) (lf 828752501791981604) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118207768879251) (lf 810731500307120152) (lf 118207768879251) (lf 118207768879251)) (node (lf 100617327796375) (lf 10200875032) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 7896107279136445759534) (lf 1728659) (lf 1728659)) (node (lf 16980549875) (lf 1130537660848177232) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 7231862348606289805445) (lf 3244303) (lf 8559964868217642598414) (lf 7231862348606289805445)) (node (lf 352291) (lf 783720904101576748) (lf 352291) (lf 352291)) (node (lf 12953559221) (lf 9297942725255005323292) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 1130480481410842632) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887652990688889487364) (lf 3277113) (lf 130854232637496) (lf 9887652990688889487364)) (node (lf 11068532857727317475340) (lf 963880277192015939) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15503794375) (lf 8855256897381701435422) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 1130504671606538262) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 3162479) (lf 1153056755543883812) (lf 12013707411)) (node (lf 29140480991253) (lf 8855247882485865283600) (lf 29140480991253) (lf 29140480991253)) (node (lf 15839395980) (lf 9297942734051098345516) (lf 15839395980) (lf 15839395980)) (node (lf 16175194347) (lf 1130522264866586662) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026205551489900678) (lf 10201096216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558569) (lf 6715425574329711493144) (lf 35737953558569) (lf 35737953558569)) (node (lf 134154513055892) (lf 8855301945472603127860) (lf 134154513055892) (lf 134154513055892)) (node (lf 1112522164304265398) (lf 1130537662727225452) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10134610055) (lf 3473689) (lf 101165002326036) (lf 10134610055)) (node (lf 1026915284114751620) (lf 11543273516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228309023) (lf 7896107269240841109532) (lf 4228309023) (lf 4228309023)) (node (lf 123710025179345) (lf 936833943771676680) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11611119757) (lf 3227973) (lf 17181491270) (lf 11611119757)) (node (lf 61027123585063) (lf 15033172035) (lf 61027123585063) (lf 61027123585063)) (node (lf 57730333745223) (lf 9298122870339612098590) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 13154345028) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190675) (lf 3375485) (lf 1153049060304551992) (lf 99516071190675)) (node (lf 134702859493557) (lf 117657408552976) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192777) (lf 8265006130714777223212) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792527921232) (lf 1044936279022436408) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10330573028832560988168) (lf 963859940924637212) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94298575369917379513745432) (lf 9298023787849274884120) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 119311441649815) (lf 7379562420672666271798) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056435) (lf 90169080578056) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597575) (lf 141304157438144) (lf 8560117987306438590472) (lf 1597575)) (node (lf 1302683) (lf 1080950779504255006) (lf 1302683) (lf 1302683)) (node (lf 1007667) (lf 7895918118056491204636) (lf 1007667) (lf 1007667)) (node (lf 12691792317210438467608) (lf 8265105220901695832128) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 79791760605869320014209030) (lf 3162407) (lf 7305658333195195957270) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 12080021539) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197728441) (lf 1008893184392364062) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 10403037198) (lf 1892515) (lf 1892515))) (node (node (lf 10671480971) (lf 3490135) (lf 17181818990) (lf 10671480971)) (node (lf 11745468561) (lf 6715317483540607893520) (lf 11745468561) (lf 11745468561)) (node (lf 119311039013063) (lf 12080021544) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449976939) (lf 16846323828) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836387863) (lf 1134986279256350736) (lf 47830836387863) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 7084261376612771282968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948553) (lf 98967723868206) (lf 16174948553) (lf 16174948553)) (node (lf 7852679219) (lf 1130522267014070342) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 134149814779916) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 109962102112296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150015983770) (lf 6715389547731715719196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 104576584825608356753915930) (lf 138551887888456) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1006739467) (lf 3506477) (lf 114360350015526) (lf 1006739467)) (node (lf 15772000427) (lf 963875879145463872) (lf 15772000427) (lf 15772000427)) (node (lf 1459221259480481796) (lf 8264925058224903012382) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852564517) (lf 1130504671472320532) (lf 7852564517) (lf 7852564517))) (node (node (lf 79724190736521) (lf 3195235) (lf 7305793448880598712356) (lf 79724190736521)) (node (lf 3691421747) (lf 7084324422609508073488) (lf 3691421747) (lf 3691421747)) (node (lf 7969930299079227113608) (lf 14362001448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057823917) (lf 1044925283906158628) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615582834823) (lf 864774695634100248) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 7895981166252251250712) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443449555) (lf 117659421818926) (lf 16443449555) (lf 16443449555)) (node (lf 139104664461493) (lf 1130533263338471512) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2617319431) (lf 3490065) (lf 107761669537806) (lf 2617319431)) (node (lf 1400995) (lf 864785690750451747) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 8264952078723155656732) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 698140414741495816) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049483) (lf 3473723) (lf 108864805060676) (lf 95118293049483)) (node (lf 11611234445) (lf 13422362659) (lf 11611234445) (lf 11611234445)) (node (lf 15503909063) (lf 7896071241543333707806) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 1044920335768289302) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 1153022670817132582) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 8855256889685120040976) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730823) (lf 7896017206044386557996) (lf 16040730823) (lf 16040730823)) (node (lf 16175194287) (lf 1071947981182058534) (lf 16175194287) (lf 16175194287))) (node (node (lf 31337759301653) (lf 878288799225069596) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655849) (lf 8264952076524132401176) (lf 3825655849) (lf 3825655849)) (node (lf 48934106488855) (lf 8265042163909842763828) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815033) (lf 1108016360619688046) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13355901063) (lf 3440925) (lf 127553281785876) (lf 13355901063)) (node (lf 30239724216359) (lf 864786796906020910) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575583) (lf 109961632350236) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564909264) (lf 1044920334828765192) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 17043571204103) (lf 3162439) (lf 134154378182736) (lf 17043571204103)) (node (lf 11142328850567594852366) (lf 16107044931) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874309) (lf 123155906297886) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 13288562758) (lf 1908841) (lf 1908841))) (node (node (lf 12147925139) (lf 3473789) (lf 7674737355146901635140) (lf 12147925139)) (node (lf 134702859460773) (lf 131951059927056) (lf 134702859460773) (lf 134702859460773)) (node (lf 1513271053890756680) (lf 7896107278036934131756) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419363561) (lf 1130534360702631992) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094462601) (lf 1134996726765027356) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 8265105198911463276568) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061571270) (lf 105565330604086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675216444) (lf 108860778528776) (lf 14020088513050675216444) (lf 14020088513050675216444)))))) (node (node (node (node (node (lf 90117) (lf 1153060609606975724) (lf 130851011411976) (lf 90117)) (node (lf 119309428007061) (lf 89620801191966) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532897432) (lf 9298167903037351002136) (lf 105565532897432) (lf 105565532897432)) (node (lf 9076798001593970114710) (lf 117659958689846) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 22541129293831) (lf 3408159) (lf 8560027921910960783380) (lf 22541129293831)) (node (lf 88859811120685952352403462) (lf 1135002774548742190) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 8855446047466539712540) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1130537656016338952) (lf 843877) (lf 843877))) (node (node (lf 9961376916589078724614) (lf 3342663) (lf 130856380121176) (lf 9961376916589078724614)) (node (lf 11745419407) (lf 684626310882066448) (lf 11745419407) (lf 11745419407)) (node (lf 57730333810761) (lf 864785690750451752) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161833) (lf 14496784472) (lf 7584161833) (lf 7584161833))) (node (node (lf 10268876933) (lf 711647910458277904) (lf 1153049062452035672) (lf 10268876933)) (node (lf 9002857885867424759956) (lf 6641530511643681980440) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712329) (lf 8855401020266358947884) (lf 1712329) (lf 1712329)) (node (lf 132507057856721) (lf 1130517868833275972) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597587) (lf 3187075) (lf 78074720927756) (lf 1597587)) (node (lf 10478164980977407000588) (lf 10940039198) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548443) (lf 774704900767809564) (lf 1548443) (lf 1548443)) (node (lf 123709622509721) (lf 123158187999296) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 84122371432581) (lf 3326247) (lf 107763145932836) (lf 84122371432581)) (node (lf 57727112224777) (lf 864791194952532022) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 6641602572536254922782) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1130511268139532302) (lf 1990819) (lf 1990819))) (node (node (lf 11745353871) (lf 3490139) (lf 7231871364596804927524) (lf 11745353871)) (node (lf 12953428113) (lf 6420178585559972954128) (lf 12953428113) (lf 12953428113)) (node (lf 128106595147913) (lf 12214255656) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764565946538) (lf 2097179) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 47830836371463) (lf 13087408144) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669491) (lf 9297870665461944008728) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353737) (lf 100067235512366) (lf 132506252353737) (lf 132506252353737)) (node (lf 16309182643) (lf 1130537660177088582) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 7231862344203410636812) (lf 13221568645)) (node (lf 855771350710796430) (lf 131954482479144) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389140541) (lf 94568469331996) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 131955757547606) (lf 1728667) (lf 1728667))) (node (node (lf 11476787339) (lf 3506479) (lf 135251071254566) (lf 11476787339)) (node (lf 24741897609229) (lf 1135012667535679552) (lf 24741897609229) (lf 24741897609229)) (node (lf 1613957) (lf 7896017198347805163550) (lf 1613957) (lf 1613957)) (node (lf 15638241445) (lf 1130537656821645332) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697043081) (lf 3211625) (lf 9076689887159191650340) (lf 114908697043081)) (node (lf 16308936883) (lf 7895990169053459496976) (lf 16308936883) (lf 16308936883)) (node (lf 1486246156182241290) (lf 16912449576) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 15906676909) (lf 140748495478820) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985488007) (lf 963853888912908312) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 7084333434206809341976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443449541) (lf 131953073193006) (lf 16443449541) (lf 16443449541)) (node (lf 7986667575) (lf 1130533264412213352) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 135249460641806) (lf 2617434119)) (node (lf 88255274378863047984037892) (lf 963864889196724268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091037) (lf 9297978754052024352796) (lf 16980091037) (lf 16980091037)) (node (lf 53332555800657) (lf 1130493675550572552) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9731940485) (lf 3440961) (lf 135253084520516) (lf 9731940485)) (node (lf 12684992653) (lf 1080981569252753494) (lf 12684992653) (lf 12684992653)) (node (lf 44535120453701) (lf 7896107270340352737310) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 16845684774) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944596496389) (lf 3375481) (lf 9076689898154307928120) (lf 15944596496389)) (node (lf 93091568025198314593337364) (lf 8855301925681393827856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040648847) (lf 7084369473998944649260) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946281) (lf 140754334040102) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31337759285257) (lf 783715955829489692) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 8264961083723387158552) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038939215151126) (lf 8855401024664405458996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7047159865) (lf 5534662808028219293704) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1138821) (lf 1139548161054703804) (lf 6789140484234552836104) (lf 1138821)) (node (lf 972878684850667668) (lf 864780749256523806) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499739) (lf 138548666662936) (lf 499739) (lf 499739)) (node (lf 53332287348761) (lf 131953610063926) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 40133852274697) (lf 3522847) (lf 114359276273686) (lf 40133852274697)) (node (lf 1035927981531652258) (lf 13087653934) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 175926223028284) (lf 131951865233436) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 698136016963354636) (lf 1925349) (lf 1925349))) (node (node (lf 9731956875) (lf 3342667) (lf 129757942218856) (lf 9731956875)) (node (lf 16040452239) (lf 7379382255796850196496) (lf 16040452239) (lf 16040452239)) (node (lf 99135754527527676485877828) (lf 819750793317302312) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 15570264168) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12147990677) (lf 878300893047848976) (lf 12147990677) (lf 12147990677)) (node (lf 1499191) (lf 7895909108658213191704) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 9298167914032467279916) (lf 15101206729) (lf 15101206729)) (node (lf 16175177937) (lf 1130531062973005892) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1409359877) (lf 3260675) (lf 91268860657676) (lf 1409359877)) (node (lf 103914386137229) (lf 107213926793256) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 900805692213231644) (lf 1564827) (lf 1564827)) (node (lf 14564270233) (lf 8265105225299742343240) (lf 14564270233) (lf 14564270233))) (node (node (lf 684626317392527492) (lf 3522857) (lf 127554355527716) (lf 684626317392527492)) (node (lf 10920940896786378440712) (lf 1080963977066709046) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630403) (lf 7895981169550786134046) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1130537656418992142) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898509) (lf 3408225) (lf 1153012775078117412) (lf 44531361898509)) (node (lf 105564794618000) (lf 9297870661063897497616) (lf 105564794618000) (lf 105564794618000)) (node (lf 119310502109321) (lf 12885426216) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429788193594314408036) (lf 747687708499165220) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 84023517546404981246148614) (lf 774708756306296856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 900803493189976088) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 8855301942174068244526) (lf 1728595) (lf 1728595)) (node (lf 68727329415221) (lf 1130522267685158992) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 11074183301) (lf 3293453) (lf 8560117989505461846028) (lf 11074183301)) (node (lf 8191210140077751713934) (lf 1335336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 7895990175650529263644) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 138553498501216) (lf 8389369885) (lf 8389369885))) (node (node (lf 24740957888523) (lf 3359031) (lf 114361557975096) (lf 24740957888523)) (node (lf 59926403915789) (lf 12885450816) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 7084369466302363254814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 16845553686) (lf 16443547845) (lf 16443547845))) (node (node (lf 1543675923) (lf 3244397) (lf 9002983975657512042532) (lf 1543675923)) (node (lf 1482805) (lf 7084360451406527102992) (lf 1482805) (lf 1482805)) (node (lf 15906414733) (lf 7895990184446622285868) (lf 15906414733) (lf 15906414733)) (node (lf 62129856897071) (lf 1130504672680280102) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7895918115861830975622) (lf 1080971123154092056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813353) (lf 8855220865286147522584) (lf 31339772813353) (lf 31339772813353)) (node (lf 134154915823812) (lf 100067638165556) (lf 134154915823812) (lf 134154915823812)) (node (lf 135805928128694) (lf 1130538761970434152) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 9076626824669780443150) (lf 10134560903)) (node (lf 125906229502117) (lf 1135014320024813612) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 8265006121918684200988) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 1130504670667014152) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95118293049477) (lf 3547567) (lf 127556637229126) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 14362001475) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852103) (lf 109961766567966) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 16845832248) (lf 15638257831) (lf 15638257831))) (node (node (lf 83417800140907063963435012) (lf 3539321) (lf 9076734934150581715000) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 8265042144118633463824) (lf 99517816152213) (lf 99517816152213)) (node (lf 130856783577230) (lf 100067101294636) (lf 130856783577230) (lf 130856783577230)) (node (lf 1657386792662171752) (lf 1130517868027969592) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10330428896601853558792) (lf 864780749122306076) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 7896071238244798824472) (lf 4362543145) (lf 4362543145)) (node (lf 135804653084887) (lf 123157382692916) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693417238545760312) (lf 6124994647185017716744) (lf 1693417238545760312) (lf 1693417238545760312))))) (node (node (node (node (lf 1138823) (lf 141303419248833) (lf 7305658325498614562824) (lf 1138823)) (node (lf 237595) (lf 963859941058854942) (lf 237595) (lf 237595)) (node (lf 516123) (lf 6641539521041959993372) (lf 516123) (lf 516123)) (node (lf 53332287234073) (lf 8855337980866691924032) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 79791760533807327459983364) (lf 3260709) (lf 135249997512726) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 963869282075697204) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744825) (lf 819741997224230942) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925351) (lf 828747552983023628) (lf 1925351) (lf 1925351))) (node (node (lf 10671497359) (lf 3359063) (lf 135255768875116) (lf 10671497359)) (node (lf 131403384938639) (lf 5829873768000938803216) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502125765) (lf 11677319208) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 15973179502) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 17044108140563) (lf 900827137522073616) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424767508503) (lf 85772107743256) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206673) (lf 7896017207143898185774) (lf 15101206673) (lf 15101206673)) (node (lf 17248952529) (lf 140750642700356) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 114358605185036) (lf 2483134469)) (node (lf 846763051944411276) (lf 107214463729704) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056371) (lf 10469310492) (lf 2056371) (lf 2056371)) (node (lf 1007709) (lf 8855446071655795523656) (lf 1007709) (lf 1007709))) (node (node (lf 900803498022609030) (lf 3391789) (lf 17181212708) (lf 900803498022609030)) (node (lf 90068884478223274941366282) (lf 12214362166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1459205866317692932) (lf 7084333437505344225310) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7315693637) (lf 1130493676355878932) (lf 7315693637) (lf 7315693637))) (node (node (lf 1225023080250851340) (lf 3514795) (lf 9002839860469435924516) (lf 1225023080250851340)) (node (lf 131954281660560) (lf 963849490866176016) (lf 131954281660560) (lf 131954281660560)) (node (lf 128107132035209) (lf 1135017065582231592) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980484331) (lf 1130504672546062372) (lf 16980484331) (lf 16980484331))) (node (node (lf 87421443301511) (lf 878300893584719896) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418983) (lf 6420241640352802766872) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309215443) (lf 109962840309806) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 1130538760359821392) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1105927) (lf 3375377) (lf 90169483231246) (lf 1105927)) (node (lf 417827) (lf 810742494416699427) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 95667980976156) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 698136016694919176) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321394720907) (lf 3359035) (lf 134152767569976) (lf 86321394720907)) (node (lf 11068532865973856059404) (lf 1080973872671359048) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13490512007) (lf 9297978755151535980574) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 1130511268676403222) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161191059) (lf 3211631) (lf 7674674288259443916838) (lf 14161191059)) (node (lf 64324987412517) (lf 9297969740255699828752) (lf 64324987412517) (lf 64324987412517)) (node (lf 15839297676) (lf 95669054717996) (lf 15839297676) (lf 15839297676)) (node (lf 132507192090799) (lf 1044926383417786406) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026205551422750854) (lf 13087473688) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558553) (lf 7084360455804573614104) (lf 35737953558553) (lf 35737953558553)) (node (lf 134154915709076) (lf 9298023803242437673012) (lf 134154915709076) (lf 134154915709076)) (node (lf 7986913385) (lf 140754334613612) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 107762072190996) (lf 11208351879)) (node (lf 1026919682161262724) (lf 13087637548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228243487) (lf 8265042150715703230492) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490649) (lf 1130517864806744072) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 6346382602072256233604) (lf 3260741) (lf 118761215164496) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 15033983072) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166964745) (lf 117658348077086) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 16845930564) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268876947) (lf 3391869) (lf 8781713129760258621496) (lf 10268876947)) (node (lf 101716973625493) (lf 9298167898639304491024) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 8855301941074556616748) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107241) (lf 1130531062167699512) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560971784) (lf 963877533110681628) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719541) (lf 105563317338136) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 8265006136212335362102) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056427) (lf 91268592222216) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204363) (lf 1157563658807279808) (lf 1153022668803866632) (lf 1204363)) (node (lf 1269907) (lf 1080971123556745246) (lf 1269907) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 8264852999531353325596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272279) (lf 8855401031261475225664) (lf 15101272279) (lf 15101272279))) (node (node (lf 79791760605869320014209028) (lf 3211559) (lf 9076626829067826954262) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 12080930868) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559293) (lf 1080950779504033822) (lf 17248559293) (lf 17248559293)) (node (lf 1990891) (lf 16845488142) (lf 1990891) (lf 1990891))) (node (node (lf 11745222795) (lf 3539287) (lf 135256305746036) (lf 11745222795)) (node (lf 16174669997) (lf 7084252365015470014480) (lf 16174669997) (lf 16174669997)) (node (lf 128107132035271) (lf 900819985864507432) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 16509747227) (lf 7315742763) (lf 7315742763))) (node (node (lf 47832447000599) (lf 1135014318145765392) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 7379409281792660979736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027399313) (lf 7379517380278345973806) (lf 14027399313) (lf 14027399313)) (node (lf 7718199347) (lf 1044943975603830854) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 135249326424076) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 109955995164712) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 7084324429206577840156) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 8855446079352376918102) (lf 1827027) (lf 1827027))) (node (node (lf 2885787659) (lf 3522861) (lf 118758396592166) (lf 2885787659)) (node (lf 11745452171) (lf 1008911880586788928) (lf 11745452171) (lf 11745452171)) (node (lf 1646789) (lf 8855220868584682405918) (lf 1646789) (lf 1646789)) (node (lf 6778560549) (lf 1130511268542185492) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956877) (lf 3228003) (lf 7969876235535350530084) (lf 9731956877)) (node (lf 7717953587) (lf 9297933711458680799248) (lf 7717953587) (lf 7717953587)) (node (lf 8560226109437932765320) (lf 1080987063388209192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980517101) (lf 1130533259848810532) (lf 16980517101) (lf 16980517101))) (node (node (lf 118207768879239) (lf 864780748853870616) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 8264916047727113371672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564352149) (lf 8855446057362144362542) (lf 14564352149) (lf 14564352149)) (node (lf 16980549813) (lf 1071975468972752984) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4764803079) (lf 3522833) (lf 108861181181966) (lf 4764803079)) (node (lf 1466531) (lf 864785697394393132) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 9297969746852769595420) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 1130485978969063432) (lf 1827031) (lf 1827031))) (node (node (lf 10537246859) (lf 3506491) (lf 114362363281476) (lf 10537246859)) (node (lf 15906218155) (lf 13423108168) (lf 15906218155) (lf 15906218155)) (node (lf 14430036103) (lf 8265006123018195828766) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 11007123492) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3457393) (lf 8560226090190170095654) (lf 1220629)) (node (lf 64325255864341) (lf 9297978747454954586128) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027382927) (lf 8264952087519248678956) (lf 14027382927) (lf 14027382927)) (node (lf 16040943791) (lf 1130534359494672422) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945346069) (lf 89620666974236) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655833) (lf 9297969744653746339864) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254295) (lf 8855337974269622157364) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986683961) (lf 1130538762775740532) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 13356032135) (lf 3473693) (lf 135249863294996) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 963865988708352046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292335) (lf 8265105201110486532124) (lf 12819292335) (lf 12819292335)) (node (lf 123709958062288) (lf 1130531058946473992) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 25839664226311) (lf 3211591) (lf 135253889826896) (lf 25839664226311)) (node (lf 11745452199) (lf 16107724912) (lf 11745452199) (lf 11745452199)) (node (lf 44535120437257) (lf 9298239963929923944478) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161895) (lf 16845946950) (lf 7584161895) (lf 7584161895))) (node (node (lf 86321931657349) (lf 3506557) (lf 8560181070686570725444) (lf 86321931657349)) (node (lf 134702859460757) (lf 138548129792016) (lf 134702859460757) (lf 134702859460757)) (node (lf 1513262256791027728) (lf 8265042159511796252716) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 132507192074449) (lf 1130537659237564472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119307280507017) (lf 1135014318951071772) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845495992472) (lf 8855401009271242670104) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8191327264458147414166) (lf 7896107283534492270646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050138345532) (lf 114358336749576) (lf 14020088513050138345532) (lf 14020088513050138345532)))))) (node (node (node (node (node (lf 155659) (lf 9445872513900345131196) (lf 135249057988616) (lf 155659)) (node (lf 119309428007049) (lf 774708756708950046) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532881048) (lf 123155503644696) (lf 105565532881048) (lf 105565532881048)) (node (lf 1777753) (lf 8855446061760190873654) (lf 1777753) (lf 1777753))) (node (node (lf 40133315338247) (lf 3440927) (lf 90170020102166) (lf 40133315338247)) (node (lf 100617059360903) (lf 11677319203) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 9298167905236374257692) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 1107970729612066824) (lf 827427) (lf 827427))) (node (node (lf 9961448974183116652550) (lf 3457353) (lf 134154915053656) (lf 9961448974183116652550)) (node (lf 16040452263) (lf 6420151563962208682000) (lf 16040452263) (lf 16040452263)) (node (lf 48933703852041) (lf 1008900880973791272) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129453998121) (lf 14496522328) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12147957909) (lf 107212047712272) (lf 1153051262549065832) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 6715317487938654404632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843409) (lf 9298122878036193493036) (lf 1843409) (lf 1843409)) (node (lf 16175177961) (lf 972885282054144068) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 81373255860236) (lf 7158066364012550996100)) (node (lf 10478164998020038606868) (lf 10603749406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056381) (lf 783712100156768284) (lf 2056381) (lf 2056381)) (node (lf 119311441666201) (lf 9298239982621621616704) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110510650499205) (lf 3375401) (lf 108862657576996) (lf 110510650499205)) (node (lf 57728185999369) (lf 864791188510081078) (lf 57728185999369) (lf 57728185999369)) (node (lf 614467) (lf 6715389548831227346974) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1130512367651176462) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6420178585566483398790) (lf 3539291) (lf 7305658340891777351716) (lf 6420178585566483398790)) (node (lf 16174817453) (lf 6641539514444890226704) (lf 16174817453) (lf 16174817453)) (node (lf 128107132035269) (lf 900825483422728232) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 2097307) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 734172511369134104) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 86871619387416) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085524113) (lf 7379562416274619760686) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 1130538759688732742) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 7305649320498383061004) (lf 10000375941)) (node (lf 999886538786652302) (lf 138549404860456) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 6641611578635998052380) (lf 4094074925) (lf 4094074925)) (node (lf 137453853360282) (lf 138552827412566) (lf 137453853360282) (lf 137453853360282))) (node (node (lf 765696608578928779) (lf 3277107) (lf 17181229094) (lf 765696608578928779)) (node (lf 59926403964965) (lf 1135014321366990912) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 8264952079822667284510) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 140747421474836) (lf 16443613413) (lf 16443613413))) (node (node (lf 14026940553) (lf 3228009) (lf 1153030367264423972) (lf 14026940553)) (node (lf 12282388627) (lf 8264925050528321617936) (lf 12282388627) (lf 12282388627)) (node (lf 15906513093) (lf 6715398563727063498796) (lf 15906513093) (lf 15906513093)) (node (lf 16980484269) (lf 140748495216676) (lf 16980484269) (lf 16980484269))) (node (node (lf 118208171532423) (lf 963877532842246168) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 7379481339386699038744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564237461) (lf 138550143057966) (lf 14564237461) (lf 14564237461)) (node (lf 135805189939383) (lf 1071984265065775208) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764917767) (lf 3162391) (lf 17181032462) (lf 4764917767)) (node (lf 88255274414891845003001860) (lf 1008900885470511148) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9298023808193998979228) (lf 100066027552796) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12986944728738600517712) (lf 747682759421771784) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293082253) (lf 3473729) (lf 17181474884) (lf 95118293082253)) (node (lf 15906349229) (lf 1135024762163740707) (lf 15906349229) (lf 15906349229)) (node (lf 48933166964805) (lf 8265042151815214858270) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 12348489755) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004497941) (lf 3424633) (lf 8560226100085774745656) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 9298023783451228373008) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130856783577286) (lf 7896026213243641315372) (lf 130856783577286) (lf 130856783577286)) (node (lf 62129856946257) (lf 882806692436803640) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48929945329673) (lf 810737553593761820) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639465) (lf 9297978751853001097240) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 117659824472116) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338862825528) (lf 78074452492296) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1204357) (lf 141304224686305) (lf 8560027915313891016712) (lf 1204357)) (node (lf 7969822186296669536392) (lf 864777994370547742) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1007677) (lf 711654505716105244) (lf 1007677) (lf 1007677)) (node (lf 5973401673) (lf 138550679928886) (lf 5973401673) (lf 5973401673))) (node (node (lf 40134926016521) (lf 3178789) (lf 118757322850326) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 819754099167117364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 175926223028280) (lf 138548935098396) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 10403020812) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365063) (lf 3178833) (lf 134155988795496) (lf 87420906365063)) (node (lf 96218744414351) (lf 7895891089861657165840) (lf 96218744414351) (lf 96218744414351)) (node (lf 99135754527527676485877768) (lf 864786790262095912) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110461640) (lf 16846225512) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12147925125) (lf 819734300642795536) (lf 12147925125) (lf 12147925125)) (node (lf 31339772796967) (lf 8264843990133075312664) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 123156845821996) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314385) (lf 1130533261996294212) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 101164465455116) (lf 2483101701)) (node (lf 86321998758028) (lf 95668450738216) (lf 86321998758028) (lf 86321998758028)) (node (lf 2056383) (lf 1008892084880736284) (lf 2056383) (lf 2056383)) (node (lf 1008925627905540248) (lf 8855401035659521736776) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7379382255801213173892) (lf 3309867) (lf 130852890460196) (lf 7379382255801213173892)) (node (lf 10920940896786378424328) (lf 1080971125167358006) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1728707) (lf 8264916051025648255006) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 9932333076) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898505) (lf 3440993) (lf 7305739405685070168100) (lf 44531361898505)) (node (lf 131954281660588) (lf 86871082516496) (lf 131954281660588) (lf 131954281660588)) (node (lf 128106595131529) (lf 963880277192015912) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429734148749317144620) (lf 747687706351681572) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 87421443301523) (lf 878296495538143256) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669479) (lf 963853888912687128) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761491) (lf 9298023799943902789678) (lf 1761491) (lf 1761491)) (node (lf 8389566565) (lf 1044949473161969744) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 82472901722126) (lf 13221666949)) (node (lf 303139) (lf 548904) (lf 303139) (lf 303139)) (node (lf 8389107757) (lf 8264925057125391384604) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 138554572243056) (lf 1826911) (lf 1826911))) (node (node (lf 24740957921293) (lf 3408183) (lf 118759604551736) (lf 24740957921293)) (node (lf 11068316684945203691532) (lf 13087801408) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12027736550504384708614) (lf 7896026205547059920926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 738675561106538518) (lf 16443547813) (lf 16443547813))) (node (node (lf 3422724115) (lf 3309933) (lf 9076770951952484466724) (lf 3422724115)) (node (lf 31339638579237) (lf 7379508356586416799760) (lf 31339638579237) (lf 31339638579237)) (node (lf 15839396036) (lf 8264925065921484406828) (lf 15839396036) (lf 15839396036)) (node (lf 1648379043718709350) (lf 1130511269750145062) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 7896026205551489900690) (lf 10200834072) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772813337) (lf 9297942723055982067736) (lf 31339772813337) (lf 31339772813337)) (node (lf 118761350267028) (lf 7896071253637961613364) (lf 118761350267028) (lf 118761350267028)) (node (lf 1112522164304265398) (lf 140753058881640) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 82473304375316) (lf 11208302727)) (node (lf 810742502000967812) (lf 11543085091) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592287) (lf 9298023790048298139676) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 1130511267736879112) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10537246853) (lf 3178821) (lf 134153707094086) (lf 10537246853)) (node (lf 1433647) (lf 14362894422) (lf 1433647) (lf 1433647)) (node (lf 57729796874311) (lf 8265105202209998159902) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 13153894427) (lf 16577847527) (lf 16577847527))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 1153035866164822072) (lf 10182836929063844724740)) (node (lf 134702322573477) (lf 9298059812248247402512) (lf 134702322573477) (lf 134702322573477)) (node (lf 130856783495310) (lf 7379562415175108132908) (lf 130856783495310) (lf 130856783495310)) (node (lf 1657386792662171728) (lf 972878684984377400) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10330573011789929414664) (lf 878307490923020316) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543129) (lf 8265006119719660945432) (lf 4362543129) (lf 4362543129)) (node (lf 122610110881943) (lf 131953475846196) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 6789077433839769534472) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204359) (lf 141304157569248) (lf 8560036922513145774088) (lf 1204359)) (node (lf 253979) (lf 1008913529518686238) (lf 253979) (lf 253979)) (node (lf 1007679) (lf 7084261378811794538524) (lf 1007679) (lf 1007679)) (node (lf 6510288921) (lf 9298059838636526469184) (lf 6510288921) (lf 6510288921))) (node (node (lf 79791760605864921497911300) (lf 3309861) (lf 17181098006) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 1008905283517022260) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559295) (lf 864777994169024542) (lf 17248559295) (lf 17248559295)) (node (lf 1990887) (lf 936833944040112140) (lf 1990887) (lf 1990887))) (node (node (lf 11745239183) (lf 3408215) (lf 17181802604) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 6346382602065745772560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595147973) (lf 864790088797028392) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957033582792) (lf 16846274670) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 47830433718291) (lf 1008913528579162128) (lf 47830433718291) (lf 47830433718291)) (node (lf 30239992635415) (lf 6346391613663047041048) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948497) (lf 8264952088618760306734) (lf 16174948497) (lf 16174948497)) (node (lf 1990771) (lf 140754334285892) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 127552744914956) (lf 4630618117)) (node (lf 1302559) (lf 100066497314856) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 6420241642551826022428) (lf 2056363) (lf 2056363)) (node (lf 761883) (lf 123158724870216) (lf 761883) (lf 761883))) (node (node (lf 900803498022609028) (lf 3440941) (lf 101166210285606) (lf 900803498022609028)) (node (lf 11745468587) (lf 13087719478) (lf 11745468587) (lf 11745468587)) (node (lf 11953940559313576148996) (lf 7379481342685233922078) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693605) (lf 1130494775867523092) (lf 7315693605) (lf 7315693605))) (node (node (lf 1225023080250851336) (lf 3539297) (lf 9076626836764408348708) (lf 1225023080250851336)) (node (lf 131954281644176) (lf 9664004112) (lf 131954281644176) (lf 131954281644176)) (node (lf 128107668906121) (lf 13422362664) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726061) (lf 891802896575283236) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615985504407) (lf 819738698689306648) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 7084324427007554584600) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 8265105211006091182126) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 1044953871208480856) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1006706695) (lf 3408145) (lf 91268994875406) (lf 1006706695)) (node (lf 1351843) (lf 810742501865848876) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 7379508363183486566428) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 1130481580922486792) (lf 15101321431) (lf 15101321431))) (node (node (lf 95117487743115) (lf 3391803) (lf 135252279214136) (lf 95117487743115)) (node (lf 11068532865973856010252) (lf 1080973874818842696) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 127008023060679) (lf 100066161770526) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 1130512368188047382) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013723795) (lf 3285391) (lf 8560118003799113007142) (lf 12013723795)) (node (lf 64324987412501) (lf 98965710602256) (lf 64324987412501) (lf 64324987412501)) (node (lf 129756332327052) (lf 7084360466799689891884) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175194343) (lf 1130531060959739942) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 734173611149213724) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 7379508360984463310872) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 105565196386356) (lf 1761367) (lf 1761367)) (node (lf 7986913369) (lf 1099009161364930670) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13355835527) (lf 3375389) (lf 114359142055956) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 810743601377476654) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 8855337961075482624028) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 972862740790706184) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1171471) (lf 3293509) (lf 127557308317776) (lf 1171471)) (node (lf 11142112669538808283150) (lf 1135039060579942512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729259986953) (lf 8855446048566051340318) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 13288128539) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626131) (lf 3416479) (lf 1153055657374416952) (lf 99516339626131)) (node (lf 134702591025317) (lf 123154966773776) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843385361) (lf 9298023798844391161900) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363565) (lf 1130533261190987832) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84122774184073) (lf 1080953531236483100) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 7896107267041817853976) (lf 101717107974297) (lf 101717107974297)) (node (lf 118211661586583) (lf 8855301946572114755638) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 101164197019656) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335435) (lf 141303352131776) (lf 1153040260990173192) (lf 1335435)) (node (lf 1269899) (lf 1134993975838007326) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 8855148809891132719132) (lf 1564861) (lf 1564861)) (node (lf 14564384969) (lf 9298122889031309770816) (lf 14564384969) (lf 14564384969))) (node (node (lf 84122371432583) (lf 3227943) (lf 1153049058022850582) (lf 84122371432583)) (node (lf 57727112241161) (lf 12080144436) (lf 57727112241161) (lf 57727112241161)) (node (lf 17248559289) (lf 1134993975837786142) (lf 17248559289) (lf 17248559289)) (node (lf 1925315) (lf 738675560569667598) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911367) (lf 3277145) (lf 17181868148) (lf 96217938911367)) (node (lf 12953444497) (lf 7379400270195359711248) (lf 12953444497) (lf 12953444497)) (node (lf 114912455614601) (lf 1008906378532012072) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 16510050422) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238650327059) (lf 9663963152) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 7895918115857467949080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16175079633) (lf 8264961095818015064110) (lf 16175079633) (lf 16175079633)) (node (lf 16577896691) (lf 1130531063107223622) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 17181016076) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 109964249595944) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 7895981168451274506268) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 9298167937122211463254) (lf 2056415) (lf 2056415))) (node (node (lf 5033271307) (lf 3359023) (lf 127554489745446) (lf 5033271307)) (node (lf 15772016811) (lf 1080969474624847936) (lf 15772016811) (lf 15772016811)) (node (lf 13490495621) (lf 9297942726354516951070) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 1130512368053829652) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956873) (lf 3309923) (lf 7969885242734605287460) (lf 9731956873)) (node (lf 92487031301390908245950482) (lf 94567664025616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8560262138234951729288) (lf 1135030259721961512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091565) (lf 1071946881670430756) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782161559) (lf 878307490654584856) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 94568200896536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443400389) (lf 9298167915131978907694) (lf 16443400389) (lf 16443400389)) (node (lf 1135041812513980596) (lf 1130537661385048152) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1543626759) (lf 3178773) (lf 114358739402766) (lf 1543626759)) (node (lf 1351717) (lf 900814494413422636) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 98966515908636) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 10402988040) (lf 14967038111) (lf 14967038111))) (node (node (lf 11610988683) (lf 3350935) (lf 118760409858116) (lf 11610988683)) (node (lf 12684992677) (lf 13422362691) (lf 12684992677) (lf 12684992677)) (node (lf 15503777927) (lf 8855301933377975222302) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 16845668388) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944596496403) (lf 3482023) (lf 1153035864956862502) (lf 15944596496403)) (node (lf 64324987297813) (lf 100065222246416) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040845521) (lf 8855247897879028072492) (lf 16040845521) (lf 16040845521)) (node (lf 16040911023) (lf 1130537658029604902) (lf 16040911023) (lf 16040911023))) (node (node (lf 31337759301641) (lf 107212853018652) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542185) (lf 98966247473176) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 9298059832039456702516) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597337) (lf 140754334679156) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 7305658333200028598407) (lf 3490077) (lf 17181081620) (lf 7305658333200028598407)) (node (lf 88859811120685952419553314) (lf 1008901984982138926) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292319) (lf 8855401011470265925660) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668568) (lf 1130533257969762312) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 25840603766799) (lf 3227975) (lf 17181573200) (lf 25840603766799)) (node (lf 11745452175) (lf 16912769148) (lf 11745452175) (lf 11745452175)) (node (lf 57730333745221) (lf 131951999451166) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274537) (lf 13959913552) (lf 7047274537) (lf 7047274537))) (node (node (lf 99516339658901) (lf 3539325) (lf 8560226106682844512324) (lf 99516339658901)) (node (lf 134702322458773) (lf 5829873772398985314328) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513271052884049936) (lf 9298059827641410191404) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175194345) (lf 1130538758749208632) (lf 16175194345) (lf 16175194345))) (node (node (lf 119309428007063) (lf 10940022812) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532897460) (lf 9298122867041077215256) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571222) (lf 8265042165009354391606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852565098911132447113276) (lf 118756383326216) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1153060609606975676) (lf 17180983304) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 783715955963707422) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 9298239960631389061144) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 9298167919530025418806) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 13745036271621) (lf 3473695) (lf 101165136543766) (lf 13745036271621)) (node (lf 127005875364007) (lf 11678277678) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 123155772080156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 1130538755527983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87420906365067) (lf 3162443) (lf 135254426697816) (lf 87420906365067)) (node (lf 12819226767) (lf 6641512492847125954576) (lf 12819226767) (lf 12819226767)) (node (lf 57729796874249) (lf 1135001672419213352) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 16846094424) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516339626117) (lf 774698303698001936) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 7084252369413516525592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1974481) (lf 117659287601196) (lf 1974481) (lf 1974481)) (node (lf 141303419347153) (lf 1130522266879852612) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1089541) (lf 3219847) (lf 6051198665889813790732) (lf 1089541)) (node (lf 10478164998020038606860) (lf 13087522846) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 819740897712603164) (lf 1564851) (lf 1564851)) (node (lf 15101272265) (lf 131954281152576) (lf 15101272265) (lf 15101272265))) (node (node (lf 110511187370117) (lf 3424553) (lf 114360215797796) (lf 110511187370117)) (node (lf 10920724715757726105608) (lf 963870381587324982) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 680003) (lf 7084324430306089467934) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 936833944174329870) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3318163) (lf 7969741127546529169444) (lf 1187857)) (node (lf 16174653585) (lf 7084261372214724771856) (lf 16174653585) (lf 16174653585)) (node (lf 114912455598217) (lf 1008911876090232872) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930667) (lf 2097275) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 84022336846697872777953286) (lf 878287699444989976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 810731499300388888) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178546321) (lf 7896071250339426730030) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007157) (lf 140754334302278) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 7969732107153134878732) (lf 11074117765)) (node (lf 999903581552459926) (lf 138551552344104) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074909) (lf 7084333436405832597532) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 9298240000213807661152) (lf 8389402717) (lf 8389402717))) (node (node (lf 1155085) (lf 3391797) (lf 107764488110136) (lf 1155085)) (node (lf 59926403964941) (lf 12885426211) (lf 59926403964941) (lf 59926403964941)) (node (lf 12027664485213765386246) (lf 9297969747952281223198) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676933) (lf 140754333892628) (lf 15906676933) (lf 15906676933))) (node (node (lf 936828446616682632) (lf 3309929) (lf 8560262117887677497380) (lf 936828446616682632)) (node (lf 16308953267) (lf 9297942718657935556624) (lf 16308953267) (lf 16308953267)) (node (lf 14027366541) (lf 7084333445201925619756) (lf 14027366541) (lf 14027366541)) (node (lf 9298240007368016167084) (lf 140754334023716) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782210711) (lf 1008913529116033048) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 7895990173451506008088) (lf 1515577) (lf 1515577)) (node (lf 16443449493) (lf 7084369478396991160372) (lf 16443449493) (lf 16443449493)) (node (lf 135805928259798) (lf 1130537662458789992) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 4765048839) (lf 3211543) (lf 7969741115451901263886) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 1135001672419213347) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 7379562406379015110684) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1130494775062216712) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10537279629) (lf 3506497) (lf 114362497499206) (lf 10537279629)) (node (lf 15906218125) (lf 14362001443) (lf 15906218125) (lf 15906218125)) (node (lf 57729259987013) (lf 8855337962174994251806) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 12349300792) (lf 16577798375) (lf 16577798375))) (node (node (lf 29138736029701) (lf 3449251) (lf 8707800052675719594040) (lf 29138736029701)) (node (lf 101716973740197) (lf 105562780467216) (lf 101716973740197) (lf 101716973740197)) (node (lf 122059750949006) (lf 8264961094718503436332) (lf 122059750949006) (lf 122059750949006)) (node (lf 62129856913489) (lf 1130511270958104632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48932092846101) (lf 819744752848519196) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825639449) (lf 100065759117336) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 8855446060660679245876) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693418338862694456) (lf 81372987424776) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1335429) (lf 141304224686273) (lf 1153011673687425032) (lf 1335429)) (node (lf 972878684850667656) (lf 900806791724818462) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516147) (lf 6346391615862070296604) (lf 516147) (lf 516147)) (node (lf 5973401625) (lf 7896107289032050409536) (lf 5973401625) (lf 5973401625))) (node (node (lf 40134926082057) (lf 3195173) (lf 127553416003606) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 864790095440904244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 175926223011896) (lf 774706000279437342) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 16845471756) (lf 1876163) (lf 1876163))) (node (node (lf 9731956871) (lf 3211601) (lf 135255500439656) (lf 9731956871)) (node (lf 131403384971431) (lf 9297843639466133225488) (lf 131403384971431) (lf 131403384971431)) (node (lf 99135754527527676485861384) (lf 1008901980485435432) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131957033582820) (lf 15838961772) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 6641530511650192507012) (lf 864770297587589136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 8855139800492854706200) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027399313) (lf 131952938975276) (lf 14027399313) (lf 14027399313)) (node (lf 17248952553) (lf 1130537660042870852) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 4630585349) (lf 3326211) (lf 107761535320076) (lf 4630585349)) (node (lf 103364630364308) (lf 107214061027368) (lf 103364630364308) (lf 103364630364308)) (node (lf 1466539) (lf 1080949679992406044) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 9298122893429356281928) (lf 778333) (lf 778333))) (node (node (lf 900799099506311300) (lf 3326251) (lf 134151425392676) (lf 900799099506311300)) (node (lf 1400875) (lf 1135007172595253302) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 9297933719155262193694) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 10403086356) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361882121) (lf 3473761) (lf 7969822192339821985828) (lf 44531361882121)) (node (lf 131953073684624) (lf 819734300642836496) (lf 131953073684624) (lf 131953073684624)) (node (lf 128107668971721) (lf 1008916274136809512) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175177963) (lf 1130494776941264932) (lf 16175177963) (lf 16175177963))) (node (node (lf 100615582834835) (lf 810737553325326360) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 1008889885857480728) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990867) (lf 105564793733166) (lf 1990867) (lf 1990867)) (node (lf 8389566517) (lf 1130531063778312272) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13221798021) (lf 3211535) (lf 6789077437138304417806) (lf 13221798021)) (node (lf 319523) (lf 1597480) (lf 319523) (lf 319523)) (node (lf 8389107741) (lf 8855220867485170778140) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 698134917183275016) (lf 6510338135) (lf 6510338135))) (node (node (lf 24740957888517) (lf 3424567) (lf 127555697705016) (lf 24740957888517)) (node (lf 11068532865973856059428) (lf 963880282359513160) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430052551) (lf 8264961087021922041886) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 1130494776001740822) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 3342701) (lf 1153049058962374692) (lf 10134659219)) (node (lf 31339638579221) (lf 8264952072126085890064) (lf 31339638579221) (lf 31339638579221)) (node (lf 13960249484) (lf 8855220876281263800364) (lf 13960249484) (lf 13960249484)) (node (lf 13503521126143666995246) (lf 1130512369261789222) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7896026202252887867526) (lf 10939990040) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 95667712540696) (lf 3825655861) (lf 3825655861)) (node (lf 134154915823764) (lf 8265006135112823734324) (lf 134154915823764) (lf 134154915823764)) (node (lf 135805122822326) (lf 140754334580840) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 90169885884436) (lf 13355786375)) (node (lf 1026919682631049378) (lf 11544059948) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309039) (lf 105563585773596) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 1130512367248523272) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11610988677) (lf 3195205) (lf 135253218738246) (lf 11610988677)) (node (lf 61026049810471) (lf 15033720928) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453641) (lf 8855401012569777553438) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 13154607172) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657363) (lf 3219847) (lf 9076770962947600744504) (lf 86321931657363)) (node (lf 103916265447589) (lf 109960827043856) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 7896071249239915102252) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 1130522266074546232) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10330573028832560988180) (lf 900827138327379996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825541145) (lf 8855301930079440338968) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 138550545711156) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 7305586267904576503816) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1335431) (lf 141304157569216) (lf 1153012773199069192) (lf 1335431)) (node (lf 1286299) (lf 1080953531370700830) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 7379409283991684235292) (lf 417835) (lf 417835)) (node (lf 5973286937) (lf 109964048269376) (lf 5973286937) (lf 5973286937))) (node (node (lf 79791760605869319544422404) (lf 3326245) (lf 9076536757075279380502) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 1008913530995081268) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559225) (lf 900806791724859422) (lf 12953559225) (lf 12953559225)) (node (lf 1892547) (lf 1044920335097200652) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911371) (lf 3424599) (lf 135255903092846) (lf 96217938911371)) (node (lf 12953444525) (lf 6420169578360718196752) (lf 12953444525) (lf 12953444525)) (node (lf 110514274869385) (lf 1008905279020367912) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957033566408) (lf 16375832692) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 30238650343447) (lf 1080971122617221136) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 6420178589958019465240) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206729) (lf 9297969756748374245422) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 1130517868967493702) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 130851279847436) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 105564055535656) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056347) (lf 6641602571436743295004) (lf 2056347) (lf 2056347)) (node (lf 1007711) (lf 131954818023496) (lf 1007711) (lf 1007711))) (node (node (lf 1138699) (lf 3457325) (lf 108862791794726) (lf 1138699)) (node (lf 11611234443) (lf 963875879145439267) (lf 11611234443) (lf 11611234443)) (node (lf 11953940559313576148996) (lf 7895990176750040891422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 828747553519894548) (lf 7852564549) (lf 7852564549))) (node (node (lf 1225023080250834952) (lf 3162467) (lf 1153022670682914852) (lf 1225023080250834952)) (node (lf 1466419) (lf 6715389541134645952528) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443769540) (lf 1008923970718318632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177957) (lf 1130512369127571492) (lf 16175177957) (lf 16175177957))) (node (node (lf 118208171548823) (lf 819744752580083736) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322647) (lf 7379472332187444281368) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564352197) (lf 8855401021365870575662) (lf 14564352197) (lf 14564352197)) (node (lf 16980549861) (lf 1130531064315183192) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1543577607) (lf 3457297) (lf 101164599672846) (lf 1543577607)) (node (lf 1368227) (lf 819749701120606252) (lf 1368227) (lf 1368227)) (node (lf 16980123837) (lf 7896017197248293535772) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 1130484879457419272) (lf 1843423) (lf 1843423))) (node (node (lf 9731940491) (lf 3440955) (lf 17181376568) (lf 9731940491)) (node (lf 11611234469) (lf 1135017070347386952) (lf 11611234469) (lf 11611234469)) (node (lf 118210990497927) (lf 7379562407478526738462) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 1130522263792844822) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161207443) (lf 3342703) (lf 9076626837863919976486) (lf 14161207443)) (node (lf 31339638464533) (lf 7084369458605781860368) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966988999) (lf 7379508371979579588652) (lf 14966988999) (lf 14966988999)) (node (lf 132507192058031) (lf 1130533259983028262) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13745439023113) (lf 711654507528044572) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 7896017195049270280216) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426915254343) (lf 7896107282434980642868) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986815065) (lf 1130537662861443182) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 118757188632596) (lf 11208417415)) (node (lf 1368103) (lf 819750800632234030) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 9298059818845317169180) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441489) (lf 1130522262853320712) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 17043571204107) (lf 3342661) (lf 130855843250256) (lf 17043571204107)) (node (lf 11142328850567594852390) (lf 16107462768) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933703852101) (lf 9298167906335885885470) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 13288824902) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537312403) (lf 3441021) (lf 1153056756886061112) (lf 10537312403)) (node (lf 134702591025301) (lf 9298239956233342550032) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192721) (lf 105564659515436) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194349) (lf 1071957876786708536) (lf 16175194349) (lf 16175194349))) (node (node (lf 101715094462613) (lf 1080971123422527516) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 109961363914776) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 9298023804341949300790) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 107761266884616) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1597579) (lf 1157563658807279808) (lf 1153049057083326472) (lf 1597579)) (node (lf 1286173) (lf 1135014319085289502) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 9297870667660967264284) (lf 1548467) (lf 1548467)) (node (lf 14564384921) (lf 117660629778496) (lf 14564384921) (lf 14564384921))) (node (node (lf 110510650499207) (lf 3260711) (lf 91270471270436) (lf 110510650499207)) (node (lf 31338833158153) (lf 13087703092) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 10603528222) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1130494775464869902) (lf 1925283) (lf 1925283))) (node (node (lf 10671480967) (lf 3359067) (lf 17181884534) (lf 10671480967)) (node (lf 16174817455) (lf 9297861653864642740240) (lf 16174817455) (lf 16174817455)) (node (lf 128107668906183) (lf 1080963973643681832) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 16509788278) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836371475) (lf 10939924496) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957927) (lf 8264852997332330070040) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206673) (lf 8855256906177794457646) (lf 15101206673) (lf 15101206673)) (node (lf 16443662547) (lf 1130533262130511942) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 6125057699778824273932) (lf 10000343173)) (node (lf 86441664369572064459407374) (lf 123156241842216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 8264916049926136627228) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 123159664394326) (lf 1826971) (lf 1826971))) (node (node (lf 9597722763) (lf 3408175) (lf 130853024677926) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 1080971125838446656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490495621) (lf 95668115193886) (lf 13490495621) (lf 13490495621)) (node (lf 16443580645) (lf 1130522263658627092) (lf 16443580645) (lf 16443580645))) (node (node (lf 14026940559) (lf 3342691) (lf 8560181053094384680996) (lf 14026940559)) (node (lf 12282405043) (lf 6715398548333900709904) (lf 12282405043) (lf 12282405043)) (node (lf 8560262142083443769480) (lf 15033172008) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175177901) (lf 1130534359360454692) (lf 16175177901) (lf 16175177901))) (node (node (lf 100615985488019) (lf 900803493190197272) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 6641611576436974796824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14161584277) (lf 123156980039726) (lf 14161584277) (lf 14161584277)) (node (lf 2023543) (lf 1130538760896692312) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 3195157) (lf 118756785979406) (lf 2617368583)) (node (lf 29140078370853) (lf 900827139401121836) (lf 29140078370853) (lf 29140078370853)) (node (lf 12684992669) (lf 7084369465202851627036) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 16845438984) (lf 1826975) (lf 1826975))) (node (node (lf 86321394720901) (lf 3375425) (lf 127556503011396) (lf 86321394720901)) (node (lf 11611185293) (lf 13423370312) (lf 11611185293) (lf 11611185293)) (node (lf 8486466154191170060422) (lf 9298023791147809767454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 11140382747) (lf 7986798663) (lf 7986798663))) (node (node (lf 29138736029715) (lf 3539313) (lf 1153049059096592422) (lf 29138736029715)) (node (lf 93089501971846011145191444) (lf 7379562399781945344016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14966988943) (lf 9297969755648862617644) (lf 14966988943) (lf 14966988943)) (node (lf 1080995317913796782) (lf 1130538757541249062) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48929945346057) (lf 774708756574732316) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953542169) (lf 7084369463003828371480) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151174) (lf 109963242962996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852597305) (lf 140754334695542) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1122313) (lf 3522845) (lf 7231862348601457147924) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1080959575597105187) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819226783) (lf 9298122869240100470812) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668560) (lf 1130534357481406472) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 25840603750411) (lf 3260743) (lf 127557845188696) (lf 25840603750411)) (node (lf 16040452267) (lf 16912449603) (lf 16040452267) (lf 16040452267)) (node (lf 48933166948361) (lf 138549069316126) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258185) (lf 16846028880) (lf 7047258185) (lf 7047258185))) (node (node (lf 10537345173) (lf 3383707) (lf 9002983999846767853648) (lf 10537345173)) (node (lf 6936804533563976614036) (lf 6346382606463792283672) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078722576) (lf 109962706092076) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17248952559) (lf 140754334187576) (lf 17248952559) (lf 17248952559))) (node (node (lf 101715094446217) (lf 10469531676) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 117657945423896) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076770979996205891734) (lf 109963377180726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224719085) (lf 127552476479496) (lf 141304224719085) (lf 141304224719085)))))))
set_option maxRecDepth 524288 in
private def p41288 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3552964c443087a10fc6af41d183a241c40f290cc83a3078c0f49076839b074400a81cca58f4b1c96490ab053e433a964c2a3054a4282963cfff1fea0a847f852c5a23a42cc1ae907ca5870954023826ca58311b43289214a57f0fbc1f58bd2a57b053c0c752bb8c4e19ea95cc80d0cfd4ade4bc88b792ba22da45dc8eb11754ad615882f8a5671b3c13a52b18b7e1912957c0bf01e54ab63ce87bca5571e7436587bc8493108c20e865904914aa608c8024a54f11ec1dd52a5829e072a951c68922d31a2c3af5167a2ca45a43b19166929323744a452a18d8e441294fc8231281098e12680330596098a94ec18b07054a6e05f8124a533196c32247cf8fde20623e5c7cb0d2a1f3a932c41b24ca25c28e5c2192396191294bc177091d091e32f8246919f259c46752958f862f9a900c47f24014a4e3e487c7077217ea948c3af0bf508c610b8230a51f196433d528d84b20adc0124e819d021f5473a526d80b649b2249c49310394a2e1c8828091f320f4411c82311f213223d2c5af0f494a2600b86a4a50f1b8c264c4a309914a16184875ea50707fc20252818946019c265527f867e10e293ec899107949ee32b8566a4f31bc4036828ca4ef0254447c88f24eb25bc41f527391322502938c5b70c8949be92c890ca4db128c264809524d723e44b6883ca497141c2768e6e9d873dec1ab8ec28f431a943f887a10c8949163ba87ff2496170c92252698dca1c3a933c007111a25b4410526592fe234a931c24d23d6099a930c627103d25ce2358486906725cc419892b0cd1497e2208488a4bb25dc4b2c7e7106b20d44b2525b88861fda25ac4a1096949664b688f8a4af0e4468d5255849a098a3fbc7ed0fed494e03580ac8b7316e4322525180de159a927c7ed08921fda925c7750d8a1ffc9258746a49b01ec2b3524b8ffe1dd440a82e7240d49063f89240a4933c7478187d71e11491e25086ad09f212d2922c8152487195c33d52418f3e191291fc3570d5e00dc132523d856a030c092523b8f76201a8d3c47d234d485690a8668a47312ec2a75237842a11c40cb823aa44711ac91152358f6e1ec435252218886191c327921f8cd6485624590b7926224cc473504d8432091a437c5e3104f245c44240b584aa0104366837504e502ce05a80090165209603580b28523001c4138824810b259c437408180ae016402d805500a6020482d9089216e0c0c12b922d21d6021437a90ef0fb243241d58288810b48b48758257244e0a4486483b90fb243ba041c6af04c50206097805700aa0204845855b20990206097805900aa014c040905d21720c0c37b922d23fe489c87a83b921961f6487d408181060204042805900aa014c90f86f7242a489c910855b245a48d483052218dee489c90a8303244248d682f87e320ad489e12b9234a42b12ac90a522184ae1bdc18190610a364884913523587560a3a910d221051d48ce2d685fca46316f4322522f8dd60a3a916c2570dd60a32915c3b9242d0c36061830d024948a635f870e868f0d1c21c52278956146c37484dea44b0cfc1de52238886122a910c1bd175523464aa88d0a43f156c82a521d8b5a191242fc96f10bd25464b6895091eb249c47a521b8f220cca90cc96f111d485e3ce87cca42b17c428c84de912f17bc3e648319062225a909c025018b0874062521186020bec21c491d92aa2472903c5850a9d20ee445866b107624d2440d2071101483e37a828ea41b05540e4520b829e0722904c45f045d481e4bf8928a40b06240bb8024830705cc0c18024a40747bc33552018cbe08640918248a3ff095c37b8290a3fb165c2a751fb8e8a35fa424c961109147b610b91eca3f305b4479886392aa218a4a5c961129520263f78808a3ef25bc47751f58dee0a3a8f9c94b12c223c2489c97f122547c643b892a916725d445951efa33a24aa48cc9331231245e41a8916a3cf085c8f351ed88aa08c28f5c8f5124e22528f4c8ef12de250a8f3c463046147963d784490ff1441638e87468e2f1c5c3ee87df21991c5e86787e121fd1c5638a86890e2d434e86991050fc644328f1c25f2141478643e897a92b7063426185d2906f20dc4ad51bd889646f28efd19d23a3111c8e851dd878a10bc18a51db81da08c28ecc25904b610e28ebc7ef08c21d1440551d58e061dba8d5c7ed2355474e14b90b0a3a31fb432587af0ff146b623491aca39f20dc42b8132a39b238443bc97510ed21668d88486907320e442c51cb82ae091a8e4c363238f2384463c975118d4716256864492b325643b851c382b647063d385cea37f1ca416951bd8c961ca43fd51bb867e46e615a8459087146de109864b044946d60ad81eea3671fb41f087af090e1fdc8d8d19d11c146be22d817d091d46b619c839ca357192c3fc51a9830a08428d3c219036a091a8d2c88d113325b444c48e9907623a249bc823126e1a1a460c95d118122f64bf88bca347053c01251a1843209228cfc5ad0b9d25664ac919d92ea25ca8cdc21508da122c11e919991be465e4bf8880911324cc4445195842e03c422f8230a32711ac8c8c4410426122c06688e7044e21f641c887ca31f084c0668227231b04cc8c5c87712ea21528c4c463045f085c0bf822e891f085c117448d891e101c24651878426192422082248cdf0854328846d047519b6337862f0cd9) (q (ReplayFast.packedGroup 6 0x25d6225918e92df1bb4992496d8db64bda4b3c71d2489258622691be8e2f1c5c869495d80e64e224aac03d270d24fe034937e927b1b949aa468580c61a1249dc6bd262924ce09d92e69263019c99d49278efe4a12041c24d010524963f7923a844b084c1124237842a08da11ec21504791ff63f687fc84cf09341334265849a0992113c213044d08a610982288443084c11042238426088a258c4a1096112ce25084b28973128425c4923879246b211fc215047d08ee10a823a8473085411c4283849e0a0a13dc24f04f5132e25184ca84ff093c13f427d849e09f2490c7ed2379247e3f691e48ff31fb43fc44cd894613323fdc7ed0ff523ae27e91ba915723ac455488b91d6222a43fc8eb10fd216e475885a91b724cc46d48dd926624c2439c93310e520ae46e882a905f2374417484391ba210a416c9271059240649389009097249c425490592ba2412454c95d1151215e4ae88569193259c46448a792ce229a46cc97511b122b64ba88ac920f25fc48348cb92fe232a19ec9550679235e4b088d692232584488484792de211a46ac96d11a920864b688208d0f24fc343490b927a1a1a484c93b0d0d18e64928638920f247c31c48db924618e246cc9210c71150e485854291af24242a148d5920e150a20dc8db0835231646b841a915f236420d48ad91aa106a19ec8c506790ace45682b2905722bc15940079056001a414c829000d20864108006905b20b4003482f905e001a98bc061262d4b4e30d92d2a5af081496b52f980ce4be21e1c4ab07854bc627992f0a567095495947a58fe21e92131c6b504c54a1e0339286a47f0a8491f430d80e60c320acc21b02b10afe12c82be851b095c146428b84ae0a2a116c217045908ce10b823284eb095413a427384aa09ca137c25504dd09c612a82708513095c14447238fe61c8a403c7ef100d20163f7880490071fbc40144df8956137a1a4c25b069109b612a826c848b0864122424b8432092a121c2190485202e3f7880aa357113c8d543b980ee0ee22fbc6f30bed489e03b922685fb096417e531b80e64c6a8ffc07b23fd4e3e012869705194e362d685f8904b04f4412538b835a00929c4c13d015d4e1e0a080aaa70b041c012538383f220929c0c06d04ae0c0c146537f827a02aa9bec4fd096d49e609e82e2a37700e425b4311831e006c079430f88f646ea147c06d04ae49e4378830f06220a3a9bdc06d260d228e46e88a2a6f31274202471f85361c7a9bbc0b902050a3e1479375873e10e2061c12506564a6c19980c30f120baa9b9c6ed0f8d49ce9398708a53f010c29592e2a41f1b5c94f43b984ae0ee490752e9a5d21c229b8c29111f54dbe1768104a6db095c1d686f505154dae32f8564a6d3095c147828d073e4842983c257260d4d9e8e68484a6bb128c9ae53258bda1f1a97ec4a10d5a4bf2140c24f05011c7e12786d926490bf638f82fca6cb0eac20152f7849e4c5c17992f691f31b5c47c53638dae13228fac25723e94d8601581e5012d4d7e08d8024a6bb176426544b789421ab425b51f5875647d2983c6f5260d252642189490e114d6e93a8096a6b3052c0ed81aaa69b07fc9a652dd80f24b729abc5bb0c8915862b086448bef12ac03c85f709bd00160028104a6ab1df438853538efa15a29a8c235039521364b6884ca69f08049a6c03f01614d2e05b810491a725fc469841aa6131ba4984534985b2051a9a3c459070d0e8e127838b07460fcc141934585da0caa9a1c79d0f8d4d069959316a67f4cf404946838d06132299ec84311ba240c263c4a3098d4cee1c792f8a673080499bc03f01594bce03392f325f14cd612b91f4a66707d4058522f84ae48ba998c03f01554bce97988a2a65f1afc3bc9268a65b1324995c10510a223f2985c6e70e1d23be477896f00ce4c2a994c6eb261f14b498753278072052c25b81ab11da21964b688648d0b1a143419325871e0a02991c2ed0e9d4bd602d92f5012d4c8638c872c87470e8c1d482d8a63f17543e54247848e4a6a98ec14b03554b7637484ab0a3e4b7298dc30324594bae9758900a633006c00680f2a6131b0498453178db6132217ec2fd05b6030c15f52f180b64bc298ac7850e1d24e64b789390d0d49863ff9260a627095c14753118dd21454987c6c10e254c3693a8092a61723ec943528ba5ea024a04dc24f00b21b8494540998132000404d53098a2a1c32983c3ad051d4c1625092fca6071df438a530190ee220a93ad27511dd4bfe0178600a5fb00bc25b52fb8dd61e3c38752f9849e1b8c14052278dd6489a97bc90125d609fa97ac84325e723744819286a5e3128c36f85d709954bbe182922c85c7081405942d985c60b6421c52eda3ee23ea975c9271141208e41188ec8bdb1a6c3af45e78bda179c32252e9a4b22502973c2e304564aba300c4a10d6e12da2ffc5ff0c761802919c61f246506a625184cb035221a447f52e5812e21064938840a5c707ec03580b087871bcc03784de87830f0421383c2a5c31afc389523f849a48fa96fc1cf039a003408980ac913b2274428c96110a14b762f884dea5b7003400481c8a5b300240e5486992aa21a296bc53501650e262c99242870b0e2420f8384a5ab196c26785f8a5a7195433d51f580f647d2968c17f0b9d4b3e2c892cd8cae19fa965c5972575374e9648dd3089a) (ReplayFast.packedGroup 6 0x283c4288141205121460c984e1214e4a1c47d91f700c2240c451852b2146283c371885121422c0c1d1c5c71db63b7481490af0fa642c4859849d07452c0e85388fda3ee41bc01c924690a30a6c97983db1605208e84f806109c24a1c48188a3215208149c990aa8787064c1e1852121490f0e93790a882934efc2be4003a4de064c27090a700d60f0c4aa93a7208a01845b080032252208c81f4003832612bc03090a7094601ac4aa93a709c2093c371928711f623f448191f710a2228c82481490d5a040c00184b496c32d84893852b22452d8603084c5094601ac4aa84e1049e1b8c94388fb11fa240c42888a320922d84295904302924dda5b0d09716c24ef2822d045224a1484893504592da0f0c035824f00be411c2909045227d411e02f824f228e4d44823496d92da148489c496da27a145c89d43c389c207ec0fc9147224e4ef489787df0db2017c3ec914b229a0f0c8a4896d05e61d9c89e827f0a2e2264974913aa4df4eac93781930c0a12bc29b90ab0fba1f5c8589373215d4eae26290ab0fae1f749c3d3ab0ad149be85181930a2e44fc3eb87dd270e450a2bdd28724de15ea9e9c77d24d14e66176832ea0ff1af4387502780d64e621d1c403074610120a4d1f700be093c11a81cb039a4a940a4838b050603fc148907f208600e4813507f941e00c483f53cd893a1dfc1995081893a0cd2822d35120892d8603581f912aa411c05c8103046a072c9528149279a4202599cb3316c20ab4453908391c61232824c06b12aa412405c8103046a072c952814921064f36018882ea78f21dc8c353af884208c29d5d0b1078642ba1d0c3a1039d4ea624e90b2a7430ddc2e55351894202e4507803526a223b29ccd3a901554d464268821020605249a841a781ee069a9c9d0a10e3e421289cc52b22714e1e8a083c30ad14dce3799342a60718543048b0ca5d325049cf529389921d9c9745135928242b692c9286a12f44f4893904700be02e4095928725e623f41c58851039a08d40814193832601b48dd9292942305e40ac4a0f806a491a1e1c79d26e5064e0c993b9260506568f484b08327414c84f91350786425c0c980b3024e283c0ca90a5212e429c94388fd122242ac381857c941f44d48424193a12e0f0c89a90a700de4e7405980b1024e009c021803d007e064a0cad387272a4e4a0c9d3ad210a0174856819319c628440ca8a0f017240a20c9c05d2156427c0c981992052428c1278ad101724eaa856c05d137e427c81490ad278e02e4179884f02094e4e5d58d2d0332325a9c3cbab1a5a066c68d5325a79a041284bc3c3264a425c316871527764b3a992d0a7264a01bc9ce909707864e842b553158dce1c4a84bd0a7262a01bc8d6939287874e1c1e19399212e44d49d79303a60615a29d7c03d275e05049d853af840a4eba9e8c455091d4f3e23c8242a78b00e43005387a0a60f0c9cc9097226a0504853856924864eb49e2938701fa4f0c6d88e2b0eb215dc716539588fa090a9c3d3c319c50f0e03783c3235a4e54102938721414e6e1a08158a72b01bc8d69394a733429c9cd9399279e429a9d9c7790e194ec603680aea7374e6c36093b127654e6e9cd93b1a14e01bc8d693b12725425e84b854ea7574eac9234a0f8206283c9e653cfa14a138c851539980de46b49cc53cd90a220a29e5d2ed0995208e01a92470dae208a9e4c06d25094efe48888f0a12f414c84b86c127724eca84bd3b1212d484e122863b24254ec610285c3215642843ef90aea12f425c9df81ff214e4e9c9d89135278a02742b493c9250a427a9e4d0a509464a1c47d93c780be093c8379029210a052c01880b905214efe84b93bf00da4a4a9e2cb692787429485485d921094efe84b93b1226a4ebe84f90a1277e4ebc97990a48d8f1b1c2a853c1a1561f8c85053bf871e42129ded12f228e0a6c8935097a26a01bc1e191bb272a081484b539587864e529ddc78f0e294ee603791aca76b1b942b453b1a76a01bc9d893b78ad24c3e372930ea76b4ec48d686c10ad21b9438687730aa1484e12184270852056490953b3927a15a29d8d0a7276201bc99253b1a14e4c9489a90a7078646ec84b82052725477623d91dca12f0f04850909f212e348c9d7c29b21554eb632f8244a12f0e3c1c89096a71320b4450537fa3ee12ca341c683096944d69c4806b226a46b49bf53ab904223b289ad135271301ac9c493a9801a46fa89ad13526ff4e24021803f03f64dfa9d3d053025640a29bfd3270b9944d69c4800d00d646fc2fb81f903f64dfc89a53a5a73e1ab401c8943274747dc25a53a18cae18b25fac6090c2a2fd29cfc6ad0e114e7637784dea7374c948535399a15613e48515397a4de15fa9c4d38900d602c40fc90a0a72b42ac85487d721614e4e8558503215144d689791350fae44c2975d2eb25f14e461dc909ea71301ac05892e303ea4dfc8d68569264e1b949c487110ef242ca9c4c6c10b990dee1bd85caa70f42ac3ec90b0a6ff42a43f190aaa677053c8df53278c76159a992d0ab09da429298ad0a909d6429297bc77f06594b9e0698024a5bf19648d0489d820a227413f52938ad24a1618292458de20a3291dc039096947964318006a37f072c0e7847d237b197c8d051bb8dee137a8d6c6e909bd463e0ed9326a1a71bd494941a980ca06a24bfc07125bd))) (q (ReplayFast.packedGroup 6 0x46c43fd5481902e1a02a3ac44928e908fe2388653034a1f0c11f839d28ff233c442547d8de20a2aa3dc6570b2219eaa1ac45f286951e6474896aa8ef2034a2b547586c623244bb87f8a8e71c0c3b85471a3ce0b9c404546f889e192ca36c7250ff551ae41b876ea8d316b42fd54678f4e0e0aa32c2790735518e3119242a8c306141c1545f8c520e22a2ec6570cf9516e32b94598b2619faa2bc73d101151564bd88dd0cc9514e40992cea8a319648d3544f8e52248495b82cea87b11fca1e544d8c1219b2a25c165044951268ce891ea88f062c2475445858a22b2a21c19b073951061a988d2a87f0ce4469543d82224b7aa1dc6eb051550e6366826ea86f25dc41a87eaa86b03941185433809609b2a18c6c304dd426623a83f7093d404e42b88869fdf11ec9ba83149fd742647f7806700ca3faa7f7d0992026018c7f7509980ae016402d9098a85f016427986e3012e49ac265542d83ea4a92a15c6c3285301041385427a772148c0de80b0a773148c9dc51a380e2468a821c6e304fd05460a883488e431c8421c40998d5e00b441f883d2432226404182652086111415888ae8103025c0408098915f1b6402c904305020ce423782f9118222ba3bdc77b0e21509601781e926b74d6c30054238d861c3a9bec02b26c249d49be5421824e49b2a0fc02f27bd0c4e0398312a81f00aca07541d808e09c2a0dc4950871506627084b4a82f147c38a488f911e0992a02c04b2809505635d9044a82719748d05411801209caa07c4ff09694506367804f22810df602586cd06fa09ca390c721057d50360178096a7e70c0c9f9540b86ea09ca4a4c0290da604bc2f4c767129202522abc5570c8917962f485e50c89224e4498264a8130bcc821455f8b6e157c32252938da64a4aa03c04f22855016361940386e609ca9ffc35927fd500635f870ca4fb1b74014812924f94ffe35c8264a7fb1aec25a53fb8f22149438853f98f221c529fbc6e90e214fd619f83bea7e704fc19753f189c21c529f7c14f20994fb636e827ea7d742b441e53e982da218c44f53e78d8214a438953e58dd2145497053e380f64da29f0c6dd00b204b493ec2f3012a49f413f53dfa7b2025a9eec52f0e294f6e374851f0e254f669d1883ea7af4f549b4868904e609c41b382d7242210e41d28288a7ab0b741b7826ca7871bdc14653c185ae10e29dfc3070922486a9dec02902524ece02a931724d6024a9d5c06d01614ea6410884501a1494e0fd9252a72712d48f48708a70f00e41ab8264a70b14d402092e2a6f7018c1c78280a6f31b341395377867e11ec1df53738d1209c29b8c6c30a464d763748712a6a706148cf535183620562974c06b03f202c294cc04100da450a937c6c304e1491635b8039210948ae2d69298a3d723dc4188264a29b00ec35d93a2a29742b44465135a26a1c228a4c5b102b1451e37293b29127224c431816ca28b49548f584b4a2871bac3619141a6260a34139830f04e144fe3678272a27b1e44388513b8d9e09c289cc2df04e144ce03581f9015544be251937116c144b69d188faa24f01041365125905e240c2665123a4320f3c13250a580da02aa851c65b0bf1425e0378523015d421647784b4a0df197c8265049808614b4057504788b6123a822c03b0969410e36c829d04fd40fe41f883d24322264132925504fe0a042228351056211bc45688cd0739409e330881c9e6f016414e93609e6b00e42594bfb829e4e149524313862649125b0c06526b92c0e37a922a8007000c829496d806a15f2486c8b7115d1a0e33488d9125515f62be890f121a47dc92c86828e3f0cfc1bf46df8dea0a32147c2bd0d49064e31d856a8007000c0c9828f12da4dec85886df0a6a42a43ea90af21661afc97d46df80c213849bd90b10dbe132447d91f721561c7c3e990a9215e14ac85186ad0b8e12d401c906e92db0a3c2628003032642844b6853521521f843ed938692db428485587d90fbe42c459990ae904718fc2b343a3a5da4c5a147c0030326208c4b68b03095e1be41d18f351e6e14dc5b0820526f6450c3e99141228a15a4147849986e212642024b61a25a1f643ef914322822cce37a934290a3030415f4823904621448524b03960644fc29a913c96071484291914687470e8c0c9471f8e3e42aa47ec149141d21460c985232155208e00186f90e3f4f043eb937b21610f0e30a860917f50e8e29090a883531b9435e87730e1d000e829909f0326000c29a90a9032613841d1928711f647dc001852d035205048519029006a12ca0d4c71f032613841d1928711f647dc001852d0a4614d481383c31046428c84293c3035241bc42890b10dce4d4c38786a7096121463ea90af21660ddc9bc41a98dc6128c02f824f0296076c0d4482383261be4270807f10451c7e0c980030a6a42a40c980a903aa13841d1928711f61b8c251805f049e000c29685230a6a1be403f871f03f207fc851882320de42149e1814b035300e414880f70351208e1e388230c124ea459948238af6429a38fc1930006148c1e1d353078642843f0938687871f6c3ea91330ad21afc93443a38326000c29190a48007064c93780030786208c84f90a92156064c29584e1214e4a1c48188a311f61b8c0308851024e04ac851908511fa1c7c1d190a090a3064c29584e1214e4a1c47d91f72146) (q (ReplayFast.packedGroup 6 0x23ac094930c9e933cac00492851ea53cae7a48e791cca0a6c7344ea99eee0a947e24ea19d520a947504e619e56398473282931cd13b6676c8ec90c7e561c92486bd2ad5561eacf8047009e153a926c7892101492631f8f312786561c31f924d1e613d8610b821d24913cf67ac82951e793d0e7a182951ec155ae9ed956a9ea718fc9e1856a9e633d4cad98e789e2f01140a34ed99db256d43c58f310d920b849ee8f09053a0a947708ee7260e54ec78e87d31e2d3cc679895b49db356d4004959f1e613a7675482a31d393b3676c82a31d9956d67648e5cab633b9c1528f089e9356c4ada4f31ab1e56e2795cf31053e0a647954f319e920a5479855b99db60a8c78455b79ee20a8c79855ad854a56b27a9d5b71ea60a5479c55b7853a0a8c79555b59ee20a747a455b39cca0a5c73055b1854a0a647a955af85420a9473055ad9cf20a7c79c55a9837a082aabac7850dd655d2ad3c21d04320c0c092557783ea02aaab6c1a90629492617380f285d31b2417482709d9349247648ee12ad31bac49d4ec99d923b9c14995a8aabf557c150829b1e55557e79882971e9149267648ee71e120a84ad44ec99d920814aaf9569260e4924102863f03f2190c98385fd0d7a4ee4375870f035255daab4cec903f2081431f86432ada56b435e85232ad24ee2ab6d5ad2b4e14ccab6555f80d201b4037955f2b5b5684ad4d5ab1db5557e31f81a90ad93b26ad5955f04360864764806b039607241d783ab1db656843c295a8ab570104acf55a98e2a18fc32185230a6a17e2ad3c7850e2955be3c286bd27ed557eab780b32abe00f401f80430a9e14c4aa755a38f760e1aab7d55f007a010c0a2854eaabf0644aaf959f127e568c05889552ade153aad2d5a11db555be31f86430a5a14acab785170bf6095cad08002ab4701bc49f955f1045568677082971e11557e0a285450c8602cc298955eab3f0b84a5b559da4ea4d82a05c6cd2815566e47682ed2b35224e35c835d1125566e44c827eab331b0c89e5597927a15b2acac9e3019a29428d2d1a524a9564e27484c8ab230114079558f8f224f72ac6c1432b1700f405755898436087412b807b0049561e942856aa4ef49dc92a5585842e0874079958380921532ac0c6e90e1d4f0e1818073250a4f0aabfc295012955f61b985ce913b0bcc36e889caaf71bcc26f55798d520a7438453c38c7e39c42b24f858f123c92753c64b089e1fea74ad19909113a2e28085091f0939c603d93c29293141c35782a31291394e45b88e49c9f394c7278129025639c2727ce4f025a3a52729ce531d1604bc75355778f0615928f2d1e502d955d635e8710aae7077c2ec942eaaa35544777532d8dae01849965571895615929d2c6d327491e063c0870eaadf086c10e84a900860092ab6c63f2ad706a42b25569a62a17f2ab3c6eb0e1d4cb605c932caacb187c26f556380b6132aab0c4a9095614f2aafc5cd2743086c10b86432742063aaadc05b053e556aaaec2992ab707a404b5559812a4dfc41f555789de49b2aaac8a112021332aa6d54d04c5554e021803f0b99554677b84e71e11553e32185ccaa9b22544208080aa9714942b255498ca2102298ec5d50716015c0eb931caa8f17bc1df5545929a23d425c5543895615b2aa0c46d091154fe0cc8238924b117449251418dee01ec8a0553d831605fc1fd553b86ea09ba397c72f0e6e1a92a9cc4ad095617eaa9bc8cf11c554d63f98644aa6702fc3228425046154c6324944aaa5f479c02294e4aa5b07040e28024aa57166439d952989761532a93c5ad0c3a17323d9c7b30f721a92a92c089026d548e23e865d038e4132a90c64f1c3d547e23e81b50485091632e81b70489547632e81b72099546e23e81c30485546639d8552aa2f1924a7f551588c61fbc39d85871016544e918854caa231924a7f91f10cd1543e32494ff2a1b47c4335550b910219b242dc85b12695426046813689ab1c2c26a8536aa0f03b41194409847a0b56440866885a30b5420482d0aa0b187ca7555038cb615b2a80c5870ad553fe22580cd044d53f63288ce0a9f711e440e54f988c6201aa7bc43f293953d607394f091932324a5e54f38b12153aa78c17f045952e622d94b8a9df1cec2a654ed8b22205aa75c17f0b9953a60be94e4a9cf039c8f354e588c6123aa71c46323ce152440454e18f5e113439487f712ee25e446488b72951537e073822ca9bb1674a6dc6292485536612e82cea9af1bd414554d58c8e247aa69c5b502b1534612f83e50e06127489854cf89b6159aa66c5850cf5532e32b94c98c5219f2a63c4571011531622a822ea98711441fc849ea98301cc14454bf8bee46ec1de436191920d82a5ec44504be0f941b254bb818e0b32a5cc17d046552de3648270a8cf056ca3354b5902220222f6c6950bd952ce2e3945ca9632044a2d54af91a622c416754ad80ee0a22461c6c904dd222644488c2a95709e417a54a984be0b3ca53c41706c1529645c887d0451528e13794a18d9a1b24405549f81ce47b2a4ec2b105a5526e2318808a933232445a54978b2a1d6408a856aa92b13742b454938caa19faa48c80d259d523ea2488e08e730a1495347318e721cc4352496f87760ef40de896ea8ef1184a3b548b81c2522aa46c3dd090d522e06a8024a913042c06254878f86248aa42c4872907) (ReplayFast.packedGroup 6 0xa5c85c428fa3b20a3c21c560388da11a46675601808e49baafac46b2be957fe6828c2d2bfb56ecafdd1cd091957e613c9054abef414c83082a3052e3f94af49054abeb11a46ce55f3895212ac29b55f192962242af7c43923b20ae435255ed815614ea9e0c45906ce4f02af5d0fd0a9208c2af4c06d0511579e42b88a9026e0ab4063825d05d5579620b82f6abc712ec31585d2abc3062c11955df86ce0baaaeec5af0b95576e2c18554abb311a442c54eb8c5653aaaebc65304795756236823caba7160c91c55d18b061542ae7c0f523410dc61b88deaab9b56dc64355cb88fa10e2ae2c8b729ed0dc67258e2310320dc4ae588e12b89572e3928e23088646743fd864b2b9544e6023913886e357241b855cb990e511e22d9446ab931664a9455b3834a56b6329823a86e30dc4ad987a72b5a3014ae3c62b030a56e2ad9ce232b66570c64391ab12fa23a4ae2c48d07d634faad9d5b31c9156fe47493a086e339247118443078e12344708877233a0dc425d95bf2b8a321c0c585d30a5e1532ae2c4bb0c9608942a6815b0a5e174aae1c459031657060788232ab7f392469f95bd8e0644421b8c7a706ee0dc48d587f7190e1ca411980f11b1956ee32594feab7312ec2e955b79242192c8f094feab6b0fa424655b39b1a56be3949114ab5b388c86b83e91a7d569ea338c86ab270bac15a8332ab131d443aa86a4ab03196c2b54757899e17fa3a9c7530eae1a92842c5752109513e227944ea41f138c907496d89c625b27dac4e71f693eb601b8fac9ecb14cc7b24f3989da3ce244ec05f113939663c48e58aaf31b64abc5533842e54caa8ac2172a29557602c955caab713ccaad554d806655329bec4fd26f94f8e37b93e2a68301849a0529389da4a4a93ec05f24f93ddeac08f769e7b1ae479e553f80b6564aa82c5ad2a095386329953ea8e30f94a70544b88c251c2a04c4472895020601480809e6f142479b53fb8d824fea9fec05928110e8601993fc82ab05541d04bf58c222fd219ec25306790ace12882b29057094441548d7894a235a2a1c4a50a85235625288d4a7e7195c9f95145889e45127cdc06f1f3539963768e64a087019c821553b8d9a54ea97fc4ff25fd50b6035942c960717cc5814933808a24caac3c47925bd46ce22191b2a49f216492751db842e476a9efc65f27bd56062559588a277013c89d54b588ae52d28ddc07b23754ace02792b2aad711e4a8e54a7a94e0b32a64c6592991556632484470c2a19a48f89530aa9f123c11880bf2409519e227864b10ee467411294672355552e22e81850f760e0a9f9c5850ad54f9621f8484a7bf11fc091824a8d8f1b1c2a740e581ca52e29e1c6510c1206942f1866f0c620b529d1c64f0c9219a29d0c3ed09194e1e0e3939490df21bc11d536f87a21232986c23d202604d28f2c0b900624792983c653033208ea972c113028d4a26305866ca4e71964409867ea493197c901c113234147ae0da847d0775451632582269fb316142a84fbb9f7615aa7eac74510113f2641d823c9f8b161c2a84fbba53601d42b24fb5805e1ab49ef86d7005e1ab430793cb09693eb61ae816c9f371474ac64f89a4564ee27bbc51500f63db691591ac9ecb1bac9d88f618b421c427acc6170c2a183c7154f538ffe3d2633b88149e873a340948e989e7b0d741324f3980ce4a4a795c4bb0a813b3601d93a29d6f49cc13f4ea98b06159a750c55906293a767778f0309ca3bda74bc6bb1d2d180635d803b0c013a5e01d91448c0318041ae91ea9d0b15c477e4e81805e556273ac019251139a673481e325ca2252734c6bb270d399638e87750ebd398690187fa8f0347bc3fd42e9808e0ba2321c6bd0f0100167878643000939663ff893b893a205a321c6432ad239a47a18e650c7e24ec3748e590e921594ab48e691d921e147308715093a162c40e4e69ab3e3a4c02387850a9e160c38a4e658f0a1af49854e59835255a432186bd1db23d6479e8fbb1fb20a641708f772a761f547ea46438f0a1af4ab38ec91cd239647328ed91cea1e1435e863f085610c4321930b0bfa0f1474283970bb6380a734cec91cd23a04730804b2b3d3a0676c87850d7a086c31f864304324c2c0fb8e81274200240e595810bf13a0676486bd1d0139a67648ed90f0a1af47348e81a6163a14740863f27ca1c540d4954a9d27013cacf4e699db2553a002cf0f000a1b241708e692a763b64acf804f1d17012c2e94005800a56d273cd3c300e63a2a1dcc0732b4d00167648f311cf2001400480731d3a0ee409381291ec23a5a1dcced91cd23b2479883b91d9a39e47da800500f63e6c2ec84f31e7200b40ef8057267d001676c8e691d923cc41dc8ecd1cf23ce40168fb503be015c31f8643260e3f242fe8e93000a20f404984e109e646ec7cd40058bb6077c02b9259109a21949788f9b1ce24cd4176830307163a7400281aa9d273b247988e79024e569c74e8129025a3a5c2a48fac8773086c31f8643043201dc1dc83ab23ea17e40e94e8b827e569a73cc2a31db539a67648e8b1cd256b4adb4e699cd256bc73c4e8b9d923cac76c959f05c2012c0238009004e013c9428f490f164fcc72e8ec91e563a8475480551d163ed47b88e971f1213fc0f480b90252024c9d9883d1f3621349b78e709d17015474582a51d6e3a4c7b28f6d03ca)))) (q (q (ReplayFast.packedGroup 6 0x577c7f982a32da342f43c790c4abbf100c6d48df304f23b8477181272da2336c07e95f700d21cfcaef56d19be6547470c87c30f96430a702c49d1e4a127419290c51e524f048598297052a444480387150a6614b429190fd21ca43c435d803b210a36ec13c8e04acb309ac35f8380ab6356c472e4fe3867e5b4410c833f08b206d40e196a5245a4b1c16b84391cbe3bac1528f0c87270e4c5e48d9d01120f5c7fa43939c1259647f1964d0726418ab6dc21d1dc23c4c09282f31d3132e60938cb91b3a333c5f180fd01120fbc82b8ff5241b01a4b6d80aa9973049c1ec8cb9216a09e45e48089032e3fd4843806b241a5a92b79c15b06fd5bc603480af2db7002c0924cb9adb632e2b77c61f04155bae70481272dd62f2465c808907ae065c8438ff525b74b6c03580aaadd75bac85a83d71809462e8a2918b02615bb614a90a0add709e470456e9adce0b5c21c8e5f05323b8ab73d6e7053e0a6484f56e79fe60a4c7f856e5adca0a6c14c8ffeadcb42f41528ff28f9b1b9c3e6868d8d1a1c3ab71d6512d115b8640a94c2adbf1f4c86756dd8aea04d2828d6c7064a1164827c815093d3f8e7f1904f054a4142b6dc2792d795a9622c806b2d4a02aab6cc33f2daf06d4b6891eaadab456480b829f22555a2632f904d2d124682b69c2a1213d5b461df86f5051a01cc12156cf88b24294b52c2692d490ee61dc8e98ad9b1d7c88c56cb81163842b64c06b039d5b1e4a78e22ad8b11d424f56c3861a10e2b30c459087259840c0928cad833b9c82b8439247b01c491e56bf80da4c4ab5ec3d921695aee23c8459093d253e241894ead730cdc1c356b7832e0e72b5ac19120995ace045861703e55aa6a3e96a8ad6303c42a856afa64e17eab56c33706fd5aaea6b91ff051201dc2ff494fa88e253ab54d1ff298215a2b53d00f052e407ab48c15b2d215a9601f837e929f049c05d834b129e0c6c1b8969d10365a6ab51c81f21ad5a864709222a39b4734703569f81760d2c0938c0506e234fcb4e80b307d23fd24a7c94f024e0ccab4ecc0506e2022c71a561f88861fe24a7c0bb2c3e238443b834b2c4e253c0938c0506e22064044969b8166401a4a7c94f1a79587e246961f24460fb460156998f9e3ca2b4bc8df09195a5621383412d274aa48d05691818e0882b47c5c90a995a369b38220ad17196c8dd55a987ea56a2b44c1ad2551584639282d2a92b1d74012935f292957fe15e8722a9ef394ca7b4637a32e03f4b0886370479552e1fa833f2a9502eeaff80bb1c965a1e40e8924ad0b1174a36568188b25a02b41c7bb2bc55a0617587ff070957deafb943b20a959fe3dd91d6acfb1fbc72555ff817657fab3dc48527ca110461f56798e762022affce4b2b4f117439d946d8f76202a8e6cd3d04f236f24a7cc2d2bfe451439f894e8177049c05d8335232a049c05d833528da0cca05dd1af01760fd48e6831b0fea0d2c1b880bb07ea0f1c22195f5090a23944548dbf1c6a382469f808d04f2569aaefc459253648f4aef8438acef01a40388208aceb07f482655cdab9a3922b39c2bb087102eea2380baace3133c2b4566d8ad24cd418a56378cbe1d64b365609859a52ee12e8384817702eca5d8443239a582443b88e1091611b4b1b8cf8acdf0fac246565facbe31ea9b7c8e10915473669f8e092c1247349b7566d82465402af3c25b2c2502ee22c94bb017659b4a36ce490fea0d2c1b88e350aea206c15a8459190e192caf38e091a7e1c14046946cabcf3c94794830ea8db110c9b783d111c22394af3919d28d9599e8f091448177511c3b094bb190e0bb405d846d08d233e4b1b8e088177110c05d848aab4f1c1c15554bbacce569c19f84431b7e363491182b111c221dc459960908b605f4a5d55a7ab4e1164b36c17d2b81569e6df966708d6116419f84430916569c4705611842a465c45e961111a559ae32d9500acb303f467c56099b1a56ec643538bac1204d238dc1b3271502ee325845905822384b2c8877233a45148d587fb01761ac438d566980d202bab33c7f5103258f486b56658e520ac41674cf599ea36eab31d639236d598622c843906fe09a494654bb86fe0974a5d8232a39f473c4434839907222e2b2fd5bb1b014aa608f92a8a5a3187c2d692d0acbb023438382acacb745144a7c5871057031c2a8471b8e3620ac4a7872cacb3238446f87ed0426519c19b88d2acaf105c177839aacab11cc11e5653a33a1fea9afc12126bd0476325844f2c92089208bc11d022d594613481810709541e0c39506ac9f03f423995d6ac9b415ca6090b4ac9709e485a5649a3c246aab23c8b710f559160c2837eac7b0facb1e55278976549ab21c077051959060ba8187004958fe1f683d517c558f61ea8d1cac771e9c3f35639a39a122ab1bc1b527bd58d68cc848aac6711b41f68e95260d58c625d8554ac5f1e9c94e562d870a58ae89d85d2a53b116c94e5629a33208f2b13c3eb07da2ebab12c46b08da32e2b11c1850709588607e8236ac3f0fb45e44cf581fa33d2b0ec19b03dd586e0639144973f2fe40d28b9e822f045c0125619a09a472c0e7561797c638040cc8cceac2b0e041c1804b04e121ce43988e6ac270d04012561185ea0e5411b560f889a192cadd91e10ff558361748386ac1710e415782d2ac1320e44735607ab0a1542b02d0f5214e) (q (ReplayFast.packedGroup 6 0x5c7410c8f2923b20cbc3b08dbf01820da41b3907d216647343bb87850a961e2c88c911121ca4e9487e51cd9c0e0d9c85983371b7e0ac47938f231e5200ccb3091152b060b2432e88d30f9621d4b2f911e81833ca40198127087203040798009008a011c1448387239a4312b8ecbbb011234125f1cbe3011234729d2c4fb05464e92b2fc7c32cbe38f28e6c7a723995a56837806b2bed560e10c91c50b0e560cb4a46378066214c71186371b19214e0198e0707f236fc6c68c050562392c226885319f153dea7b9714aa0f116ca83571b90ee53fa8e6d1cd04f2589c61657199c0e00cc09383f90655510e3e19442ae2f16d432256938cbe4714b495715887e122ab89d197117a08dc17a819104ee0eeab88c8852e1f02140f7570dae1650741bf4637ac4a10fc24588df1b7e0ac431b8cf8ae170dfc3668382ae1311f41de56958cbe5a52b81c079039d48362c3856b0ea248323fed2b70ff9572e19f95ca9c0f511c703563f82b65392b0ac3810d925852a6bc0c723d9214e07e921b0c6e34fc42980890261381e7038c86a9771cec4054e078426381c22e963f1b7e535c22580cd056252ecb818337067e5984469863329fe21ec45b949d0e4a202ab83c7ef24555bceb2382d29c0f321c725864b1c0e36fc8c994d6ad971fecb04c0c7237b1c947e24e07842658fc019834b2c12381c7108da91ae21fb422780cd056256eca5d96f32e061074b6580f501fa46f466d56cb90f6215c09883712d95381eb048e06839301c40e44e079b7e1144109963f00665c1c6c590151806112c1589703066e52ec7038d8b056211bc1ed8ee911a552ee225887511620884a5d82ccae07112c1c0838304ba056cb8157079b7e1144109963f0fda113ca6b80cd056256ec43a887b116e0b3412e8381066e0cfcb3088d2ae0b0ac41665703a8da0882a5dc15b29755c0603480aaadef15442a696eb80924abab04d63f00665bac7108da91ae21134add80cd056221ec45b9608ade70cdc19f88d308de37cab75c451042658fc6df94d708960ac4a308337067e5984b7588d32ddb1fb472556eb819a112c4589609830a5822b74d1b10fed5b968d8848aad975b2c5f656e3a05a415c94d8009255d5b6e8d891aaad9f1144407849ead8711e48d056c18aea04da703c33f1c0d5aee1f781f0ad4b197ca8056818de61f22b1fc7bb2c7d59862378e08aca3197c8d346378c6e3822b24c85d02d958fe3d394d7190e392cb13d6492b75535e0198d8ca8db591c16652fb90fe5bda8c5c0cd2315486e2398cf8a02b362c0668c84a023321c0668d8ca013404480482a1202948362c3856b0eaa1a9439786cb0a9947ae32085cca0c321ec45b82d087275b947fa90b5053a433a019c3930066418439e968692cb2594471486f8ca621ba830c03308b251b2801c1b327593f8e8f382e710153d0eb1f896f1a4d39e614b90b499730974b79473983721ce2520d6271a4e0fbc5f64393872600cc24e892487270c5c1c98d3e877311e424f4393877200cc3f78459024e0e4c10c8479148232e473c833f1fc610e4b7490b505ae5bb47fa4e7992de3fd40448c04997341bcb52806b085e57dc0558269007e5a02520d6bb072525be1ec83ef17c50e4e19283b900661fbc22c812712de12541c9833f14825b3c90692c705ae0b7c21c8e791e863972520c33f08b2049c1de96fb2d4a290477396c11fea0b64094902c94835b9c80196e487275bac13b828b29ae530414495e90dd601dc1c9496f88b2127c01983b9064a109c23a8cb92bd2486c96382e1298d1ee6378875e877300cc22c8127077211e424f83250f7229043f7845904324764b4487bb2ca11ee63dc8e09067e3f8c8f547b99b7e39243dc896f0e060f6486747b98fde116410c91d90d1e1ee4b71496f84f24becb5e43b9864a5c04b8184951c1234fc67c833f00661fbc22c81271b7e2bcc72480fd0e0625bc90683b92d8641824b7c33f2df625bc0dc81af2db65982906d20d25f55c0eb8084592132382290dc6eb24355c0667c838b1a7e36fc07e827907b259324a7c2792c991a36373868d0f9100ce4a780331c455bfe22791b6ad8f13442b4403380661244b6347318e621c8c35256c7806611d47048d3f092a5b1ab7ec279218957e607e95f8ad8f0f6486b4033ad8e0c5c01956fb867e0eeab7cc08b0c2e07c2b7bc97d0ff95bd6826807123415a9e05595f7007e08cab2cc219048e090aafbc03d0155577e9548242a4371c3c906c4592cb1414619b88aca00709ac9854e05899e33d632d8564861b00f40564033a0a200cc738936d129e11640938cf51b52349c702833f07ea0eac5f68089200640147fc8e5d1cbe3fa42ee84391c32548c66d830d01fa3f92801c1271b5241bc66d920d01fa20648324e059a4e36a413b81270512530403b824319b603f474d83b9278257da67ac32507e61274145828929821bac03b824320ca444469f870319e92246b5390168067253c8288e0507e6349c1fa8bed0112049c1998761067e1164160834b24363fcc72e8e5f05b24f0421c8fe11fe20b6c019829720023ffc35a877d04ce400c448871912961cb290dc94f20a238141f98d27024e0fd419f8459016620647928f29218a0b649e0843921660b6c14b9111243614b42aa4e059a7e41444a781271c0a36a41998df304f23b8c77093c1213e) (ReplayFast.packedGroup 6 0x44424a7c4531a7e00cc6f58317213236fc70480fd0796253aba0c0331bd6321c725864b180a5d04a04506184be4182b3dd67b024e48041995751806637ac71183dd087a3924725864b091a5dbc47088e5180a21dc8ce88a9236e5cec8d5815b0f4e578c71a8705011a0ab2b3dd67b232a59ec7ea8c8708f259ec2298e491a7e00cc6f58e4b093e192c1e3973f0e061ebc4bb897b106a21f43f29409180a55ac84c8be2acf7049ca53d201065d404680880331bd63634222967b11c222cc46382d12ea2529a830c72920c15e961e5964aaf4734ec12f8d88af43230c96192b30aa55e7e12f90b2af3b0fdc86b55af9e5248aa80ad79f1a7e00cc12f901508ae42cc402d4391186201280acd3f04be00cc859979d118656bc80a579f9a7e00cc6418d89019a097cbced03d258642cab05c0c72c155e263949788af3710f41b157998e5246cabcbc0ed04595e5621e843f1ab55e4e0e393deaf230b9c1984d9d9b2a0f246ce578f88861fea801d2a9200600923d0c6f30f415e362388e08af170ac422288acaf131ebc3fb56b786720f34b5b578782b60d8abc2d19d0fee5e0e45988ad06a60b3a1a6c729089a46741a686350ff55da6882871d2ed10d36158844d0fda22cc456834d2cc95e0632f821723b2476c8e59692aedf0f7cafd9408aa6f16b4bb7439b867211a4b95953707355dfe1e48e94aefb118421c51df888e477ab9dd73b236d5dee00e801702491d2e3a586fb0edd0e761e6839ca87f11bca1f561d8c1e58723d1c7a30b6a0d22bbcc3c92e555dde0ad835eaeeb192cbb657738882122abb8c73d101e531a7eac4611fa95dbe30f85ceaedb0f7c9b39408aed75cf447056a1ae7a5a82aefc2190fde197c32291c523ae1d142d885bd0aa603bc06e95832bbd5da6344875eaecf0d141df57658c9659b2bb1c73b10054e262519388aec311a4704575f833207ba1b0c36111895d7625496e12a315d6e3298e3eaea31e9cba85759aa3e2ebababc457100d5d5637486a4aea71cecb7b57518e4a200a486c41d23410d3e1ab834f121a0b3243dc44510f55d3e4079678ab9f1934ae7574dacc236fa1a8c35105994e26033938920855d2e79497499e4a48aab87d70f10f1477e8ef88e12e8f0f842444311808a0c42b9ec44f2e7921ee43a887b11a622dc20b834d05995d16236848aae871b0c139574190fe25f4b9fd1d11bd558c62cc9630ae2711ccb895233837a196c919566dacda4742b9ec877233a46dc1ad91aaae770d748d55739807e063aad9c4712b655cde3d79626a0c3033483095baae6721dc112513f809e44fab8fc03f002a063aa3fc1a50ca60e74a3f823aae1b1afc3de5673ace637241ee8df2ace70f2c1e88dceacdb25ec43e9408a5f7003400a80aa9cf3192c22792fb22890dc6a5d881c817739e48674033817600cc093967306e20fcc19a5615895a12a42e5437180660dc405d905f867e381e3dd8aa8818343cc7fe812d20bd02ee060920101752f8e704823f8f8638fa05dc0bb06e21174b399615103a201a05dc371006608fc8f380bb20222f8a05dc371047e479c05d80332e3e4044816423f847e0dc422e9615093a201a50ac5390a821344387423f80660dc4b0a80c108ba11dc05d971f142a2aa41a1842f066e202ca7281751c0e1fbc77391d9047e415c09387410a92432cb36812d2e323fd400c95f6942b381c1b8845d0fde3b9c8ec80c10066049cb708a15255e10bc1a1880b0e821524b8c966c817702ec1b8845d0fde00cc1fc961510162aa42188341030a48ac1c2959f008200240e98206ace7569c1b856158f760dc250ad6731429564621f82ce95c3197c8e24aa988ba58544054a15ab225c3211fc0f526be2854554823f15c15cc63e59176adc3007c00880f2ad3f00f49d8569d8b1a1c2c268853aad37116cb9855cdae1601041bf43719c965b84ae6969f07ea0d2c40c812706e25a74b4d569fadc25a7c711573182fa5c34a5c56e188a257341f980c108f65cc2ae6d6e12b9a02ec20155cda88e00ccae6831f01815b86b7097331e865cd640c90d6ae67030422884772e635cc424f4ae195c2196c8e25731863e2052b70c0bb2e62030418f96e0ae63030423b80bb8176388ab97c7592a01405e14d9016ae5b0aec06d80c4ae5711a424257298d861afc1c251e5889e46dc8f29144ad5f133cb5755cdab9a3632b57c65b2d5d5c9e0cd819719d9404e8098236ae4b0214442572389761732b90c2bb01895c7e4b78d1d07b62ebab8ec45b2bc2062cb864399a8fe0e62b85c37f2e1609c24afc6c90e8d22ee45d895eae331d6c3ae86a4ad2b16b430e84bb0b95597e3498746ab07070c0df80249c0f01140238384818300cc0938e0701820fcc19553a59ffe3fcc14b8ff0a39b1e4c1b4c7890aa10306093836900660cc4ad380c090a71cec7e243699c0e12741b446379c1234fc13c8dbe86d32494060c0c108a218da060ce0706d203040198e0707f2214c5f18231239a5c740668b8d011230b28e6c479024e12741979007016641bc89980430b1a153a5f1c49d2079214e019885323da4042060c0c10c6f381c1b4d7190805061eafb803d002603ca060c0c70c6e086470384790182411c0c38175093a3ca48ec96928183049c06386372e32381c23c9695093a401c5f18033018e18dcb8c8e07024e11e4b4a849d200e))) (q (ReplayFast.packedGroup 6 0x467e30d919e8ccb192c33291ef23554c06b7f9301047560ce2c59242a8c30cfc1fa9460b063110c39494832e291db63b68837125d60a61f09828b05f23a4b8a496992d21222c16c649164160ae308866cae9f115cba74969af5a239a48cc91912d11c8e3998722b0535feca2658278e821edc4055825887a5d1ac11c703219d608632786090cd1607e2238224b03b01cc9164b0b961615a2b41c8e909193f8e2308fe29ea70614b4147878f0e3d4a7dac05b1f69556e016955aaca71104b29569f82825a7ac0dc45507713cf601b8f3cb0331afcab35531888e54c2b90c11b2e4157fe3ad95fea07f00dc81f48af853a22ba04cc29d013144be032912e8afb138c2be4bfb80e22fea8c7c4a1231d4f0e3e193c29cc3191c73054bf80f252fac0bc45b2c82579c1c3536788824d9ac0ac5f1300d03063c496850cc203041948818b0272fdc3038bfeaf5f1854bd75803889a1fe2bf8c6470c9227eabf6c44b044d5bde3288c9eaca7112cbf855858886594a9c7c257271d4d9e9b3822685ab05c416a4fe58ca2193c67940c1afda5bdc3bf87932fde15a43c787890182600c3308451064a127418f849530263f94ac2854d2456602ac09ce7130253f9673883931fca2cd2c09c1850c3e18ac1a082070bee01e491281d2b023170c1c157b381fa5ecac07c46d260d603603b92a4a4bf11b492f4b4396862c8ab2ac0fd2ca9602e289862cafdf18f42b545fb8cb617ea060d7ef23520302c04c63b0ad9601e03c84deafcb004c00480f2a25344a43354f2b8dee1a92060c77f0f265bdc79580c12cd62fd2060d6f701823ff4879878f21fe141c5b74f2b8b1a1e3c7954b698c2a18445fb4b0bab02137a398d7e51616182c5b442b98d4a0ae439858058882487ac01d6f70cbe5b0cbf6580188960892bffd47d2a360a32bfec66d2ff742dc24657e58c265f92bfcc4ab2fef18f42b257f58c8e192463b57f1889e35d2b7bc6612fe2161ca2387892ded0d06006834102f25c2aaf0c45b2bc128462d88a10afe7022c0f847a586861e92bf8d7eb064a2062bf7c49d2fdb198440c87892d09572e10c95caafd71cf4b4257e9895a1a8434b87c90bf15f9e2208226afcb181c5864c498c223122bf1c6bf0d860e02bf0d1992e291ece22e87b310155f7ebe69540afbb064489042d58b620b52bedc6111c1d38be3088e2eafb3038c01254298a9a4c442b24a11868228429a8c6c928510b561a093508473194416a823896872cfcad98b42afaf061410447a58f6a1e9205dc0bb21415f560058009024957be22c95eeafa721dc11357d18882110c3048c7eaf9f0f1c2444ccb99960fac1ea8c92af9b110421f844318815f2e3f19034af93415c865812b20593f967f297c9206604a47fd489d81720a5c44e57c9825604b47f057c780de455602080aea253220411d4fe5a0ba408c0978fe4a243194416a823aa03311b4b14500d9ac62d5ca888c5ea01340348909019052e0a8c8045121a01a0a9414d9008a033402c14e9120a01b403480c8293053e402280cd155052a4062806d13122520a6480657c58c2a18445d55697a32e5a5abe1c6472c3d5f061ba85d292cb259424657bf88b6085cb09d1d92c2610e2bded1b109195eee3288906ad631cfc2c396b0adcb110cb72961eaf731c1c3f557b781ce08c2bdace9504795ece2399548999732541ec8ccaaf6311ac9119715195d5ebe3048bb8881319442368408af5b2374336538ba71612322efc64f0bbd09160898244af57044ca8f57a981d25e762c48550af0f15ac32285af2e315d3623e9248addb11b467c54af8332183c2399786a36f11cc9834f45a14250c48674805900a253ca4f8b74900b37ac8db975124064054191831d2e9a392469f8c871b1a36fc704844704be0ac41e5833904f252bc22b88050e060aa44528f4511a552beb768e4b0e5252ba8dbcdeb236e0f9469f54bda276230c9618554a93348d440351b7af3a5d4418e83231c9236fc69f8c871b1a3014158844704be05948db8e4b08ae202440387250f4e0b3ca4c94bca36f5994b2391b6a2d349a43729168af2f183c0cc9787ae224c1a901c65f08f2480aba8c94f16e95c9e3d39786acf74b0ca198232ac2f0ecc90847218e42585aae0c7252d61485e36687bc8f3b1e743de8689242d39a60178e68973f5decae086a4839359ec0e44721ae4e2e7a00dc01b068a1c82b39d6731a3a345c1e48d26ae8303ac0bd8232ae7f0ffc86b572583f24132b3dc01b002a0492af2c293214d570673a801f024951fe238947eab5f4804198546584f20f64af29464a9530a24af48077040d40561098215183540460bd979690f7197cb5a434f842621ec1a78228929f34fcb3d8cf9129e388c23690151faa00cc6f583dd087a121447088c71166363412f901129f2526c3d3872529514056b3d8cf9129e388c2368d3f006637ac1ee843d090a237c8cb81272ea2321c80a817f066a51d622f95c0a02b3c9467c8e2308da301498395af1c7d253e80a9195129d41860f59725046d40564a79015006611544028deb1a7e5e7c6c650159b1a392469f80331bd651c4725494f929e3f540198deb202a36324a7cc872cf633e47248d3f006637ac725864b20c23634ba0894f078e0fdc704973f0e061ebc19c897112ee51d48cb883502b656cc3f58e3f0c0a16b4b9197a78e2a) (q (ReplayFast.packedGroup 6 0x3d261028c929daf1efc76a921730ed227e7a49389113e3b5a763cfdd1f2a623c76354038096500aa14d2171f794e263e9924b9d4a3ef28f5c58510293d267518fb71da63f3a44fd2170f7e227cc3b4ed79d463b4c76acfcf0fa63f72769c7ef1e91026e14c809a9d4b0df48f5424b8496138431e8ea5227661ac37287150f061cfc2a394289d4b3a941254e938cee3a4a3bdc6e50ef53a961748ea392be58042a94e938fde3a4a174c54f05d21532749c78d10291e0e749913b0a9e1e0c2a94e938e7e1e442a8424b84963c321f8d8831cde139c736424b87e2092c77d84f51cbd2cbe3f78814949b492c73984f51f2d092e1f884e1008229345979743227e3a4c7ce987530e6324c036806b1daa3d3c0348ea50c7a10b4219809d040a092c7b44e9387e22cbc89f80412e863a4c526806900d601b40a28ea309ce3c32751c4e10c7a10b42198f8b1e9a3a8c769987305c6092c7b34b2f949a01a431e83f1165e159a749d8751d252cbe2708b2f192705140594b2f949a01a431e801907e21fcc3f882551dae2cbc7ce86c327121a92597ca4d00d60fc476a806d1e9e01a4752809d0c7a10b4219824b1ed20814abe424b84960f1c14d838f07762cbc64980fd1a1615b438087591a3d3b5e526842d00d601b4219959709e2139cc3f83c707766214c40842508663b5cc088ed2b10b10942198f511e9a60461009810b1030e3c14d8d22b0ff1094219957d040a0804c088f66aafb0fc43209881016a55f2acbd5971e19610e31e856cab2f293403483f109c218f43619596a7131b942b647118f061c427e5cf9d1d273e2c2718fae949b01042708a4d015d1bfe127938887e313841f886ff2f8e2936ad58435828a05042a843f1886a225c5268f8b07e2395674998430aa10fc65268897086a3e2c31e84ab04aa1fcc21b86cf0f423f2c7958f55227e39547db83f10faa3f1a1f8c34b06fa0dd47608f7303ca0a641f84e55949a225c3f798871f9d293621a85070a1223463f78909149a1f643e988d1242e3ec47de98871fb9293631e84ab04aa1fcc21b86cf0f421fbc7df8fb3310e3f7a4abc793102924263f88f87121262347c849098fb21f4c7b392171f1d1cb638c87630e591bfe44b8e7b0dfe242444b8e7b0e0e2932484c255086a39b43678f2b1cce093cc3586ef1cfe18f425587f3086e1e8474386d1009e225c73d8e551ce615144ab8e7d12961c6448487971d06502c3ec8e6a9cab140c73b85c30fa63a0a4abd86b0dde39fc89d82c1112e39ec2a28e7d310a4c8221ac4ab0fe61fc412a987f0d4a137412a87f10fe612acc3f86a50dde1b4431e84370f423cacbaa84f909fa140435684a109c210d47398e671d0e39fc2ad8e5505e6017c127988512be39f438c874f12a6255c49c88a30f2e09fc741829b242e39aa21ac255095610d4219864100825f1c13898a725c64d3c0ac802529165222c53c1451f5561febaa84f909fa140425784e10d9a628c739987f1f62010403780b1040a1f7c7b558a38d9a1b2435684a10ab6628c029807900f601bc72d8e671cee39f47418e550db2156473f871905e6629cc488e86b14f093c3cb83970d0e62964518282b1471a2426f86cd314239dc74185ef0fa63a1ac50c1452f8d5d56786889784aa1b0cbaa46f38fe21bcc44b5547a66a551c8dd589f80ae0774a06589d9e321f7c775589b9ef61f747b74f2b8fe61fc42558f2ab1334cf404b58978be6624ac4ac83f260b47dc98258938fe21bd43e358918fe26232b40c7f12d01623e27393c4b11b1bcc2f787c6a60b1ab49824f838a023e0a982c5012609485e3f887ef242d4c7e41e9259263e4a0290bc375242d4d869f59360b1171fc43e387c90baa0e2c975d2eb25015d563f987f109565d524afc78b12bd62263f984370c7a3e447c084ab0f41621e3c98f48b0db1f7c7de48d18fa661b42e18f7a805300a40978094913f1fbc7a4986c87e3026c44f88d107221fbc1f884831f9e1e4c40b495f8fe61fbc4af58858fe61fbc3b087631cfa257e170895ea81b1404a06588389ea14047c0587fb0fe3e1c27c8faab1033dbc2788f68b0cf619c7be87df1fb5619e3ec9866b0ff13f42818f82b0fb3eccc3dc7d91ed561e63ec8f66b0ef3dfc3ec8fdeb0cb61a4c325875b0ea13b427c8f80b0eb3e5c2738f82b0cb61947b75873b0e6139c2788f86b0e73e6427e8f80b0e33da40338f4ab0df19ec3e7586d8fb21f5c7b7497f8a4217c40fd897eb0d71fcc3f8825509521b3c35258698fc61f5c7be58678fa63deac32c7d91f7d618e7ce8f8b09d239eac30c6ad0d563e3ac1ac457306945560369154b0bf1b0c170826eb0bb1d9438c82cb0e594bde24e92f6b0b70dcc9614eb78db23adac2cd3a505460a7484f4f17807e3c5ac2bc57701fa6142c2ac46d0ca2487ac29c44d0e523982c28c6510c8e3f22c27c3d52e55613632c84792099612e01786b30969498e35d9262b09300dc35c8266a66701ac01f9332adab5b5414c8293201d611e0738554b08b0e2c44c92f8aaff00b4abf584385be44eab00c2df2c0161062ea9280a27b14cc89e52818dc64a02c1fd0a1216a0a547fa583d8076099a800c2cb200160eeb1c9186af4701bc0584de7af46379aac5d7e52b1559a6b34856ca4c7498c25c58398c2a19b2927c43d0e52493ac1bc19708e24482c1ac811100d) (ReplayFast.packedGroup 6 0x61ac89f85f31ed60dd47d887dd0faa0e422f9c7db0fc60e467d986e71f5d092e000913f07220dd42f985850496151c44f86d10f061c52125c001072217cc89f837506fa61ac12585270a4a14443cb80010a4a16142f9889f0d611e5e75c8f731cd63da4c3486f51e963cdc14e895e8da33dfc358c7e31f9d17ce2c288d1113e3f021c8c00111a20e4436794030c82173a1c8c8d100020e4429285f331363dca2f9c0010722149446885f311a21ac22f9c7df0be63ef2358ce511f8d0e46000913f084a10cc1c1818511a20e4472a86b130ca324c468824b0f2e3a243c986d08f2f0a945d581e930d91b46000986b0dea1bb41258e671cfa39fc14d87631a611ac63f78f7f0f2647aa1c8c001227e10942198383030a151464988d130d61b4412588970dca1b9c37583911cd63da47ba8f6f1ef23df47a584a30e324bc412788fb1ef61ac43cb8938872310cc21686e70dd60ef41c88e571a690e4631e86410bf2399c7438e6f1cee0e442eb8dfa9caf1bac37382991ea21f6c7af4e559f8e3dcc728c7e11f6d234646886a71e51216622788591d4d257e41e9845263d24ee31e986e921315bc468ce55000300042b782e88faf0c0cbf747d3840a02c23d0ce830fa61f7474398911ced026e0a0948880030004767809b0f421f5c7ce8ed11cf51f5e36188971cde14cc3bd81451da63e823d0c09b1d9e257c000824b0f423e047ce84a10d661b0c3eb9405242e3af47d193c511da23447d3878d0e1d234636886e50dce1bac7d08fa51e9e1c643cb824f126d1f5e0008583049656647b4842d08661b9c3758fa524ae3d3a3d0c09b2ea91b363f787931275026e04d86cd1d9d1e1e03595768d9b3d542ac8f14875b0a7402c8eb681373b3c1d68f551dae1b4c4af876304961e843eb91f70f0e026c30292fd11a1026e4af86a90002092c12a8909054a1c244a088991ca23e3c3668f2b3112026c7a64e5184964bf2484cf671ede3dec475837d1d711e1e767895f1eaa0eb43b186d31dae1e843eb91f70f0e1f7c7b392ff1edd1e1e76783ad0f0d1f5e36987630e321aa4125894312a61c24abc82a50fe63d2a3d0c95f0d52092c73587a112861c243ef87d90fc63a0c72d8e768f4339b44af86a9049647dc4ab8e5122721f8c75243ad9eaa3b5c369895f0ec61c64354824b075a250c4a091f71132254490b87f30f4239b47418957278a39443eb8e568fe74c8c73847a1a42e47dc4af86a904961e849fe8f4d1eba255c9e28e911d6a1f5e16f985a8f431b4c74f829d00b20a041c591f712be092c3eb968130963e421d6d2170956257c12587f3086e18f412a87d71daa1f747c387a131220eb47a895791d4a242276ace831fb655e41d68f5c8faf485c37c8ed50fae1e4ca144f879f7e1a9c7ef4f5580023bea76bc0011da2051476985311f323b5c3f18f689daf000405a87dd1f453b4e02087490c7a59a2752ce770a32628a74fc55b1d3d257e0008ea512be3e7a752c8971d4a257c7e14ea592be3a944af86a71fa53a967dc87dd1d4a3f42768c51d31413b3e0008f97112e3ebc76380011f2e225c7d784ab0fe610dc31e82550d9a1e8490b987c9d8f3ec43e987dd1f6662447d5400180020ba2760c061025625b275dc75f1d570c2c2b34ea380c24d8a581d24723d21b5c3b4939e92af00d425a45f38fba17ca000c0010c0a3a9400086050c82172a2f9c7e31ef500062f980011dae255c3ef8f6e92af3b5c00085f30f0f1a9c3c3489f8fde255a3c3c7df1efd000675180011e191a9e3c98ed28003000435686a930c23e1c7c687871f29000635389431282251c8fb884124963c6492c85f3113e092c12a86cd06fa2c0c0008f911ece3aec75585311cda3afe02d802b03c6025a755d2590fe61fc451e86a50dea4a1c7a64001849612d400093628d4f492c36b85f304961a9c58187090ec23b4c7944b0386fa1b5c2f9889f0496396c7be8f671d7200e425a88ed24b23aac58198931da2175403284ca9d571b5c262824b085a10ccc388f4b09960a742ea8e6b0f9655f41dd4e5b854a0a6c771837d0d9a092c3f987f104aa565c7438e5716061bd4c498e5b0d4a187430f81d913811a9e1258f7b1d820a9414d8e832b2e3d722f9c89f1d46092c75f92170be63f1c7ed86d730c20eb47ae86a712823aac760c7090ec23b4c7ee4eab853a4e2474146a7875a3d7403386d70fe2226492c84cb0baa1f1c3e586ed07163f5c97c9317053a3aac741853124f117ce44f8f211d7e1a9c2f943ad8fe21bd41d687c88d4f1e4c90b86410d4e17422f9cebf1d46092c3f88ed30d4e3b0436b8f550f8e1f242ea85f3075a3b1c7a68eb51d9e4f1403293ca9eab3afc76986f51ec63afc1258ea31da61a9c7608ec79d7e485c769806704964d8c47d91f71d8d3b067c58ec1278a23b492c90d30dea4a1c7aa50d38fe21f1c3e485d5075a4a047aa46a79d46092c3f8940306e6080c353868908021f1c1d685d5248a434c7c58e7b1eaa00bc8969280a48b14c464950d39d123d8c14e988a9d7f227c262824b0fe218f43208f871f7e485c7de90d31d7e500c34487c725221f22869c4c50fe2190431e90d3248a3d4244fc89f1daf3a8c786489f913e3a8c3c98ed6ab2f14c40a29154a8531f4c7699428a4af0ef414c92568f731fcc18287b89cfb257c73e557d808214c497153898a62))))) (q (q (q (ReplayFast.packedGroup 6 0x163c29d4fd188da5dca7e3c44324293b3ec0791992a812b160cc909493db27b456249fb9d9e12ac25490db21ce139c87a49e193c2614c4fd4fc38d3a007c21c8323057d3f06324844130a93efe323844330a93ad62548eb521c93ef63238fb988864b027dbc5c722113ec685b848894d7266ca8b8a6a9f333dfc7ea975c93b33e644ec49ed828627b27d5d44912553e96bd6897a9f470a548534fa18e76526a7cfd1f12a613e761f9849e9f33050c50f4f9782ca07ba440d237110260e27cad1972ca9271630a860913893e3624196869f1753e43c4880a9f0f1fbc8e24f8188c2515a7bfc5a10bd53df6073854e9ef70f948504f7381ce57827b7c2b1289d3dae3e191569ed346c4aa04f6788c61ef2119c0e704653d7e23182329ebb11441c14f55895212b43dd85d09ea313a47ff4f4f903a253a7a6c339079e1f0ca3f4f2b88a20fe4a61842706465c2a77bc0a904213b5625484ad0b993b4e10b91c487070cfc1f983829d770cfc1f9847507753ad625590f11dae139c8884e9da3e219b24f9c9a713e606644ec4e839e523c948e24e6fa00e0a548624779adce60fa2f5c4a929dd168e2f58e9d0b463a0c3bc86808bd73a742758e6f0d0220342f54e9d9d061a5c34798330e192ab613c8aac9d0713ac56f84ab0952162c29b4a1b943603f45404a8b944e03f454545eb8bd62b5a737c58b1cdd39f62eb908c9cdf13ac56f4e3388f2504a275ce331d3a13ac7418e7d1dae39ba73ece331d3a13c47418e7d09c21a5c34784a91daa437a74ec4a91d0612ac86c4e839c66139427e84f709563b5c8754e7d9c6612ac25490f109ca4392737c4ab095239bc8bd850322f139be27884eb22f938ce25590e909c21a5c3478713095243fc27390dc9bf700ec9314995895612b485146758ca211c489445f388fe46822f5c1430bd617cc2c28675132927be31389c78b0a490a4cac69d0d2e12ac25686570c8a3aecbfb4675a59e26540a185eb0be6161433a8e7d095612a429b87798ef21ac24cac5eb15bd1ac632b95708ceb1614255863d1e521dfc2b246738cae19122f9c21713de165c31f92ba8bd712ac25485ea828712ac2548dfb028617ae2f586730be63a7477b84e31cd519ce2558efb09ce138c76b8f0c8be71ac42f584ad0cea17cc33986448be712ac7698ed70be519d625686750c891ac62f584ab21e23af42728e6b221117ae71984ab09523bcc87290d91dde13ac73e90dc828737ec27084ab09523ad476b814321b2436c86f84f509e23fdc86e85eb0cda24ac8ce91ab0d6208143ef90c68d63006400886b08bd7050c25484ab21b237ec75a8ed721be13d47fb90db0bd605144ca45eb828612a425590d91bf63ad476b90df09e2437427a8ff7043e1fd41a58e6f20e605942f589c7040a431a737c023002208040c745eb86961a3c35084a906b61ef487041439bf63ad476b84e1003217ac27484e509ce43d487f8fff1d06433c73780c70286451499c887710fe41e4495897d0cda46ac1ad89949cdf37ec2f584e71d6a3b5c27090f509ca43fc2748fff1d06433c00c8011206a00d47a6933924a602b483c908f03aa052c795892b0cda26541a58e6e9e575cf48fc8f2a9e9b37ec75a8ed70bd6139c2748fff028a43d2795d19d23561adc25c4e838032004474145eb9bf63ad476b84e10956006400890e721d6140427e8ff921d217ac8648e83840a1ac60a280ac8bd737ec2558eb51dae43ac27e90e91df612a4aa886b10b721f6487785eb1d051ac66fd84ab1d6a3b5c35890ea9daf138434b868f09563b5c8738ed521e13b5e76b84e91e5643f4803868f0d2e44f2795c4e10d2e1a3c3c7870c9daf138434b868f0952439486d8ed58f1a1c32769c4f709c643a275acdfb1d9e3af43c78eb49d9f12ac2548ecf21b213b486f4ecf89c613e48754eb59d6a37ea75ec4ab0952439427190f09d6b1384752c6970d1e1c32737c7f50d1e1a843de84a9095a17442a9815b0e4a39bcb7f476f8e0a02343b781350e9203d4aa14e9f8c9a19aa748c25104a622b273bc47330ad39ae72b8efd1dfe39f487e4dfb95be37ec3138e6a9bf72bcc73b8adf1d2219b430285831bf53a4656f84a9125621dc8ce91451d4e031c39295da9cf7163c73d4e8781ea5382719ce871c6612a433a8ef31dde4712743c4a921b53a0e34b86a10f8d39de73b8ade9cfb19cc8e24e779cd639dc3138af29cf712ac32f81130acd39de735864b1cf624ac73b4e7b8ade12a443b919d228a3a9c06387250aa939de302861d152f39dc3344995932a00cc54b4e79aa7212acbf481c7144d39de3278aec9cdf47847534e6b895212b4b0a85cd1cb71e9c0ad811c9caf19dc79286770ce23ca48e24e55818e3946b338ea69c6712a48724dfb895212b42e5854d0a9e1e9c39280c71cf134ee2cc95f29a5f14cc9fc495f874a4dd24abc06d2699024609480909273015409685070129227e02b889e92131da469848ef80b600b493b48d18d5e1c2244fc02d03ba0a7c04b489783f25b223edc6590cf91f5622687290c8e1fea3cbc4552a9d1e0e35989568be717cc87f90f309da43a22ebc5d72112176c87745d78bb2175c84946d18296499a358c7df21d917ce2f990f509e2439a2f9c50309d643aa1c8c4e311de5052125c24b1a761c04697424b8e061c1c719400191a224241258fab0002) (q (ReplayFast.packedGroup 6 0x4600891950471007e04481348023007c00882390d3a1a5c34786a1062e2e7c54589a720c5007e10c865f1f0e4222008c6970d3a2604350868f003e2e7c3df80110aba12ac011801913a61c5c2b6865b156a072c3b7c4750fa1007e00889d31302007c3df8479043212ac2568717132a2ad4844865d0bf21fbc3b7499587e6489238bce5715e61c5c2bb8a9f1402262630a90e093030c5c11c401184720c5c008471793022bea008c9890d2e0064146871713021a3c38787bf149e265c55a8011093a56f450f4011949e1a5c3478019051a1c3c3df8011072602bc3128994932f0fdc1e0839303f607d476a47178f7e55ac38b8ab49313262411c8317003f008c00c8011003e4e3a4c4c989132e1a5c350956b0f8d265e11c831713121a5c34e86a10d1e2e7c2ae84ab132d269e2ae869709561a844cbd5030f8d26264c082390d2e1a3c18b870f131228bc5408703221d262e861911705e6418a4c4c9810d2e1a3c3878989221e1c0c52749899302290c4c48717155a430a4c4c23913020c5c34e86970d1e1a845cf899720c52606192823886931574255834887e3065c33a43498b2a15a211cc3f11402395c57982390ade0d241f889c51302276432489c1125621dca9889a713162624225822502b63d524d3ce5715e619244e0892b10ee53fc53949818aba12ac4d689a713021924a7f897510ee03d44958e9f0ad927661f89088938b162411c49c1869208e42b78e5715e619ac336864d0ca2181473c89c4932721dc49598388fa30fcc9fa43f1a93e11541a482390ade395c579868f0032004435091ed091e511c063815b04ea02ac4ec87d12e9e16643c687bd2c2a18141f8866d125e24b442b808514664b1c1e38993130254244e0499383e6023c0448992946728cc3d78a468fa3276400c8349293e00440558455091e08e48f68549018e28f469d880b0b8e13acab087d0947b1a5c347870e9457224414a82a322bd27664ec823893c339bc85949dd82aa10e24ecc56f14bd1f464c987d11381261604581368fa315bc51e4781ae3624aa1a4c34900221a3c138956b08f21a5c350865f234e1f4400c80230022007c900938f156a293c85890c305260a5486a972520091c5e1fb81b507810d26a62834887e31e4c88e4349a1120d244078f9886930d2411c856f1cae2bcc34b868f0e1e5314b7083f10f0211dc22b89d9093e1c5c515898513ba5bdc06695112f9640b238bcaf30ade1e04b7086970d1e1c3c0088271003212a496380af0a621c5c3ff855293b31a5c347870f07ee127434b8019262600443478271216644448628297149d1e064ec89f70ca21e044f04a5f9d6a297a50fc6970d3a1a843478b9f132e419250dc6092a210fc676983f11345266e48f860928a91e0632481432a1a29aa1f8ca0114e62a2c4ba43498032008c008801f063a4e3c1948239028a1a3c13883f10d2e1c3c52780230d42402479883f707f20d247e1476da8aa1f5211cc4ab0952266c11c876d015218ac29c476d8952286c4cd8fdf047329cc2ae84ab09521534392856901ea4dac4cd8e050eda395c5798afb2e9e2b543028239143e191c2268781152d08e657689d30332181411c864716011db672b8af30eda15dc56b8f7d13452b5e749899b1fb6157425584a915ae3a0c29c4ad79cae2bcc2ae84ab0c0a1594702936b0ad2193407a8ad71da71924500476d8ec2266c3b68e93133613842ae868f0956004425490db21ce43dc7698271214d3b4ea0a88ed24b24c5c09d905c9d4b18545794a3d947a395cc1c8af29337266c56f4a3d925e215ca928a3c9337266c75289fa9d2712a42a7499b8652266a741c1390ad1266e7ed83f11da61934254854d0e4a3df456f84eb0c0a5d3c72b8af3133615cc76b89fa933726244cd844d0c8e20cc3fd4d3b9cae205256bc6691252465c8ab89d287e3157425583f12fed2b563c28d3a87e30fc42758a5f8b062b7a1f8c63d22f20fc47498e8287e345ec8bc87ef095204fc1f88ad50aa6297cb704ad58d3a1a3c3c5874694bf47b42a48f1087e345e42c1917b22f204fc25487250aa65b84212801907e24ce424743f1895245e43f784ab07e2297c56b87290b0e2b528bdc63d0aba550a8bcc55d2ff13f0e2488497063a3f0a8abca2729c22bb272bc5a31cae1574358512988fa4132876c4a9095a05fc2e850e19d3a54c22aec55d095243843bb854ca1c3161c2ae45f3822217ca7bec4a91ef92bd6236971493ef27dc0a18af4a14753e47eec5c729c93f5e3878fd69d5711ac245476d8d2e1a3c2558019002212a4851455d95f61a5c34e875f0aba12ac3b686571d551db6870855d1fba18143a484a915e615dc2a687250eda19b2870c6970d3a1d7c2ae8fdd0c0a12ac25489a3022a159c2a7865b0cae031c07380e915e62bb45398a012746112c32497d312552ad655a87c315d9434ec528902a1471c3caf6455d8b0a15723b7c4a9095a4d5c2dc85d087e30fc4c31455da14615747ee856f0b062bcc302866d125e215c41b89a315be2bec3b78a4ea14715742b785930b1e428c869881b1d6a2b7a869c7ef15be471434b868f095612a43869550a1471a7434b831d0ebd42265808143140141e68e7823c9fbf12b425494ea9fbb13ac56f86970d1e12ac25485830e1e14da7edc4a914375b842a749979436265a7ebc4ab0952) (ReplayFast.packedGroup 6 0x468a56ac011302d2b3600895ee8573004415c47b380221eca55fc0112bcd2ad60089612955b0044bdf4a9f8022526254bc0112c812a46008978695170044ac14a818022400a38dc0110e3529ce008971894d700449064a5f80225622527c0112d112936008935e948f00449544a438022525208bc011022d0a3e008828e947b0044aa7475380221d4a519c0112a59060e00881828e5f00443974a2f80224812513c011291528060088bfa93f7004490949f780224a324bfc01124691a9600886a4804b0044012493b89f65052412c6d900b20a7c0168825050224ec1ed809692771abc891883e904b0164357829f005a226c4509219108209941f380968133016404c80c28f9f13b49cb8ea28f7320544a746f380de145c91584de8d4f04b493645f78096450a1dfd59d281d0d6e3718067210a483c46840639e52018c49d87b9077e209435387a10002109431e842d08661f3c37985f7302a0ef4377856b12fe28042e2837f0b860d6c68c46f38f9e10b421983bb0de627dc2e189fb1f6613e47c849fb93f613e4c3d49fb8b8661e24fbc7cf085a10cc1dd86f330cd1f3e2198a4d0df227dc2e18043085a4b8c1dd98670fde1f2c4fd87cf102a0ca430f80b293f74b4c3e5482580c624ec1df87a11a691e5e8c58d568dbf00443cb43bf93f6018c3dc86df085a10cc513806d27920efcc2181fb1049289e0318a2f144e3ca449d87b914660d6c51e989730cd28f60008433084a0dfc1038ecb17aa397c0eb8eb094670004219842506fe1b7c37c87f10fde1a9c3de85c30d8a4b1c0008efb1dba397c7798eff1e2200b45814a2f80c624ec3dc85c73139289e4fd8f2900c624ec3dc86df0df2289c3538a4c944f10b4219806d077e07ec94f8c9313ed287e03681fb077d27ee03187b90dbe0c1418198428dbf10cc21686f7302a551a1dfc6df077e0a224a2c02d00ae025a3d0c001128a1e84799494580020a8414d8f2e8f7324ec03187b88faf1fc43f786410f7a1b2c2e647b99e0e1f8c77547a185420a5c7a5435b80021e847998f4106b63aca3d0cec306b20d7475c46cd80da4d3a2bcc3a124ea00a2061c0592afd018e79486cd0f721e8449d80631a6a000414e82a31e5d018e031893b0f423ca43dc87d71ce6399c73f87670002398c14b86d911a225144888e73093a1f3c330857880c724ec3d08f290f721f5c31e856b0002109431e842d00d2274c09e849d1d9641347718eff1e2a3b7403180c30ece1abc14b82ed1d6d274e09e93829277274c78647a193a63c3479487a1093a24ea3d0c7d713f61e842e18a019402141c27c8e6c94033e0c73947a1949a1e842838ec693f718f493c856a932f050417147d7893a1dfc4cb47b99e521f5c3bf87b893ef61d47e547d7afee1f5c73849f38eea5da24f6c0011db906560ca870893b34e7c766894293a74eec79449cb8dee60524e2c1532396107424749c188da11043249639044d26f61ef8ece936716b430d85ca935b4ac42a749a78aee487a210c42f08420dfa4d1c0b92681265e3f788169303097c16847d18022035cbec46a18022037c97345eba10e3fd40eb90708abb004478b802501a6063a256c4ad17520f845d344ad87ce0fb468a44a9801a4b621a4c58f0a810a361fa9376828717748744019887a5232008c0110692050c513846d1cae2bcc00c84a9095a53ac31586a11401004672b801115be0a3440c881d0aba3b5c2c389fa8abb15bc2f541438aba050c3e88b008abb157450047d184321fbc57046a18692110425484ad3076056c2e6468f8882613a2d1c1112a3d1576a2380190d1e1a841178f6721d90d260088acc8033006457985a31cd60064579855d0691006600c86611d4a274a00cc01100322b32255c5772ff9006600c89d316020fb432397fb0955006600c87d1126a23a49d089d28fa319b42b785770bd62bea358c6471f8d1a5e40e8fd4895715742558696803300644d146978cd219b4326856f0ac9169e2bb866c8afb4f1c495453d887a0f7c24444eb8cba17ca00cc0191cae2bca1a4c56f0d6108e640b945a803308e4330801900222074146401980322b7a11cc01915be08e4146cebd1d6908e600c823909d618b400883490f9e0a321a4c55d095615bc67a428d895612a476b9551245508e62ae85a90d61006614680110032207400880191efe206200cc2390032169c2ae84ab027a15a211cc0110032157434b868f0e1e4464888823913962afc1f690d7080a511c49289f684731d9c0a290fc803312ac254801921ca43c48038349095612a42be8a3d047214f22bec4ab095228f429d4349805e016c09387610b4e15f487e401980320a343e8834900222bcc060881c8fa3004409384ab0952431c8648ff521ae00bc02d881d0ec2169c2be90ca86930d2400883ed07ce2a421a4c011137a0f844d9423980220a3400c84e10aba12ac25485a70a5e2074888911921ca43c480390d7054a00bc11c428d8aba16943584023853e39a200cc0110aba10143e885a700321ac40608af280331f442d3855d1c0a004420284030fa2169c25484ab1cf61d8419f83c7024e157434b802300321a840e586b10692045457987c7051a511c49290e521e243f484a83c51fd627b4bf8896d13e6119c9b347d18d2e1a3c7eb42398db65082008c239064600444d14717acea0ee234ec60b2a15))) (q (ReplayFast.packedGroup 6 0x4226b7f815b233d3a963078ea4a10b0334110505d8c8e5b92822c0fd150d2a8e24494790fd126be4d78a8d15460f7c4db503985624992818c6990d221c3a557caaf0e522aaa817c47908ae4762801c1fd1e61400612b80170042096c0e59709039d3faec2c93a5217a0a548554fdb8d321a4412b82552166431414b8295222244f4803411da166435c1ab811c9faf5d144ea4fcb8e5228124fcc9f90e52277a579c877233a2bca7e3c5450a8e3f627e1c7a706c53e8e2368a22823b0d6408e4ea58ca606647524f99801e00747ea80f29377111cbb649af935e0f341e489ba935f26bc1e98a8e9e33085c3f7846323b13b76007801d091e03ca736c81d101129a63af93f29463191cc1049ab94aa1ebc534446594aa26ac0b289de84c329bc525826108ca049c12b800f04b6095400e89a501e6085c518847508aa4f441dd91d90f0e5b9c7754a31801e095c00b825b04aa0cac19a847b254e0ef451890a12dce39b405790ab0b32291682487850a9928c619a800f003a03cc3488257002e095451896e705260a844aa878703f642f48d794e521761e3c95687e1223928c612b825501761e3c86b49a584ae0954814902b052640b2130c465024e1a643488257001e005c12a8261205240ac4d28297052a40d47f09097209244f4818902f072240ca4d2c46504c23a3474789a5078e049c34c86910d46096c516847b051e28c422b8a37066a479c4ed903d1cae20343248a3e94632694516847b08ca098474783c714620fcc7cc8a36946311941308a31148a1a4435187bd0f5e40e2130c9a5078e1194093869104ae003c12c86a304aa00740798f191dba1074115846308b63e8c51b8a2d148a28c47e182610f7a1ebc86092c5091a0cd43c9877f0f1e23943b090f9062a443442b80f50262141c1d64fc39462291434886a304aa1ef43d790ae9f47049c007801d01e63b7422d846304563c6434880170d46095419a8fa31f863fc44aa80af0f7a578a7e1c25504ae427c14e90ab0f1e42ca7d1c127001e00740798f19066a3b7422d84630456095c7e18fa3052a5b427e1c69104ae005c35182550df20a5cc2c8955040a42ec3de87dd21813e8e20281270d321a4400780170d461ef4af180af0e263ffa76ec127001e00740798f19042e1a643488257002e1a8c12d8255091e292c195847b051e3b7477182951cbe07fc4aa4f19842e1a4412b800f04b2005c351825b04aa3c624d2c465024e1a4412b800f04b2005c351825b04aa007417689a501e6085c7d18f1988ea11541fb83f3087202ac3f78edd1dc6397c3de82951e3228c43d78a449f47049c9a249a59d1e3a347f5832a88cb1194525478b8ade031c91c44659fae29bc7ed80cd018e049c12b8255134a0fd41fb832b066a11ec2328fc7025e3e8c3c8878b30b2442c16590aa9f47095c12a89e59f4642e2232c127001e096400b825b04aa02bc0ff8599045a11944f2825f1f0a3b7421c4f859f0a581a232c599045a119439d8550934b049c007801701563f0c2028475092e26940448e5f1cba47624d2c0c723da26927e3c25704aa4e947f8878520013f0e06680c71f8e0fcc7e18fcb13d53fae23a8fdf892e47627ebc127001e005c12a82572dce02bc0638fdf213e0a6c7eb90aa9fbf003c00b825504ae5b9c05780c705260a8485e8fd7a0923f5a7edc0c7024e095c007801704aa02ecc1f9049015e3f5e299854e9f87120c7e38127001e005c0558fc29f97049c00b845b29725a9c7e1cfc3200d3f1e063825704aa01fc04496e7307e0fd4af089a49f87095c12a93a50f1e0cd27d9ca29019a276a7ccc01d002e003c12c8aad024e03cc12b8255205a40a48158e8d07ea4764055845d1fc20a545228a292bfa276a4d2c9a5019a26aa1cec33907393e463dd93529f0f1d1440a4f83826a216c3354b6b80662daa754c65b099e3aa27bfd70f2dfd277623c86592dea6134ac382190fde115ca5a8811093e0bf44ee4e959d2a08ea7bec4bb23f93d9e32c94589eab11b4b1a96549e9711fc96f4723857a1c8a7a0c6070ae619b2799c1990c1644822e8c5ab0ba13cc608993ac9e5f15ccc1c4f1788fe3ac278ac191046d3c3615191109e0f216c09a4eff8c1619a277dc6570b0a19fa766c45504623b342474ef38cbe3b5e8d096f514793b5630593a29da718bc11e4ecdb09a39acac34ecb8ca25952763c4432906122a2ded8270fde086432f86450b5e15ac2b38ec70e3a16f44054ec78ad6159c38e854c9d8711e4bc04ebd899e17ea286c5dd0a193ae639296849d6f056c43b96fe90e707cc43984889d6b465c3374eb3887a5dd2758c65925be00448264ea588da3a7eb88823a9d270fb42218ece9d0721dc8ce96ff23861fe273fc4fb0af139ee1d595e89cf300b414a8059234a0a02739c0a701420092737d32725a939b614d93909cd702fc02280109cd3468420e82309ccf44ec9a885549cc70e1489d85529caf57eca7f4d3b8cb2118c24782312a5e4b7c82680bf002134560b283df2bf608824a2c1d712892fee35d894524ea411238ec71d0dde1a925d4d0fb20c604b48024ba78aaa4acc8534b0388865d12580c87512e22bca576c64b26ce2bb442c4afb897a03b42a74af3a28a3a9c576c0c70e4a3f62570c1af03721f42388c6bd0e212b7e378830512be0a2a56bc6ad0da61d8c9c940118022) (q (ReplayFast.packedGroup 6 0x96432d922b28d210ac7508efc93b7088c21f89df08760ea456d87ef0d321a4412b82551faa3e8c8ec870f2b4a276a547c2231f322a3c4e08a22951f088c7cc825904aa031c06690231417110423686511f82122c095962884473e647708adb04b209544f58a0b157a19442bb950f14b6118411180c71f8d088e7708f990ca22b6c55e857713d6543c52d84610c9219ac495887704b609541138223088e056cad18a8ea053194476585771075408e8cf8a049fbb049c7708adb1fba3f541984fdd87523b8456d881c9f330ea45774adb95b60c6c093800f003a03cc4294adb824e1fbc007801d15b6214c0798f990e7a475c3c982190a9a197c9184adb824e5dec7ee8f990efe2b6a7eec1271dc20cac12c825508c21cf41754ee1ae9e3b82789c25704aa40a48159023206a40dc179829714593b867898f1908ee3b82737d1e7024e57ac7374f139dc21fbc18b8127001e0074079845708ee476434c869104ae095476d8e8d1f661c3cad04ee1a05e288c8178ee1150e049cbbd80fd092a4192770d02f024e5dec22b87ef0d3e1a6412b91d90ebe2a1c7708e9905e63c4a7c5c441307539bea4d8f9895b71cec2c38699002e572458549e7818200ca3e4c9e7019a295a33cc4631f151196324919287531194231908922ae119478c91a5075211fc23d89b708ce123446f88e3232e021433c89ce8eaf18843ab46798d461a643e48ab11446065cad9823715d203d4b7c8adb0c42162c1dbc4cf1cdd0ea61d490f908c90ea68ab8483234a468c3d384651e321a7c34c875f0902273c1f68af7091a238c41a8fdd0cae1efc1d483b70fca2594302908703be19e42b7938b208a288a33cc6f90cf21ffc8b387690ece45ca7eed157090646942328f1908ce273c1f6848104ae3f741e08191091a237c8cb8a232c422a1a7eec4650cae468c7ee846522ae0f1c543848d11ca215c8f3867b018e15bc09980fd1445468e8ab848308ca049c8d151c38c4260ca8d2d18908c9468e7f18330a2af455c4088ac8a2af1194a7c8ac929664f424d7c46b150d11964fe91431df620448ab825904aa468c8cf8021001e063c13083ff135e40b483880cd08c9468e22e825b04aa3f644e392070ffe17141c34d15888234528cfc4611f8d2a8e3808aa2a317124482b502f84321fbc8175157824e003c00e80f322171d148eb89c70b0a170c2a650f9824e3c6423184790666422640696789f8f1d141754fa3892a2072571c5771f46196c5714fa38ade15aa569cecb01fa473a321c41d04b2095432182eb02822b4a75bc1fd0805190e7d184951d6e15bc2c98145232a190c51b8a0313b63f0451f4eb785ce3adc34f8699124e125434c8569028e005c7e380a909be518c40e4fc7828e15a40078017016214841c4881c9f4711f41738eb70d3e1a6449381b7028a190c52541b7a75a1a6400b8021028e15a40db81cf0152137a0dbc00f002e06dc26780b09d6f04f456946438d32095c12a86431fd52b4e34c869104ae09543878feb1495298e227864730760d74b724a5d84ae096412d8ee1218a3b8ca0d49b3893a43124c8c44f0916239c46e86472dca1e9cc1d815b14c64e8c1de86052b722972311c44f0916238443b9145018e239c46e86472dca1e9c76387253076056c32793a3077a18142e9862309762b4a311c9a72ba226421dec6072745071e1de861b0c460ef44fe8fa315fa26cc7e381c71d6e455c5374eb784aa2ac422084692e563adc86341c7838e26de1f683d5136d071e12b825521f21074b7d81c7234526ce31183bd0d22003c01086a313662bf47d1918b13f93f3684495409f4727f41de8afd22163f3432a85ad0bfa071e2348fa3038e2ac2885c3c708821224844d0c711c21e9c8444fcda2162bf431183bd13fa1a4400780210d4626cc1e384830d321a8c40b87c907521a64348870f001e096400b801d14962bdc8ab870314de3f3c7e684591569442e1e389fd08821a6435187c922161e9c57e90c708d6455c543831b14dd442e1e383bd13fa467c0ad8afd2bf65bfa7e3c623077a1a4400780210d4626ce3de818f233d188e1de8623136616b40c2910b0b9926ce34886a30f7a188c32a89b31f8e19ea844c8772111468e325844109163adcb72519988d660c28c5c45921f145f657988e0a2f75ef4490517984b609549a351438c52271a75bc7a711c23adc1c251238b3e154287cc25b04aa0e0472d837e877b27f48a186a30d321f1c57e8ae92246095c12d8255078e0fb41f083bd139e43e454d51238c96096412a915714de45e443b919d228a3a9c48f80c70e4a448c54d51798882095c12d886d11c255042448a2308ce11aca2883c5150e273c0c8943d0c1e07c44cf80891495455e32584411cae267c8ab88e12a821224511846b287a2a1a8abc64b04aa21dc8ce96ff228a3a9c8d5891f02b6031c16587a715360e142468f7d07ea239456d89cf149622a4383808f0559450e35186990f8e27f4220825b04aa2bf45748ab12286192c23487c30d1e4d9c42c90c711c21e9c3d7887715365bfc0ad838708b229bc16590b0a2870f5455847db8c521f6ca76928ea2471164175510d84ae09547f5510b9f8e518a87cc41d2c893da6323844307c23da448f50f7a3de6082557caaf14ad43b63289236a18f5b6c24447e78c1e1f0c3f350c18ca21854857c6470cd1) (ReplayFast.packedGroup 6 0x43bcab991070b8a170c83d911b03ae052c44942c9a15a43ba04cc099221e0b148028295005a0b241d685150a5243bc88395732126209483d88af0baa4baca17838b03aa482c32e938c915f026488782c5200a0a5401683ad0a2a43bc29491072ae6424c164882520f6053c02c8f1d1e4222bc41e8029012e40ec0ea927712664a940e7847d23b122be04c910f058a40141d6851521de0b2485648258132443c1629005052a441c02c9360875b026488782c5200a0a54164802d00b23c747908b31147204bc81d8049017e00942d886450cb646b487790ad107a223404b9277220e1714185c5c320f63cf488d42c98d8213bc28290ef27b6441a162c069027a412204cc0992076012409d854b22261da4162900500d20b2427080ae859301a409d8049052e1b643578709128242b48f990ee858b026481d813b0a96444c3b482970db21abc07a8f1b1e3a3c8478f8059005a141c4129579075a43544a18941128e0bb490c88991082020c1328281012e0b24162833908de231445688af119e238479c839d090a43bc0c881df033601d412391070922144c2f28e0e813303d478d8f1f0616401402c8507025e252404c430b852e1abc034813d248e43bc0339293222e0c2c967852b220e0a5c87780670d5e4a4c88b87e321aa4f3488f52cf808602ba941c5c30fbe446a923c043027a01a48f9c517015d474e88b90818ab243ea488c559222d242e0a581d911251d36a0a90e28d53172488d4379912a23d4a0a436d8d521d3488d953b28720de41b690d52b9a1fce15290048e9b1b4c35684a10f52242c12787f321851aa61be943322360dcc3ef90d489631d9c36984f90d5a12c438c88ed12a21d322bfd3c9222e435415090b1008256ac88985370a5614c487190fb0fbe446c1be937906f20db483d95cd00720b0492391f30d5114de3f19106893301b40209022834f438c35684a1220e1be42708f1d1e421c0c3f187dd223e435488d849d016a42c4126803b052e430c96790630a6e14748fa933527c643ec849838b093201740ea81ff20f650548c7814b11da23c447b8609105e219448881a70afd14de37c849d259e418c9e4911721c6441c27090ef0a6e4c5c0a2879311f642048fb9219058223ac8e9907b06964a0a967c13d27020c0c37b83330f2614da962c13d255b1f8c3ee911f21aa446c3c9849d016a0cd485892a985823a5a953c7e321a94a662bc802320764a46735907aa51b01c403a85d6a4ef07940ef907b1cd6424a93ac63b24725a44b91526d8b5e191292ec6470f5e497448f52678a9a130c8cf526587ce1ebca1b90bea4c7118c40552578d7e1af44015253805e13fc9ad524b89fe5092922c6e50d864d5291ac6b504c657c4c2e5217889a5ef43fd521392563b52907d53123e23b52906ca8b27bd48162209214a3fb0f8455e51f9888658d28f5c44111be23848cb88770cde076c11251e98e761684c23439b887a0e6a7c8c61f1f2126f621e89bca28300048a045f7800217da25cc03909711cb6152989e8d531aa439646f186261bc278cc001280d1e1e01f87869a773c6469d499588ea26528f0c5350d993a8e2768ea2a3a71aecc1e51cf86ba61228e5c00125313cee0008f3a9e7f000479f4f4780023d1a8e2c4452f050d3e225834ea34b5bd4b0c51a388de51928cfc2192d2545ce01c937e8037086c00d439b87920e6a8b3c47d2bbd455e223973aa1f311aca7b46f18de25ffa15cca5f057142fe2229788a1130f6ca21504587b65872521c699148540de00093c0a06b1134b32502f88de595a811c00127ad3f7623896b69faf12ec054862b06913f1e2c4922b1046087410d84db0fa200947d8c4c30a9d3e8e2c495808d3b1a74c074f998b5a187475e4efd8fde3b8610b922a9d43118c8eb874501e251d41be95929cdf196cb974aef88c657aca4d4ae38aee60e256dc6471a852af67d8866895570d140d792a6951f1fbcbbe4a7bab0a238253ac257218a095485982f320ca0c9c09e813b027e401c81e90fd052a01644a48a2922220b2c3c291148c471d84176869f0d32188cb668235244623848ce88df232e095c862846b05da005c00e82f320ca08f4092862f027e5e3c3b290fc8c471d8412b90c51e4a3ca4235848305da1fd434f86990ebe446417990651446044c19891952456071c4fe8ae90c462bba3e3c2591e523c9412d843904aa115422889e314ea125c08e442b88562a1c35186990f8e447c12b90c5002e008423f847b03a642541cb8ab0885710b4215922a94ef29dc50380170042074c53d81a52129285e34f869904ae431449390be93eb27d424a869913ea1a44525870f08ae1fbc12b825904b6095421c849d2abe3c224fac4570fde096412d89f51e4a10e24fac25704aa292c86290b30526124486b49f188da5dfcad94223933e088c7708ac88447088c7cc43a987920ce4bcd422384460ea4a7284630e7652ec2c3968e93bf474c86149db8cbe54521d4c22313b60ea4a2549db94de09844ef82231e32119c2318ee1024e5c5446f9197075239bc4ed8307061215dc57189f1142d0ea677083a9103927c6ad98aaa93bf088c78c8ee10752049c23f94fb13b7512c19842239fba48041118fdd1f322b6c3f78a8f13ea27542bb865113b63f5c8cd88df11ce03d48cb88dd0cde19b40c8860513be18244f849df84ae)))) (q (q (ReplayFast.packedGroup 6 0xdc03e910f0b8a441cab986e321261a9c83180711049099e35c802d2ab60d6414f888e80fb00dc2e4911b00fa05ae3ee910680fb171401bc16b006e435403e9283221d00de03e910f006e013e36b853721dd00de0b5807d221e41ec78e8f2104ce430c1399005006e00ac858804f0d9e4f548a09023227209c4877807300ee40ec16b84f520c6424c56f812903ae1dea01bc267218600dc03e910f02d609cc80282a320f60c2c1cd8866806f099c861816b04e640141d39285222e01f488782a3006e40ec2a591130ec641ec468839b12850e9e03e910f054641ec0b5807b00ee43bc84984f5128a20fc1cdd21909d909ce021852b040a4eaa01bc0370736446a01bc267218605ac03e910f20f63cf44468865006e09cc185c4e109ea43bc8fa933523764c748494037a0f63cf444a8841049a099c8618037200a2514040911f2126075424e936484cf093c13390b100fa443c14b830b006e40140b584f12076124c02c807d221e0a5c83d8f3d111a2254420802921f60e9c16444f1849e099c858807d221e0a5c1858037200a0164357907b0736446c79e888d112a486444c8841128609fc061870905da049c3b0911f093a5e4488987690a8e43ea1cdc5c302d500de83d803702d6010c29585c324f2081494f80b1132e28ec88d90632126014c81d8f3d01721b42185c267216205ac03e910f061609ce802804304e50c2e03e910f052e09dc02c84f50a0e43bc87d85590616223444c839b04fd0c2e185816a89db3cf4249c5c322350e9e2a29113074e0b2c2a3903a874f01f4887829720f600dc13b8083111a226413f85590737156c4c5426782d601f48878f1d1e42013c13385b704e6401427a850721de155c87d427389c208140588c9300de43ec27690ee84cf013cacf86cf04e205ac03e910f04ce0a74802852b2f520b8a133c04f0d9e09c478e8273206e1244acf9113227240eca05911b02d601f4887907b04ce401429582e3040a324c193890921f5099e355911f04ce020442089470e121d843b490fb0cee124a133c1d503ae100c1d3909282d701f4887910709e243541cd807d221e099c87784f121aa14dc883816b200a41ec0158f1b1e3e1abc15185112186016479b903f107e20f40c8921911320824132828106960e2c1ff849d223d144603e910f02d6401415186af04ce43bc27890d50a6e41ec88381e50a1200ac8fa807b212608249428bab1ce2015c88b8511060643ec5d485e88a6f1b6436990c3222e01ec94244f180fa14dc8874267a0f6441c0b5900500fa443c284805b04ce435415288f91d7d099e03e910f20f6441c0b5900504ce0e6e858804f28161b6a133c3c700b61b5c26281e50a1200ac78d8f1f0d5e0a8c04b883f107a447c90c9259093a0994ab18b610696175c81f90c307560ff20b5d10700fa443c83d8043118a42c435784f1113a43bc36b87e321aa447c499849d11f623fc481885f243221a4451839b02d6424c0fc93650806430c1c5829725f105ae01b824d029601940ed85d926b244bc1c580b708060ff4054834b04ce05ac16080cb043e03cc81d439ba20e231485884f1113a43bc03e910f0fc6435449988ff10d223ec42f911f093a41ec01b804325d2424c2eb85ff029601940ed93591c1e34b40b68297073524ce03e910f0dae010c5b0909325d244cc293813d119f43ec7519062913b2314858807d221e010c28b806f1e3a3c8405786f3024e04f40a080990dde418c81d90c3113a445a278c04300fa443c27084f10a0643bc87d806f028a02ba462c07d221e441c95380b50db522be94390c28db71f7488d4099a45646ea03ec09900fa563c36d93b527cd1dee9d991168db71b049ed46a789de1a9a03ec09920c61b0483d8f1d1e42441c03e90051f12010c296893d21de445c25180610db614942a38f65028a40ec86180af006202e4127806b2126175c0a591248a4b3c8478e8f89276d01f6883809920f600ac0f2807d0a49024683180550a8e40ec048883f2432098c2a291128a4b418c36088af0f22151c292877b261240ec88b90ef09e64ef2457d06300fe43ec5d48505075a43bc984878f223d0eb602a8093107a496494393b321864bbc88b407da0f6441c0f2802b0132418c02a807f00fa424c03c807721de430c27983ad17524a2a1d6c6c10a8e14943bd903b277a445a03ed07b220e0794015809900fe0644104807f220e0eb48588893218601f414a86e90a2a2eac9fd850521f5224e831805500fe1bac03d93fb21de175c5d484f3267d0eb6004807f220e418cb00903b02520eb403e85ff0bae1bac58693fb028d0eb6b00959f0dd24fec2a84099a0f60264004807100d201d40399093200a43bc86181d700560eb4858926f2e8622bc883928d09e6224c9359280915f14a42afd3bb223d026604c90b1009e157c88385292b3e58047e287148abf3c8478e80992162157c8778f192186013c83d82c5200a00ac0f284f324de5d0c9f58893ac0240ec02c8f1d2aba024c86a8127025e40dc9df90fa8abf14547b64099a0f6026498d90c281330b1480282950abe43bc28a85630ab6445c87d8099027640ec91a956f2225157e1629005006e3c74790882521f6224c45784f30abe441a457c29525e9224e0f2958f220d209637182c5200a0a5404c84ef28410eb61629005052a00b403880752126) (q (ReplayFast.packedGroup 6 0x25c04a910720f60754093804b029e09cc52381c884e7008c858803721860a6402c807f17520524297924480fb00dc457402380fa008c41f8267a3ee02da120c55b03eb4a1c8774149a186445c4c593ec816f00b43a64023806e430c02c802d21c601f4011907b053200bcaae889f220e424c96e90ef006e430c8a593ff0b8e446a03ec03721860a6402c802d21c600bc27084e909fe13ec877910721f61ba496e855b0f22424ca00838f22364ffc446889904f615644c5403989d23afa01bc02d21c600dc83d807d200a07d401c90b126361e448318055016e43549f88022816f07d43c88039216202dc03e9005006e41ec91382733032424c479911b0296218c7d64039807201f4802931b2c02418c094903a807307d405b807d200a00b4871803720f600e498d879120c60154120883f23ee0522120c79127e2024a0fac03720f600b4871807d200a43ec27d81f5016e00e498d906300aa024c8b9883e83eb4c6c5d440b780fa401401b907b03c6075c86a9227212501f601690e3006e41ec01c8f1d239601b4858922d05da01f481d931b20c602e469790fb02564f2488b80b701a20b2c889957509c2148c4d190ee816f1aec4258849129a23c4c2e83a122261384aba407d80da02dc98d807c816f14ccac6407da0c600f487d807d016e43bc291969e816f424c02e802d21c63c748e590b10d761bacb5f838b00da00dc83d84c509c607d488385350fa602dc05841f58bae463a05bc03720f61bac10580b70a6a4b8488d407d807a00b48718f1d239642c435d86eb2d7e01b401b907b284e43bc271807d247502de01690e309c64f1403ec8ed24b24c5c030d3c9222d00de3758257005a3c7479080370baa02dc030900523c201b4b5f803f2772441c916847b0bae053c0fa8787285a0ec40128a0123420aec31d8439018a0dec2ae4061816e43ec01690e31e3a01fc01784fb0482424c02b8061216250142fb837d21aa01cc88d81dd17521adc9ec809280c30904849802d21c602dc87d84fb00fe1bac78e8f2104ce435498d9063175201f414583a5073e55a48898061222e447c97b93492799099e01690e309f6077414f8bfa848302dc87d86eb04ae3c740a7922700ee590c86a85f705da090485882c521de4b7488381e904ce00b487184fb005e01540968e7f012e40ec41e8045109a4d2c01242c59e3a01dc2fb90b1244e43543759643048200b487180b721f613ec017807f04ae016c94c8ba9012a453441f40b7806e1bac01690e3016e40142af852f0a36441c87785d700b6489cb2190d50482492c88d86bf0f221c3a05bc0370baa478429993b9220e4ccc2eb4037806e02dc16290050a66255a162c02d21c6489c849827311e624743c893dd220e13fc0ef86190cc2447c24e881c84e705243c6911e829300b487193dd3032441c97f911a816f00b48718037280a42c487d80b7245a39c4029806d21de401427484c711f647dc49d40b7805a438c01b940521621aec01d9227212602dc802895709c2148c8778065225a131a05bc037280a42c413390fb00fb04b401690e309f60c1488b807d00c350543b28148806f1bac01690e321aa00dc80280612636418c05b90fb175213ec139824116620c84aba83051a62444c3b2911684e700b487184fb00aa00bc738964321de424c0ee933e816f4fe4030c037200a435478e84e100c243bc28f807b1ce2441c2fb824121624c6c01690e30d7640140f4906300aa507a030c4e1005a438c01b9005005e435437584c500b60184c0e922d2c860a2c83190932a36077405b8ba9267d02de297820f0bfe2f1c5ce80fd0b1e2c32030d31b21aa00dc802824109c202dc03042419e3a3c8414f90b1009649bcba1830106d646e205bc037200a016c27090d5005a438c2979107098e23ec48191f710864bfcaad911b06fa42c2030d00500b600b4871802f17524cf404a403784ae01b401f922d05da00dc999814f0f0e13842918025024e042487780b720c6018499584c6806f01b491686eb2d7e3c748e590b121264ddc01b84e10a4643bc032824084cf4c6c8314241805a438c2638091a29a23ea03ed569222500de01f806d0dd65afc9168f1d239642c48f09107005a438c9d880b1063200dc8779233277100de26284e50bfe34b46eb825f1af100b6016900500fa443c01b9329218500de01b807d221e1714883802d200a14b404890ef04ee019c37193332126175c162930f0a4a262c64981ff099a4354481838f3149024601690051e3a3c847c4807d221d00b601b807d221e171401690b1280a441c86a85c9009b1f8488d402d806e01f488785c5220e3c74790824121de14542df804d2126077c2b0802c809b1ba49159806805b418c01b804d00fa443c790824121de3ddc8618295005a099c04890fa84cf00dc026807d221e3c8412090ef1eee430c14a802d0b8a441c28293e1222e1df49844241805a00dc03e910f0b8a441c03f84f304820a5414f90c321aa4c6c375922720c64fec8498ba903be224c1d64241806e171488384f300b6131401682412126175c0ef989884830904861803700fa443c2e29107244e435413386a8848300dc2e2910709e600b478e8f212ae61b8c849827321f6151c2a2903b22264ac435a8263059655344468e7911de075444c838b024e04a4821906305da09040e44273805a) (ReplayFast.packedGroup 6 0x54c2fe404dad3e39c4b90830105da4cd41c586f72702418c8dd85d500da095c011910f0d9a17c483d90930296017402690d52a8e07641a281ab004a219c0209219247e42c2026d69f207602e401690e3006a128478e849905c642c4093824d264900de011910f006e42c4020804d0536435405a911b010643bc03780b1040a05aa041c02d21c600dc8588023221e0134ad59113010640ec3c188ed24b2010414d90d525d2424c36c8b61220e0b8c93c8145119d020e01b90b10046443c026829b21aa02d488d899702d5013601b90b1009a01f6ad59112809b00dc8588023221e1b6401690e30d5a0134384894323ee1e0c81d807d21de0504be3407d805a438c011910f0db21ab489a804d806e42c40208023221e00b4871876921f63b440a28c9321de02bc02691f70f0640ec16f97e5235e09b2026c06711f64d8a01bc023221e1b6401690e3052e00dc877826712864e7c02691130ed21d8c8e9404d8046443c14b803721de01bc026911b0e4a01f488387e321aa447c3ff849d1a66349424684432dd101f6011910f052e00dc877806f04ce013488d889b04ee4d3c83d807121aa081493c8c9320c6017c0a48967223d01c6011910f005a438c1bc923e809b00b48718023221e1f743009107269e41ea01cc02d0122438a01bc067005a438c011910f006e43ec0a2936300760a5c36c88fb1206240490c88a3128e020c821939f05820bb43b0832e806f00b4871803b0046443c14b86ad06b62cc40a0813d2076418c50792ed1d45008e01b90c3009a42c401c8023200a00b4871941511da49642af852303e9013601c8023200a00b487186c300824dc4877804d220e14d4038907b00fa081405a80b10e26446c03486e5278a418c05bc3a3222d01f60119005009a441c9c290930a6a50ac01c8037218643541e0838f1a361c5419283eb1be101c60119005009a441c9c290930a6a50ac01c80372186501410090d5078202cc1c78be11a360fa41918df0809b01c483d9405009901c6011900526e243bc01c8037218600b4871928722e623ea026d0d506fa013201cc023200a00b487184e10072441c27b84e521f643bc374807121621b0c7b097c680e3008c802802d21c600e488384e521de13dc87d8f9b20761384374871122260b2c0a2913d212e1afc01f911b20f60d746fd403989c200e485886c300e24d748774071805a438c27190fb004634bc8024039807243542708023200a00b4871807121de138c69790fa80e300b4871803b006e430c1498023200a01bc37492dd269e4b84849907b1216446a01cc4e10046401401692d70e2a05144cb87850aa9008e01690e3004613fc27d91072b1e43ea011c037218600b4871803900e2008c83d807d21621b0c9e9407d80b21aec14a83be804701c401c802321aa00dc861940521621df405b807d0352444a05bc6bf27a501f614a802d21c61aec3028059005e3c74790911b25fe494c74b88ed11ee07540ef82c1059622644218831212640ec0618265029e0114093834b031e0cbc11582ed06120bfc2e5827b087216bc1c5815080e300e401190d5006e430c02c802d21c601c4889807d016e501434886bf2162446c14a92ff24a63a5c47681df05962264849903b1cd6052205bd11700e2444c38c802d21c61acc01b90c30dba00e401190d500b200bc12784a11e363c7c03e940521620a5405b911b25fe494c74b88ed11ee077c44c8937106209fc140879904ca0bc4bc588cd073902de01b90c30046435403e940521620a5488b807122261c6401690e30d661b7402c824f094202dc34a87950e1e24dc3c888ed127643ea05bc3772e1a507c0ea8405093a531a03ec037218600e401690e300e2444c359907b281e23b492c8059077e0a548589601207600bc0f288f71086024c0949063025e090487d40718072181401190d5006e430c0168071052a42c4a0297c130bd01c601c802321aa00dc8618059005a438c03890b1280a41ec1df86b722360dd4c2f4071806e430c88b86dd0072008c86a8059005a438c0178f1d1e421aec1df878520f601f487d8549207649f4831855b05fa04fc8779573212607dc03882c122964952038c071065e0cd41768307092e09fc21c88a102aa2404c20407d806e430c02c802d21c61e1436e802f0af24f8481d906305ce04ec05b959b065d00e601b90c3005a438c88380392162563c87d807d222e07249ed839121dd072601b90c30dba0a5401690e30d7600bc12784a10d7a1afc889911b12761d9438c88ed11e223dc49b894b10621cac3d5826480fb441c01b90c3007242c4ac790fb005a438c3be87151276147c16488ec8073441c36193db21de008c86a940520f61b0c01b90c300b200b487196012b1e40ec87d812f27a6445c943896d11f61d843b291f70e2a444c88f93c5093a498488d4023806e430c02c802d21c600bc14c80230072228442089012aba025c88381dd21264b740fa4023804642c401690e309c213a427d90ef21f61ba4acc4039806e430c14c8059005a438c017803911da23dc421955d012e441c0ee909325ba0b2201cc03721860a6401690e3005e00e48498685096900e601690e3007243bc01190b125ba441c97f911b06fa3cd483d4039804642c412a803721860a6402c802d21c600bc498904325f2424c176838b00fa240c421955d0072))) (q (ReplayFast.packedGroup 6 0x1a7c34c86910d462e7c03880fd00fb3a6474d91d880e3095c12c82550f8e12740388a7d0c8e15dc328866b30a624ac4978a51233a215c516877900fe04dc06382eb0e4a3a9c8ca89e280e31a7c34c8a6880db1a8c348869f08f21a6423b8b9f08ea12544cf82571562288c5438a4b01fa09e483440658d321a4412b8f631e8e0a5c3878fce80c3095c007821923b218f47b18f47209a0a548998e8880b33cfc7bc82931eb5013e22d817d1dba52e2026c6471d8d00e67f5878f13c100de89d8e8a806b1c14046850e805b0ed41d884388053052c02e88208047017405c9324801700b48718023221e002c27084e709f2140427e90ef21f640148838029009a3b444ef40298046443c01690e30016140480284f921f6139c87780291da242c2014c02921aa002c270802d21c6008c88784f921f6139c87780b509fa441c2809005006a07ec100909320f648fc446889926f6013486140358052435400584e1005a438c011910f09f243ec27390ef016a1404802806f09fa441c026814521864ce4056907b001a48fc446889926f6424c2f8855b237d00a6011910f005a438c0058501200a13e487d84fd220e13847a4400b805a438c011910f006e4014017800b00c220fa005c04f21aa008c0168037006a00e429d90fb21c64014017800b221e24e43969063212600a402c90c30dee0c0cb214029804600d40168037007214ec2a09005009e4354871910f0e5a424c2f8802f001643ec49c9063012e00a40ea81e320764004948404f804600b401b90e3200a00bc887804f128601868fb84b6809f00dc8028023006a00b401c853b0106013c87d90e30016443c9cf8767222e62540118035005a00dc01c853b21c64014017800b012a158c5d44039806e401401690e30046443cc4a8037200a002c01a8023221e00b487180390a32156c26784d3220e418c02a937d281a41ec0ea81df2676424a01cc02d21c600dc8028023221e43bc02d9363260a23ea01bc00b005a438c011910f0d5a00dc889803921f61da40ca8023221e1b643698061218500e600580350046443c01690e30a6205149569106806f56ac8588037222e4f2486180390046443c01a806522361f74883852103e901963bb802d21c6002c362911f0ffe4aa48824037805a438cad590b10016008c88786ad0da62764011910f005a438cad590b1001600d43b390fb0a62147488390ef258a418c0489316801700d4011910f005a00dc8898071222e002c80280650ece43ec29881a6801702dc8618023221e3c7479082a50546435400590b080cb00dc88980b7218600d4011910f005a438c036807d21620a8486a81a70a4214c410290ef21f6255481d83a11d8223b4831925906064d8c73d8065212501f601b807c816f008c05b910e80e3008c8878071218602de14e8297200a56ac85840718046443c78e8f21016e002c9e490b10546401201bc035005a438c011910f0d5a00dc861829d052e0a6c80290b121aa069c02082050a4214c449f90ef21f6418c3b48ea31d8223ec81d91f705be4b0c25c837320f500de01a802d21c6008c887803721620a8c80281a7279214c488b84b121f500de01a80b7005a438c011910f0d5a3c7401b9285222e1b4c3b187190932408c802804720761e0c47688f111ea49644a8894b26421cac160836d00e102de011910f21aa15fc3f940378046443c01690e31e3a3c84009800900e601b403d9063200a43bc15290d527aa00dc16f82d720762b7c05b8782806f4f54136827106ce1a24345921105160afc4af400b8d920b84acf826f001600241b7836726d2484434982bf12be0a2201ac035200a00b48718023221e4c1401b40b58046443c3698910806f00d48028023221e00b487188fb12a600dc152829d05461c0c37e90d5218642c40388f1d1e4239c49f182ed060a0b741b7911711861d3c38c9112806f226c41f8035200a00b48718023221e1ab401b91071f6a1f743f190ef2236435488f8537093a020ca0683bf03aa077c83d909306ee47d41ff90c307160a02041c05900ae430c8fa9092806f20fc01690e3006a4014017911f006e075404b805900ae016c8619093139643ba038d53f21dd013e011804f221d00de4a1883f005a438c011910f0d5a00dc38486d70da643bc0389116806f20fc011910f1e3a3c8437d803721de01c488b876721f619dc2f2862c80e300b48718035200a00bc011910f0ac6418c49c9080806f23ec01690e3006a54fc8024035816a008c8878037218600b487193c92d3e445c81d803515ae444c03891070fba446c3f190d51cb2447a038c0372186020c87780c3216201b49a7907b027e01c486a413f806e430c9e48083040a49e46498568816b020c87780372186008c887802d21c604fc85882a121aa4f24b4f911720760524883820524f2324c05a4149806e430c011910f027e42c415090d512ae41ec9e49117010643bc36b802d21c623ac476925916c24c5c84989d320c504fe04190ef006e430c061d1550082008c887802d21c64f24b4f895d028a445c81d80b5a0c643ec3b38ec0810700dc86191bb0baa1bdcb45806d04ae00b48718023221e1ab4b4f9381266a39c4831838b2e420134883808320f623ac47b8831016a0104858923f21aa47d4849805d231d02d60368257275600940de834529a5020e01f9333004a) (q (ReplayFast.packedGroup 6 0x60e0078a3c82fb003c3a9416b801e28ca0aac00f0305054e007872e82a3003c517414f801e289a0a4c00f140104fe00789fa826f003c4bf411d801e1a92012c00f0049030e3e1800a816f19642d492b8815f097c1b24039887a27c2007c00f14950076073865f022639a200bc58901ce1542007c039003a1a7c34880b70282003c4fa83230e8e5e72007c0c3003a02dc09e8145015e095c12a800f0c7e108caaf8ec90ad604dc405932f1e11003e01c80af003a02dc0a086990d221a8c12d811d065a04dc3f7800f051e2004bce400f803a04f40a2869f0d32249c40e85690d32003c00b92430a4202c4a3184de826f00e440b80ae823b007412c825b0c862a3c40b40c3815e127400e80b7027a051401c869f0d32003c00b881d102e1fbc1c4820501621014290845d104615a449391d8816f00e412b825520623faa05ad6d522b244dc14a901a815f00e412b8255206242cc048d111052e431203ec29322bd01968b89159052e44da01cc039042e292c032801d0b2a1a640738fc50a9e1ddc03e97ef0de615a201cc091003a0ca4190803910a602bc5418a7913c6192c05a91bd1d8d00e6525801d028200e2057c0af1496007412b8255218a42cc53a829722321df488840af803a1e2421a80ae816b11ac2368a06815f1e3c8868a4a81230074ba69249149601942ca8255007205040db87490efe1df450b90b3052e4442032c065149501f612b82550f121e14036ca2b112244ac14e914e80cb007409e803984ae095401c4061891a46c485f4059a32e2c02027c7af2dc900862bb9852803b0164010804f093612543c4801d042e4764ae48062803b01640108325001e0074079804f092a126c24e899f14ba018410c91d913da3bac74782931f6501864cf805900420c94130800f003a03cc02787930efe1e3c24e831f0d3e1a6434886a3173e292c78997c907b21f22027c05900420c9418f899f0d3e1a643488257001e1a8c00e8061173e292c130806d01e6013c03287c92bf25652032ce8d00ca12444d2404f84c2095c5028a0713aa013c504406d933e0164010832504c2018435186910d3e0c7c34c8b9f1496095c22a806d00fa03f4b7e8a0880fb1a8c348869f0d322e7c12b800f002e095453b89e11d5202ba036c25704aa4154829807d0526462a030ca4b133e0164010832504c211e410c831f04ae003c00e806101e601943e4959504f23b8c8ec84972d79018623c821904ae003c22a981b23b218f44f68ee3209a0a548998e5e809f033413c902a80430084048805904ae005c12a90c5216628dc4f08fdb052e2914888402180c20084323809100b2095422190b3009e0c6c8ca89fd00da28b423596e514c660ec3d38a9b02b645e2036c09104aa42cc12b90c5001e005c4f08fdb052e43f48889097209243c41c890e4809f008403084430c8e02444cf8261065602d4027846909163b1c03688e0809f09548598257001e005c51a8a5704be2784546804f015501b63928257218a110c007825514de01b41ca838d212a435c89989e1149502d61308257001e005c12a801d13fa03cc81e8a0b1f661f240668a0513c211a44c8847f2a3a02aa04bc57330550256a47848c80430244010899f012a29940198a95147e0954bcf409580422aec048806100b2267c18d8a7d08d600cc54a8443147e0f7424288e1233a21dc12b800f002e095485989e122ae02ac90489fc8123008411188188107465c765402184462bf402c947b2286273c30d802080e302148414021a2862b24221860500e22ba44cf86590446071c2ea9201135e122c47180850042413420e847d091e26dc0ad81ef03362ac2010c0170042020c0e74071a286273c8a1800f002e01c431380ac80e3450c4cf860504462b240e3807101220254236844307da21cc7fa815b208e51d413083fe812b186c5094091802e00842ea81cb1fd2066c0cc8a090107465413040718116288c22196330c4e186c567405980b22bda036cf2321663c9ca22911480cb3a3c7ef89a480b30164030c22315f901661118059102e018402c899f00ca3bec4a78577159243f47ed825521663ca47928257218a1a6434886a304b627f4311842b23b20b6456682e5207a2a6c88a8263023a298c44683c708d22264246827d11ca1b6436e946a80cb4654030c05904460cc4030806505da003c12c8017003a01b4394807108563ca455640718d221a8c3de89ab223901b6348869f0e8e4452032c0590446205a030c0590662088c4cf8061038e0192030c06100cb296cadb89ea80c327f4adb8a650aee3f0404a405984460164229845508a2126c24b86910d3e1d1c12a91150e5227e408e8a5480b301941978a4b00ca01b404191d90c7a01c451180630d3e1a643af825700c21e8402c809701221d9431e85830aca15349848fae812f095c12a82e70b06153c2b293090a2e4022030c49d00c1020e03882191445019603882230d3e1a4418b874700ca08647e58f0e80cb088c348869f062e1d1c038806d04ae4764032808301221ca404ad2011409024679d8f5705263dd2041d2011405019611186910d3e0c5c3a3849d00ca3f4c3948a2880e3088c348869f00e20c5c3a3806d133e098404891d91e4a3c3c24e8729155e020c77340918d221a7c18b87471e523c4424e8729155e3bac041c3d9145101c611a806d133e) (ReplayFast.packedGroup 6 0xc26118841d021a090c0d9830903e9043608681070049096e12d857f0ac6193c2098aff0bd3085425284a70c8e1fb43414413882628742dec22f202210740db4413a98a158c32787ed0c8e16f45068443082516f610b822f202253c420e842501b607d482682430c7616f2209c6470fda129c2528683082648522f2c479036d151e25384a30a8d176623f8117048515fe8c4825b84b627422bcc49308fa090c0df826306121562249c10d2a35096e249819904b6275c0cd89e908fa21ea205c4a7094a19a42bf8929081a102c483425b8926066c0cc85630c9e096c2ec85e5144a066c0c88aff156615e49ca45e58942129c25287ed0c8e110c341857f1dda3c040ec85c51d5917660c88a0d154a11f483745bd894e128c25286830ac23bd22bcc46329ca15e40c145958c8e43dc48f456d8ada19122bfc4a7094a2af420984150d05096e22a848f033228940c893cf04b615e603a84a1094643642e290e889e3172486e44938ac627fc24984a3094e193c2f08917125a19a432384f10af228741d38ac28af3128c253864f0bc2245c496866d0af22b2c133c46304cd15e6506949f2e9e260c2bb8a188adb16c40ca44f18ac6193c25184a70bc256fc48d44938946129c32785e1122e24b448d888b042a08ec20a84f10c8e27fc2498aff293e5d3c4d08ae315f1158e0388af08ab30544116451b9036253a272c463096b11f4007442b821a146a1d3c45504cf11e400740ad88aa11e4133407180e22b2c1d389ff094202b4921862913a210ac57f8811306a24942e385c3153a0594839442b815a490c31489d113de2b742af8aeb09421fb4325842b144a086432c927315f2018c90189a10aea19142db90da815b02b48a189d0815b12d44f7859315ba02b44d044b58cee3bea1d3c559043e27bca6294470ac6204425a8aff09ca274456e8a9d0c1a0f9c38087af0ca60e9c48c87ea8ac7517485192cd27a217142e39447042e12843388a9d15fe1ebc7c793568ab3157c575452582b63d7228ec8111fa9146639f8fd8896f11bc0cb80fd0a4902b625084a303aa185c05644b590262be215cc8110cf901c62af8511138e2bac0388659144a12dc28c40718a3a2bac306807113fe156457c859d13de19fc406806315fe18a425a8a25043211f482681bf05721912278c4a7094613c228bc4a10946145a288c51115d515664e3851913de271c2af85850cae1564031851d0e021d8425084a315d612dc51282190c8a16dc2a690df21b21d049fb455f8c36271a2acc7610906205c77d407180e227bc03187610906052610b8657138e3bec40b935729c901c60a4807107da0f84a2389b08293537457c407193a214742ac861715f21674a2392d3153a2bac3d784b7144a19640a489a112ca01c43e1819122522aca0a4c6592f6e537c20e824903120524826455995f215644068afe8abb022c43945599f422bfa2a2c54504750ae62c289c7057216dc3928e55240d01c603897f28a37041c0a894de896b274428d8aeb2926203425a8afe8aaf48ac2d6821d0436155c0dd84db28d1155e0aa8025098617322a4c4c30049151e0d295b30a8b209c2f0453b8bce271a29bc2190cae4f7c09193f305e21d74c0385f50a67018c3224525a02604d2056c08b1ffa4374874804300de02b2291c7250f4e498a28ec9ef15b9146e32983a7104e603a28cc62913a107ee0b781fa8a2f3bc477c93091e1514568e883e12f79144655984fd8f96030a27bc8772c3513cea9487251caa48e2278c375122a1782276c3bf0ff51396512826513fd138e32c92ba89bb196433f44cd897654a409b87412bba09ea25cc215094e129431c888b047512de329980f0c1e221448b83a6896b113c4098acb08da0fb47e644b187da125a24cc0db01da01bc012449788865502249c23b08da2b2a21acf5d156510ae10a84a7094a194c30788d9122a0e9a1dfc7252a510ed60548146875b02a410643a7894e128c0cc85e087471974a3443a188a249fa1cfc7a730050e763d387ea873700cc5b943958c2a5ff21c8c66d10b654921c7d6850f7658321c6c33f283a0e1a1bed171203e0a648af437b88c6609ca9782170fde191493681cf0e4616c408e81a72e5a15b426e802486f311bca554375894a129c46c436f8b0a49ea1b6d5e30ba6173c9ce84c10b5e39d21b5c44f1cc10d9e25d862b29d657242a785b10b5e054c06d827f0e1615021adc73302390d661ea83db079e2f4a185c4432bb2587a184c263275e0312183c65904024132180c8371152215c38180892a4a0fbca3982cb0559004632f819505fe10b4212904d0022123a17fc217138a191217ec4551d850bc62c2856685d733ac0cc8e3085cb2dac6ec42e380965d0a164c6570b0a1592162c06721a64a1a15fc5772a1d04e609c95f6801f003c77942b9801e499a14fc00f24190a3e0078fc68517003c7354281801e16f213fc00f1ce509f60078ae084f7003c38e4273801e3c5a138c00f1d61099e0078ed684cb003c7664263801e1a82130c00f0fa10046007801084b7003c36f4259801e2b5212bc00f0571095600787b28483003c54f422b801e2a5a111c00f152108060078a8a83f7003c54041f5801e1c6a0f1c00f22cd073e0078a728393003c53541c7801e297a0dbc00f149d06a6007919e834f003c5264195801e291a08bc00f022d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c6dc8c811c8615dcc1c86d7125624bc43b919d115220dcb7f91ab1d4e1d2c0ad87a70f5a1ea43938f5d0d0e1b6441891ce8dbb0e9c64086150dba19b42b7857309e638c236ec92b10ee56ec1928d868daf32046f28f9f0dad1b6e64095b71c851b6669c8e0307ae09e404482a68daf19b430984191c61003e22a800e8da7192463f46a39c7e39143238b711fca33cc351846d0886269c7218e4516e233cc351864708da3b1c7df87250ae6572471846a38d46387a368c4430d991b3e50589c08d9b36e47aa8e1e8d471a8c71f46c99c7a00cc6f08e3b1b0251c469b46b7893a4282351cb710d4633cc18f86b71c891b0e49590c08d5b33cc3568e448d471a8c5b846b9aa52338a351cbff19e639146dc86a31d951ade3288e4300421abe18b8d868d5b36e473b8e428d571854c1b46a3a32e1a8a354ccab004233ba353c6471f564302351c929218118e6a60828900ee4f3a183c231091e011423e8307017e4b7a30bc0d903f5177e8eb87452462154a2dac56d0501158e3dd845d12b6065414045498cb211e422b881113ba1c5c15c4547806203422a2c3ed15d9145e1f684b88a231674939439587da0e52253c3ed1579129639e865f0fde08648eb85872a25128e02e80ff081721dc20544a191be24a44b88489087742bc3f097c2882b4e74bf286c6881b1d148eb80f128ea17242a9440b80e2113c32596ff044e052c01893a8806f09b4a1c803686eb05dcb9140ad8cc25a1a038c375043201c43f780ad15d6197490e40ad887601c4056840d159611042b186490426129c252860930421a0c2058935082a0fb41ea88e90c2e274221dc0710fde0dd410c922b0d4501c6206807110322bfc1ba8219094610ec9158063099e3e9a1bac375144910362068375144a55ac57586a3015a158c3248213094e128c252843b15fe5d3c30498210a221a0c49483f70a2e244c77487d90bbd10ee57586a3015a158c3248213094e12943f686090d0510362b180ad081a2bfc21d860513a2182c3098aeb15ba16b4b4a8e5b2e4510ee2b180ad0c92129c252840d15fe1fb4109868306ea28943518219086b48ac03184198b0613ca206c43b13a20dd451282190fde48ac05685630c92084c25384a50d462bac33486832ab224a44958415081a106454e88cb10ee08943dd908902b610d221dc43b0ac50dd625085630ca202b43248213094e129457f87ed089e18e446d837510fe25ec49582270ff619ac06387250ade1542250c5630ca202b43248545094216d43348415081a24a44959121232e21dc112815b0a8e187c4e89409246e076454e8ab308161eec7ae8aca8a8f02b42b1864909423c142da44a18a8e15142b186510c222b7435380ad124a2a7422385630c92084c25084a7094a089443a8877120e238420a8f931d8a5d1c2e497571595151e2a4846d0a8a151c30285630ca2185430889d115ba3e4454e83e11d2a196c35445498a8a151c2b186510c221522354c191099e51a22a4c7ef015a158c3248acb15ba203c57c85490cd624ac43b82250d4f056ca9345498ac612842bb85491341151e2b180ad088e18544e88f911539151605685630c9215142a385b500e212842518f051de2602c77c45478ac6185430489c28a8b158c32880ad0c9215142a38ab9088211b4353848926ce102c47380c70c222374568866b0ade48e2353c3d507c22a9caa58a928a8f15142b186510c12151c05686490b6a10542069821126a23a430b43ad8c560eb230bcacb15665d1c30b45458ac6194457586090a8e2acc2a28617aa962a722a2c5630a8a185c2b18651015a19242da9511082a29c4aa480fd062e2a222a2c0ad088e158c3288649094e128c5758609304216d4494892b082a465c48988770a8a08f42ef981f044e03d43df815b018e26840c883f707821a9c0a282068d4f128c77c8147041614848dd46a58e7e5722351c5630c9e2baa2a2c5630ca2129c25185448d43031c34fc7252f391a6632f81130b1215aa34ac0c710a51a4e22081a50ca63a522abc61f0aad1a46267858319e902b603880ad15e117d623c865d0bea38ca342ca7b0a7919f62c195288ce3471c1d440ad815a27fa321c5ad1d525c8c14592388c7f1b9c30cc6190e1d18f605091e70c47036c07680248c331afc35e92628bf7136c2fd416b8976166c2a740ad82d602b421d918915fd10ee30a89d082d702b421d861502d6184430489bf2a4e270a0b5d4470c8e1fb430284a7094a26c43088609123e26fc4e1897102d626a410a97ba89731ca490b443b815a5314565822f087605fc32387ed0c0a129c2528619042a194423684b9120e064446f97cf04151866117841d0c2e547451246178c122baa1b3c59906cd0c26a6f80e7202205bc184460189a2054a1d1c0bf041259dc01e802482d719742d68177031217f4a99816b004a135c1d145fd8cba16b410b91a1085a1912008c119002117de073885289e3171c27845e9a456161c3f880632b92054c30e84bb09a9096e30e92d4815b17a44ff825b015a3bf457f45f5851641322f4c25b15d502b657585630bd2289432e85f5015a2b2a2fac5f5288e2a722fac64707c202522dac4a7094a0854328868282eb16d40e0817527351526915828f043a086c777810f0a9117c608a828e8bd319442f4425b84b627fa2bfc92d0cd9104e0d781b904c5) (q (ReplayFast.packedGroup 6 0x2dc43a687950f52390c2bb87991b0e480437b971511c221dca8b8c808f532dc438486a90f4320745774799872a2e2c7e08b9c86eb16c41ba45b588c6085c3f785b48f2b1d345b886a917d635bc70d85772a42543c63494e5103a18547db94f88f1b055cb8147839326545a3a6c6970d511c5e7a78b708e2302241f181f086bb0d743f546f381de177a368d2bd20e11ae60b7848e8d5f111c11346a9804e3912038c7250aa5013e1ea8972804f009c0388629138e009e0278483004d013e71f802708862dc4323804f1fca105490f804d0ade15cc388404fa4022dc401386a91b6a1abc67680331bc211ac2218f550c5e013a357c6a9004e01c45b8851b1b6a11ac5b880331bc2197c8d38e01079216f463d864b10b258249b346a9804e110c0388b710c8e0ccc35486af009a1c947f2921f0da215bc2b986b88d531bdc2de86a88db7184467146c988be5d02354c443009a122c3928c8111c221dcb2d456192420efe95b8960848f188c8f64027804e387c18f8b71048e0c5c364424796e20c5c2b082470aee0efc63e424780e207545b89201048e19446778cab2b6e3062123c6470d5219ac123892b089e543c43b919d0ff2247c53096ff0f4e35640ad8f5d1aca11c433a819d03421decc28424798fa008461e40838e065e9a013c071004e387c1238e3f00e22dc41928083196e352c32894c51896583ca88950f0e4a18442b795291b61020e32386db1fca020c2b785730de63b2c4418d8710ee545a379c4f319c51b6ea628647187a3064226847301fa3b2caa488830b0e18448ce86ad89da31c2123cb71064a1ab412383f91b0e5cdc6f242478d5a0c9423c82470772530c86b841f2dae380c1e78de4848f087c23c821916e21e3c3c487930db606d4a8f85512fca091a36dc7cb0016380c6c38d392c4e0f64b6f46ada98a3202041c66b2a1e24a40418caa84b315cca87402796e2387c01382588ab71c0c1f287ea85fb42d4a1d90ce836f0a9480b402788f201c45b8881529863ca417e8c81004e361cadb96270f5e378a013c479036e009c006865f209a4684b2881d508a603bc24f94c1207a225cb3a89b3200e442409790fd0b06156c38a90f122220a74a1742dd85ae0b7421c4561a98a01c217fc65110763b2a12cc6ad1c7d046e031927080e339145ff8b7100921b6c17f8d87082a5c5447088772b763204007865700922dc403886db05fe361c20a971511c2467446f9197042e1c5c721972f0eb203d412c87252f1e3b4c08d42598592085c2c28fd92a5203b403186f30ac1046e164811b0242085c2c2925b23661e9c661950704b21bcc00085608e2f195c20a971511ca215c2418761102e517431380630c8a16dc90380c70e9638c237dc4af0a1d1b6e0078049232a320457988e10df612322a2c4691c05137609193f2868f1fc41a3441588da33ca17fd20100e3012400785450f0636e417f80711b0e32041588b712446237c45e865708d6167420a8fbb0e920be407e8cf2882b0ac491188e108d6110c7e295e10e4a3b1c37e862f1eaa330a17fc46b0b3a488c03888df11ca22f442b82ff187a105491c9529018e1c9487c4415987a0ac432c82190b3a2dc40318c7124da022c26e80f527e6159c20a81c689bb196410c82f902621d2406393f30db6481a17fc59d09ba047c57d80110efe4fca08fc6590432018c38b82ff091e08b4311811f04911516024800f0f065ac43a686af0a8a32023c1c00f0b0a0124241877d902e4b32038d17d244500a60388028804701c4011477b80e247923b4c0711051001e03880068ecf01c4417476380e22082397c071126d1c8e038882c852301c414846af88da11ac65b404997fe1c8c70f800f00923204397859d10260c940318b710cae51746c3960f0e4a581c938854c8093320435780488ea71c043f446af9c862dc4adb86ae8093003c640804916e22bcc42a872f19e636e47218e3101fa1d3e04596dc8093561c32c8585138e1d4c0638e510e4a1534024874f255d1d4e4e386590432481c93892cb00c51d3e96586590432018c322856d0b6e03bc903474d8b3a196410c873f1f8a1534a9480ef0982018c2b6926d038e4fca3a5c08b2d811cbe2cb84f28e5b46348a247239c3e003c38ed3d1042e27bc03187178cae4d5c4e346f3832616c40d344b7811615d425b46a388b60c1a007cb710d46003c37987172c6e146a38bc6f317f2003c70c8b71006637841ef8e3d088636d4235848511c221dc38b8c7b0e37192ca0447178de638f40078b711b6a1a8c28d865f1c32110c5fc846b006637841ef848511c20864b588d810562161c37e87251f8a54a42a680ed00c61304322926d0ada071c0c946fda33a1fb4bc786fd24b51c2e221846b090a23843f698310e520ac492786fd8c6a4712379cbff1c8a1a8c37986fd072a58dc5b885730ade1c2c470919d0c8e5e3c388c7252a5238c2385d2231b711bf65b886fd0e1315dc72146fd872a1bca37dc3e91a711bde2358db88de7003c70f4117822e5cb236fc0f12ba51b7649589352e7a5a0a36dc4c30ad91b6623589ba847f08fc005400f8d46003c71e83a717f22dc463d864b006659b46f0400f801e480435146d7a3da476c94b80db040217621dfc56f0aee15cc6c18e2d077e583a007ce450d462dc40078bfe8d0f15bc279400f88f21b7400780710db6) (ReplayFast.packedGroup 6 0xebe1d7840104d209ac1b99133261641f48038f3722210eae27090b313c20244a0a852d21c90e8623a8f9c85271e8c32d8e7126da0eac301425b80b6096c59a85ad052602cc852861d2aa50a4e3308257102a0a4c98d87150dd6160c05042938f46548c24a849d0fde114c96382e105ae56c441383a105265f549bc880a84b7016c12b8b35093a16b432d83b30c3a4b543a1883104b51d0e1c987790dce508a1d9c71501660e4a12dd553015507a63a18b2c81df15c43a140a1899e208c267865b2ce24c9c3af40818b5a096a02dc257062e016c3488ea9099e160c12b8325010255ac1d980a103d1020602d8ea901025c0407795d28103016c34884cf0b06095c192808080b7016c27a483da2221f16803829d218919064f28ffa892303ac41240818c3a02021d8c3f707f212440fc83b087671894040434788ea0d1a1d8c64110490a4e3d18e7107660ec4149405b84ae0c5c02d4565850e1f12263c73f1f0d0c4e13f877880b720f42c1805a85271e8ca8193f5250a4a8ca08428b8b5a1732040c53f0a721b04934405b84ae0c9412b829300b601a441e80812ad607a694d95d2810301a409c95d280b70a4c04082570cc2127402d8779107e2052040c65b0625016e12b849d052620f402d85771a81016e267865b09c217548738ffb2196016c26389031146210c75f90750102422c189893121710206270828b206602040f4861d21e50a4e149883c862739c41898564907b196c031883d0aae02ca41ec65b00c6155c3308257064a1c5424e8063058220548eb883f258e20f42e3922b0b863abc7738edb1dde0d5c6fd483f8e8a0b7c2a99685227d20f6be28f0324550a4e26782928f8b1f141e0483bb06e368a418c06b00de51a2417c65b0aad0df632386490f910a4e32d856681774574af2916c80fb02ec03e829b2da501f6855829321790196032807d05360a8489541b786fa06dc80d829d22b10a5e853829705420a4c8ad4297a2ca0a5c8a9407d80fa453a416c1dd1fcd07460e88fe71fea079c7fe47a3a3fe5304a3e95028ebf54d43af46418c821e8c21c48299c0a018a413c00108a60b5ca0d48258c4a3af2410c449088e31b2400c61517e51fce36681a68fc70614a9347e18c222dba3eec1792e451f66330881f2e951f4e2348cd48fa330847658c528f93184463b47c791c23aaa3dbc46913751ece2e185528f5b191c3248c6c8f2b130c077855484af1e5412b858d0c8718742d686431d791eae40c8f248f53161c2b242578f521e5439e846110161edc3d88f810f26095c26c81c719e91ea6330806310325d223ccc21924551e56813974a89eb018cba444e789ea1e542738f508f2b43ac2808ff889eb436486f84f51fed1b3610d971681bb1b3406e802486170f5418547438ca23f221acc74306b20fb41f08bd08e870d645ef83e71b8d1cd63a1873502391b363668024836f06dc1be474d9e0e19b23a5c40307091cbe3848be707922f7238bcdd529aa38a2384c3d307be372a37bd22b2ba6018a366c9f7018900fe01f8f5e8d970c6c75046b792fa23a458141b1887a5de2075c1bb0361036606c80ea8d030d1454741b18362009226bc4d70a7114de0d8816f041511961718fd50d510b8e0a486a9102238fc17186a902920db45b8880f1902119472192011fca15dca878d8688cb19246c394ff10ea14dc67984791c8615dc4ba95cf2a1d0b8e0a4831702921aa44088b7106da38fc40784650d020fdc7218d390aee1c0caa58de507ca432c8678d2f0e2a14bc108820f05c606e491687788d03390c6dc849d1c0634e417ec3d904f21c0c17e4465901e59fc2328c808a6f465c7658db888cb390c2bb8de513122ffa1b6c149298a1aa40a4974f0d522dc41b68465129e538c851868088cb0db435494f929ca2dc42e391090e9a0f0a1b6d1950d5253940a48b7110220db45fc8d371b020fbc019943308ca37821b6cb710e1205243548b7129ca47b48ca944728660db45eb8bad177213761f2846584be1ada1b6c0c71a7218541c842f18252419a0d4c65f27de06a20a4c6a908ca52440a442eb87be0594b4641499c862dc42328e1f0292137435485370d96105432b8c8119e6361c22091911fa21bdc31788df11c223948cd919710ee215c07a823b04420bc49f9815b0dde1d6c09b82eb17fe18a41b642eb8e964b2c17546cb990203346c34537882a161432b87ef23ae1d147ec854d018e03bc06e86cb0f6248c43dd821b0f2a122c47088770a6e57fc521811c8a6f33cc3668c810c5e5f9a26ece1f16e21aa423281490e2e08642c286570fde32046c3926d0dee137429b81cf0e8254a237bc0cd0882084c37b8db923225c5487c863311c21c9443b968504420d446f247178cae1fbc10c85850e2d052623286a90fde052238bd1d70e8a544a2a2c72f128111962328e3e839349040e444658a8a387c3d484650d521cec38b8fc488cb1ea43cc8e1f0a8a2dc4b1b8db9190211946c347a98a8a1aa439d85870a9a1aa42a2873b24c61724a7247998a8a1aa470f8b71232a320436784a519e51c5e0638c81138233ca2a2cb710a8a3d3a1a8c8b3087a11ac15883512f1503ae07580248a8b390c3d487170d522dc470f86971b0e15dc64086490d9e25d48c88cf301ea547c2a24795888210f462b474d8aee2bba30bd4e502f6185c8f347178e2e))) (q (ReplayFast.packedGroup 6 0xc7415448ef8b3654a226dc2a9128a34fc6f5825f07ca1c0c7a243818e9223e200dcd8d19f20aa418e82a9003624e46028e0907b616244928e091b7e12744778d3e80370aa418e82a912720fcc19f847508ae1fbc6028dbf0562486ca4f8c870896006c45887bb2d0a0e0439294d8803736fc8cb9713260e03d471f8fa30036136a49cc2a9063a251c3f78c87180a36fc6f58165243616241f39797127238fa4a3d49f0551251624e880485530aa47114943923608ca1afc469087e12141af88e085530aa46c6494188fe17c41b1435f84260d7a25ec1130cbe162425e493f8226162432f979d097b15ac0f48566853f1eecb4a41c382224e1c32f93df0b1215ac0e181bf0ace09849ce97210a9e12f414f493388fa044c32f82430b1215ac0e181bf0ace09840f4979c86bf059419c835e9263059412f893120e10aa61548f8d03aa120c40e84ac920311747364807ab221a84166480392e636fa3a9c60d0ea50d8e32f836285530aa467c878d180a091411fc7cb047e38223c6d7ab18090f163068aa286c7086408982430b1219143c6932685530aa41b187ef0be10aa61b1846d2eb60aa4b8a88df232e08ec0c88c051c7e56cc704847b07ea0cfc14696fb15520a1c9a142a9927e0d8c11a8c0505520f122edce3f1bd600e470443c5920238fa154c46d09062074b8a88df11ca238c8cb88a9106a08ec3f28deb08f624cc0c88e3f1a7e176c12f87a705520ab4401880704ee01fc3a088c3083e0f14985806c927f539c643493d8d9a136a49dc7ef0b1224e632d86cd09b624de085810f004a09847d844db8cb616247d1856703d2136c493435190ee5fb4110863306a10d8e241832c86bf231c43b822504420d7c1b1863305960b0c8e2488991124ad2499c6f91fae092a498d43321411f961f087e4924f09842a8491d87da3a9248dc65b01ce085c2c489ac84ab1d0412a4919856207147299590922b0f7c8e4853c808f118ca508046922337f40d28e2a92170fd447a4909821e00920a7d2491e6210a40d681b303ea053ca4449078c560842481c09d004923d619f969a8fa7231c47a4181a312321a0b8c171030200921dac58f07690ade15b94888c4b18943e9490199f23824349c3d50d251f961f58d168bb71fac2ed87e48cab0a4c0b6425384a2094c46942b98caa1fbc2f382b891ff09a401248fbab8a25e247cc0f5256923d647081c091e7511c5c948f1889e3a0a477d6a92c9523ae1aa88d2917751cc45d898091b70cfc1c348cf839e5b1a340c2b508f61a022bcc5410dd214e22acc14b0ef5041e1e681072811155e0c18631306d124e3e1925c84c7191cbc742018c2a155a0c1c4710f8621ba0a8c4511f39041e0b2970e81bf124c2bc8107030615640a8841f01be098c1009148919b09e484f48c58c9e3bfa457c46b0a790e3e04496ba83170cfc0c5838f2bc1228e15d883e91430f7c255489f89ea14f244ec60b1579226e21f843d1ac1226665881c5197d225e327860b0aad105e21e825f2b22105c1af4895906a58ea25ac45f0969224e0cc81f083531fbca9781a929c90f5e0cd83d691231dbc4ca80770395223e07a8f82911b182cbaf4831888a0f8c12f8981059e031c20b8830911746d49e842918522213a440c4fd19a921ee3e580c31bf121a6846819b03323352432cdaf19c2218e2398f3290bf237cb8a485b8ae219b22bec6473061078622086490ca211b40f08669157a15f4890484b87da45ea1ebc08907ae07c2420d0c123de1f523c0c7810cd902be1f38445015d17b64968835125e20dca39870307de1c942f6483f88f649fa418d7771ebd17b61ce926283cf10fc6c841e18882079c2f6954110ea078475a41e7a30e11042f681e72a81209e57a8c36895b101486b84ad07c64afa412d5591bdd208e9018b109043064498047f18aee3e943ea47e79c72184c60547d38b1e5aba3bac61517491d7e3098db28ea3184430a8b9a8e9b18543088bc48e870f9c7cb457d83b215f216bc75105ad1a4e238869283f705ec0fd438f88ba0e3a01ac575006917b632491ea83d317b40f440498fea0122162c6e305891bb63f8926c8d1b10f4410446588da1f4a013c7f5004d04e602d846480d301a409c46038882431a2fcc46d1d2915fe1028a1e88c30f6c3f343b788c21cf440540a1ace2028437683b68aaf19a4adf893489eb11ac2368cbe894f11ac2368cba893f11a470543b18c8e0ec224ac61507da11b41d9c64708862af21d8c4430c2a129a1d7c64908822af216bc75505ad0eae3b3890285af04dc3ba926285371944440429390c6001a13ac08b0e99096e042857e84af18541f68968838b11acb8a41c1887e25ca025d2491e6210a40e081c504c603142ac404784ea012c0238f5e807f00f401f41e9a54609ea02dc257062e095c192805a8123184c5b7405b80b6095c12d94c5305a114c14990990c3e5aac1d58f2509ea43140f4911101220a6c14e90b321ae401c16b83b08757016c59a429384b6198432d88150fde155a0f4c25b0c4a133c32d916903d220942fc81bd0d1907a6267825704b655ac02d98091c0a03d42b78b2d03d211cc5a4425b84ae114c12d85ad07561e8c14996c4875716b412d805b04ae114c2ea8b35218a13d427084cf0c3a3e6496a90f122124a0447d890323ee210c1d583af093e1d0c23c847525b5) (q (ReplayFast.packedGroup 6 0xa4622e870a849f0a4412784bd2f51093e7b997cd029a093c6214291864e3dccbe682f7052211ac24588e711ba32345c98c810c8e231217bc65d0432044c754806324390a4623581270432044c14882f69203184c42d489d8b3613ca401c74512011e6621f97048e1752ec10c81130cbe07221dac1c9297506ce12281130cbe3cc40d681b30b12159c130856b076a4e72127c46b191a15f4645414d8cbe044c2358127046a08642c4856b0e920bdc324846b056207147c588df11c222f40a68877256a5f9c05c8031049d0e062798bb685f3018c14742f78c92122c47088e710ee2374bf380c7177a3b5437b8d86852319242358235056207147c588df11c222f443b97e70062032c0a6824f0e925a92127c2f705f2093c148414d842605340ae88d30fda302a0bac3811b3205d41c08b4882eb0e040ba870b090619843a284a512011c2e38594e9179e1c2c1f6861513b612ac6e1470b8cbe0864241895b066105d61c0817502721c2cae18c528e1718249d1893511d259bc68941758e16314c8d7870b18a605d46e28bcf0d52191c44b470b8c92354c72b83eb1a250e061c0879916a90e063cc83810e1610343cc838109061c2c4ed83308e1711ac38581390c9e182439a8c5c8e17086462e87ef08d6120c401870b0ff90e063cc838116a91c2e327889c87031e641c0813912be117c117870b126a23a4911848d07da2f6a4afc64f08d6182439a86b118b50e064af85bd0f320e02385c64f0c125134857856f0e162f6a1c0c4831ba62f741c086471bdd0e0675588e711ba3cbc46f88bd08d6120cc1081491ac2377c75483810d21257e3cc8c5d0c92464c6b046f38fde1bca4aec6090291256e22e967910a652ec06081c9007a4aba3ccc79912af120c4aac66106e311743dd837112491e66a23879892a72374c10493f90325cc23ccc79916f660b433084832d32110c23582190916239c46e9821113b48ac0a447998f3246bc49f813912a611ac323864f088622724a9c64f08d6182439a8c8c927f11acbe6848b11ce23743cc893f0c8e254cc1086a892a711ac49f905d0f4e0614a9b493f88d65f3424588e1100b21dc3f24799a88e1e620bad50702ea065475480631dc11e6623588050cc21e64007864f11d732341d88b92918719845fa862d22111e6633084832d321e62402c8050272193c220864908d622763049214900b1104324866108d6122c8c988e111ce21dc46e97e7100a003cbd793a2900b031c10c86f69007192422091931d56357447088770d2a5f9a3fec6490882269a3f2cc8d1b22545c5bd41e78886079a3c6c57318f11d1ea3a808523691cd632492048e173cbc76a8ddd18b6574ca9486df018e1c9487c8d5e8dfb193c23484430c8e0f4c44e427d84fa05cc13042cf8ffa0b3a030c0610652006c40a88048d43429c4618ba680c30184711469faf521bb439a45db88921fb4bc244a38aa24a842a7449f835e5d9a1a6c0a51d8d0d16236922311be23848cb823d094608ea030c0611bd50c5623682bd8c9660c2088c589291224240a340618036018472540a58e4a5ea2030c345057a01840748319127d018615e834500c20f741ef80a502225d64b3940a587be02941848bc918020d345dd40a5814a3534b508c3e814b02941ef8315069b11ac911834d11c10c563c68d9c814b36246dd83150389018615e8345014a007424688e1233a21dc46f849f00c230fc75386a12289127e3f6843d1b12320c109864b1d4e46ac8a296ff2ede0b1c1aa8c0111a6168c24f40a5803a123400d8315014a1c2c8bd8c4c862b23848ce887711be1fb421e8d891b76320c23582b1042646ac47596fe857b5bb415e86fd087a0c6440188e1232a03a48ce869f190d0af61a296ed1c921f941a2832d12a6039c00d85db08f6162408a80170a9e1b1c95087470ad615a415e83152ba65a2a2edc345065a254c073801b0b12045400b854f254256042ed4953adda10f424588e1233a21dc2c48c8710573a9c8a2872510551bf621e83dd286a1bf24a8d46f2f511f96bcc8cac8d3f1a7c75343459bd60d143bbc2190b42044c32f86ed2a021ddc0e384c1898215321a9c42b00950d167118321064e006c96496ed068a341464c82150fca0d4a37ecc2d2ed6122a1a9cd0f0562006c69e87ed1006237c47088d31166467437e88070e4a0d4c00b91ab18590d1600d8e4b07ba0c8400d83272592200c47088772dda0d144a880171f8a586c61f434587ba5bb4190801b064e4b2440188e11166097c1a282b12e0a582437e49518e4a46ca4a6c6fd11c1056620f81589297003400481d2929341dc83681df1fcd02966c58d710a2a30fa04fc0a5013e00924a3ce712011006e0c0801a831f00240c7429180be0a4408149458672245249cc6e90ad1060607487452f39006e00d95a7030124c605181f491f3235c3b446e7ab9a081a0c0cd8d1bd6006c194818100360d161908dbe83031b9c0c04173868a05cc8a446e78426111400d8e2307c2070447c88e08303060437349078cb61b3413048f98d2a0d42373c01b06521b9c2028a411b1a34fc6028deb1262321a373c047080a290469f8d8d23c637aa00dc01b1c91136e68b83391a390bf6054890685530fcc19f97e30e1e559c37389948037006c90182a88037363447c84db00360aa41fc954b1b7e34fc17e8e0891f3) (ReplayFast.packedGroup 6 0x2d400f8b54817719243b340b5865e0574ba7815d08f203ec00f85ab016a197c8d080f50bca15cc2b78d19297a1bc462e80bb0ef212744f040bb80fe029c3cb8ddc816b057423c80fb003e197c2c38d19016a1bc4a5e97250c8102d607d815d08f2007c68c80b5017618e40da88092cb2473205dc7930f1e52f414b40b588f20ee420f96d70c7202d489380650f2202ea2d5c15d298a03ea0aec01f029a375207dc01f029a05745aa9195027216ac6f68bdd0aee60e4496883501f6475c3d3846103c6372a07dcbdd307224ac43b8c5d043237bc8a280c72ba6197c07d45aba32a04e45ee8dd518ba5d3c76a8def05e724ac133c5870b81057600f815d04ce2d546f68bdd1ac2317413ac5770f05099e13a826702ba0cc213ac15d003e09d45aa8ded1ac237bcadb8c5c84eb007c0ae814d05e609d45ee42f3874e2d2a13ac01f1bda35846f781638c2a1fc20aec01f029a05740b1974f1ba9058e5aa8bdd043219846b08def18ba1854b0795110e4a193432782f3001d05760a6801f074e375207dc64f00c6377c41586070cda24ac43b8ded153237bc62e87ed0c8e5bfc1b5872717ba084c415866d16aa24bc42b86450b5609d443d816302ba032407d88f90d0521ee415898484eb184c415827516a920ae2b8857316a11bc632f8e710de21ea2404c0732a3502d605a9431036d1d9e2bb89748e9f24ac2e0c877233a20aa2b6c2190ad913de323857706d619ac392892b09ee154a2aac5c10c89150e0cd87c30bc501c68a28ea7018e01c21bccc390fe2382a05ec57130a5007e00f81b30179055e30497da817b007c0a680bd02ae0de423c94c32ad60b8c1fc8b352db218e45ae87cb0aa90de623c94c32ad60b8c1fc86610e9e20542a18479298655ac171965106f11d3e23c83f92ad60c94b6c83798f96002c32786092a2220220abc1570662016c09c865d10f5055e19580bd02721924c1089291a56055c32e8df882af1f0c46588bd2346055c3a480f52d49055e46588bd07b2468c8178378817b055c05e455587b209e47b5415788f2530c1fc866102ae0c9440a85438f765a14170962282af11e4a618157101e0cba0abc4792986198440a87890f2617940608043007a155205ed1af18dd007e0a680bd003e480c7b98c6e803f02f400f854308f2055c0d48b9282af150c00f974f04ce2c846458577307224bc41b81570e630c04619454392aa007e479801f0a861984398864f112e003a398c2190cc2511c3988b21191a279c323865f0b0e071c03f888f2d49150e2a1801e8beb4f442fa82308a87150c398c56f0432511c59085730c03197c37681c718f2158e3d486012a51150e2c390fc803f007c8ca832e803f322c5908577307224bc42b88a9106e007c6194429a33a21dc22791452dfe1fec063815b0e4a398a05ec0bd0852480c4aa4429829a02f43bb82190cc2205490188011c4e044c32f8589097a159ca94854d0e164c2470b862d0e02460a1b1c46f20a10b9ea9482e724710bce2c3922b038e3f142a696eb2fdd02f60a68363112e158c32f8649017a1fbc3dd892505c64e8c495892f10ee20dc0ab844b2a2e08945b3815b08f23d748d24157ad0a1c943dd91d71b1e2cf42bb87710e06342205ec8970ac6192435493a3125624bc4968877233a24140428731017a2c44605844f228a1fec06387252ba6154c5fb84af006a2ec205ec649112e158c35493a3125621dc8ce892d010a10a4398892f120a215c327865f0426086417987ed089e4514b7f87f90ff6031c018815d0f4e1c9439395d30aa6018c25784c324e219142b681570b561a0c05e88d50a862114068874f01ba014c3b38ad9006a29223a7ca6d1afe1d9c07d874e85e719249d1892b10ee467449680850e6224bc41b88a910ae2dec2bb8d43003f007c044870307de0aac17991d48e6330247138b791c9a113cb7f87f902b61e9c7ae8e0b07ae3502214c4292a2e1f545bc45638e621eec49291d705c65ebc32785628e631aa4305860718162fdc2c1869e8ac7197c10c87ef0c8a16c430285630ade160ca878730912f086438547558aee3a74a8b470ba456190e03183818b06190a1b1c21f070219240a681790e161aa43aa844f06c64e8c4958877233a1e56b6591448eab36441928e288703197c10c84a512b50d8e2c3860b0c0e0e0439f85870cbe08640e384f30f2a0d8ca80470b8cbe087c10c82c112b61aa4214844b0b0e192434f93a3125621dc8ce96cb2fd91a7e305860709e62fda214c64f16f6302c305951086c7018c2b641798cbe08640bac5872456071c414414d829a05e46cc414d82ea06cc0a6424f8c220eba0a6c17902ea053412742f7a49210a479892e5291224c2127c01d18b905360ba824f029a05d408985890cbe15ac3f78219038e0a04499841d06c5053632f81130b12159c2b586ef0882086434f814c849f0bdc0ba417982ea093c0d98178886b1f2c0058da30f8636e20bccf7302f2314a148c6150c122f1a0bcc1790c922f3c44b8db882f3120c3308179103a0864148845d0e150a4621a8dc482f3086421a82911b89055e508817902ae173a0e3c7550dda071c0a984c0849f093c0ba49678c2a18245c549618c122fd42798bfc92bf193c30487349013361c3e18d6a8cbb11f419f83f52dad093e0d984830cc2093c32e96868e1712f4404465d849e)))) (q (q (ReplayFast.packedGroup 6 0x196c3f7893c8b571c042b887708ab3003c163857d288e125c60c8cef19b21924220846b0916238443b97e7018e15646789831009a029465545598ab2185430887bb173a571c671455988d6122c47388dd0cda15c4ae98ce2892f25543ec43b98cb61624a67430b8e160522163c0831b310a7e77b80a902b6208410741a182b60a7a0bcc57702f1053623886510c8e19a489095491256068443b840b01724512041c14d01060ee40078cbf0ca20b1c19183f9030a0bf4a62830b06520fe40c282fd0c8e125c6a78d490ae218443358665070624aa24bc3f9030a0bf40318647092e24acc1086690c2220bc6d844978c8e4674c0183838f4e10a2185c647186a3124334892b233a1f541948c4e858f003c0a683b9010632fc1638325298a04e432398211252465cad9892f120a24ac8ce88770c120fe42288c53089e519c1138ea723560cfc06387250f4e342c6cf8b3f2b8e154c6cd84af00690b1e007814d0772020c65f83f908a21fd4a6282c7186a0c2c30486110b561aa2185c44f030a19443238669125224ac8cb919d28ce1fe419f87a72a6e0e0a163ccbf07f211443fa830b058e181430486110d52125c3f18b40892f06141fc96270f4e58acb1142c7889a194410a86470fda19a4a88892b10ee4674a3382270ff60cdc19f82c7167e11c4456430ba98a32fc32886470fea2c5c18598210cd21aa43f18c488617531449491970fa10a4630486a88107003c0a683b9197e1944041846d088612848cb866f03220a4430286090c2246bc21d830b030a0fd41d68db286170534323830a887704e419542918772110c328846d0942465c337823d0c8e08543f6814d03aa19a449588771d2203748d78c528107053404186110521020e007814d0772020c65f86510c8e19a44958877233a46bc623844f0f29020e007814d077232fc328864703aa46bc0418a7f1b56313c23684430942465c337823d01ba21dc43f88e1125625f421d849681bb01742ac82248107003c0a683b9235e0ccc65f86510c8e020c30286090c22190422c865508da47e411d823d032203d40c28a1106160fd438f820d04d2027406e430b8616312c44e8db0861716b40c287e30b9e366c3d3830a8cab311c20c8da48c83191c148846d3062352c2d5c7e31a910a4614887e31b49020e32886470cd224ac8ce8fb90fea198440f8c471d4e1c9447780831a1915f609c8330877305341dc8dc487af0b8c49243b99f22552c21a43838ca22d0ca888d4b2b66351214fc3f908a208ec11e819101ea081c373809d014610bc0628abe852f00c432a42918c12369a13ac1a50305058e3f78463128505360a68d9882bb00c4011414d801e05340b1815d179d05e60d2867482bb1854ba7815d293e11446298649197e1944c1b8669125616ac6d14163801e05345e7815d293e32fc0bc832302c637120bcc1810ca21854a4f87bb02f23d740ad8c530c9219a449588773002354a0bcc61518a6192441d4163a18224ac30a8647306e11441dc833f07e6519c6278841186905765e78163197e05e4192861502b905e60b18cbf2d6205e4860892b233a09d419f83f30c8e354cb17980284eb05e430a8647107505e6ba78dc482c7190414f845102c6016c09c82910c9e05e413a8b0517962e045e6857727461994494892b0f4e465c43b95b32dfe2f040ad838284eb05e414f864102c6016c148813908a2066413a833f07e60f5c8608297168d0f5e495892d010a0f5ca338b17071e30921ebcb47071e344213ac55703320a4433081cd1b3e2cfc84685770c5a160c8454179853e19040b1805b172e0f5c591416388a2058c328857d0c2a05e432390c1306e24ac1dc833f07e6519c13a8b1682f305e45a34641853e570c0b186511692354c6e180211b8915f65828bcb176600845e64557833218542ab44d5842e1c2a1dccda11a8a21046cf4163997a2e5c5918cbb02c6328214fccbf288e59fc0ae874d053e0a420aec65102b90536007814d09aa0ee45e78f730c8232fa1dcd5a7077113561dc8cb317861684ad38dad218224ac7b985c1188d0ee63308955103e0ee407484d52b862f3c2be86418ca211b40f083b118a115f67928cbd0a2e193c37b8cb68a2f191c10044d5877203a43308955103e32cc5e18dab1b5a4304495919d2b86311c75387251a1a154c38184bb2f4d0ee64aa8f730a2e0ee423684d503c230d4627884118a1145e6598bc31b56351c4208dac89ab2f2c5e6857d17650ee665e8b97197632843238516829b0ccc195873f00b60534ae488c2829b198419988192fd60caa00fc4bb2d2a13543da81530a99003e00f814d001e36bcab580fbaca210d2007c14d003e003c9018dae801f007c6cc80fb001e007c1dc427584ea31421dccbcf112e0a441dc919516920f5e1488297125a0214495813908a259fc62983d70b570cfc1f994671b890f5e6d183d71a250ee65a48897288e0a5c495887718a6545c6a942978cda15dc6278ed51b6d09d662787f1186905e66e08d5104ea3142007c00f240603ea007c01f01f6003c5df974f1b2e191c1d38c4502f2364c17988c4801f2f3c330974f112e003ca2383250c16193c0aecc53169254446a940fb803e05346d7401f803e480c0ae40b5af6e537c073841d01be10ac0bb82432d92051a00fc0b500b603ec00f81392ca21f2c0618dca816b) (q (ReplayFast.packedGroup 6 0x10c419f8343023a1c2c17181cd0fc6212431681d9031a069c2c188ce83b320ec1c2913926a2153c29781d88fe71fcc75447b599361ed4647484990d21f8a3f9c65b0fe521062d78152907744ec2e28384905b5ccc49542a185420a9485990070282399a3efc077245d07662f587df03b220b23efd0910fbe423a3f1c5d50f964a54005472b86e2206237ac44b0c920892378c33f08a2484475d46b3a28a5fb459d4663838625022abc34b2402062a197c6b30e325514395429f8d3e2e4a0c5c29f065e0684163800f0fc6062c194818b0aae2e9441d89290dea1c14c10455787e611d4b67418b87e611d42288661209e062c19186f083172e9441d89290cc62e4c0c585569077465cb278b108e0b191c3248b908aaf193c2ea87050aae5132382c6690cda191c38247e3853e0684163800f288e2e945c986490c1211cc89087d9834a2f9a382cc070aee2c3a331c64f0baa19249d1866b0aaf0f0c2bb9302830756cc0d2919712525134c1086310cc6060a1d0c45107410a7e0d0832f058e003c14f441b866e106a292ccd10faa329214fc60b08a2175429284730332218c318886f0f7e155c23a833f07e60a7c3b78995095201dc0e5821b0e091bd6ae186f48e0b0dfc00082dd2e15155e292944710c619242ab8c648a4b1c14192852507e60cfc382974f08a21bd437b88c519fe24aca338c208e0b1144330852508ea0fcc382967f209d1c1629283f308ea114433086f1209d1bd61f9833f2e391bc61f9905e8a4b17540e68cd503360f6e1ed83d7a12a1274843432f83420cbc1eb800f174a14944aa8c0a8a4b18247de43d797e60cbe19781a1058e003cad383d708d614944319307232e237cada8ada85eb4bcc17a4525ab4e0f5c235864f288e1bdc462893511d256d41d88c9c87af0f5c43194470f590f5e66f8647118a24aca23826718290cbe0d082c7001e0cbc05683d70a4a511c378846b0c9e18247de873517211bc6235864f17461824358452597322fbc4dc8bf11cee2c24a238b870caa181c44e8be887af182c1eb91950a4a218c0f0980f0c8e465c64489292512169c2b78571163e5fd407492388a4b182c32786f7118a24d4474846b24461cd460f43d78c1646543d68863118a337c60a8cdd125624bc2278877233a241411387fb018e1c942a98c95095e12ec66b8571011e1c14287432f8342193c163800f015a511c19783d708d65f3424588df11c2465c43b919d0a4a0854aeb823b0202067c37889c9171e1dec60346f188d65f3424588e110ee1bc43f6864730623a4406e8b7e8de311acbe6848b11ce23745c885598c926082292c55917410f5e3278b8717de2ed45f880bd30a61a1c5f4432fa88e0cba1ddce150ae23892197c32f0c8e192437b87ad188211ccbf0980e865f218c462892b126a467447497b119ba329c3ea8cde853f056c239864f0baa218c0cc86311d3e21bc1e387bf27ea603491241a183420cbc378974f06521aa20d0c6f103420c8c09c41a1801e0b1c378832f19e60eec1fc84730ca21aac1eb86a90d5a14946c18c7d1c8206843348605053e1844716452587ae1aa409386ab07f211cc328852514c230f46c286550c0a0a7c3088d788a4b0f5c35486ab0d5a0fe4239865108a21bd40d085250cd2181471780a923511bd632887e287af361c35584730ca21bd463e864907ae068433486111ea638b237ac4730ca21bd4324902916e2068433585711ea638c237ac6ab19010eee00782c70de20cbc1dd8cf28d57527c1b6452588960ac423982150fda24844b8897912f6234c45b887d066e40d465c82248777361c3ec864907760fcc5ff86ab1c050eee22584730c9219445ff86150cd24484c1b892b0322380c43b8475067e0eec3b782250dea4d0c29247d98ca21f64354949f18fa30f43f1cc7f077e02f406395d318e11f661eb949f19011f466468c43017a31e20d0c92b10ee24a48cb844b2fda089406381a0865f0cbc3f187d0865f1f64197482b8b0e196c3d48fbb09b220860a98fc4865f016c19748098146240a3f8ccfd18422cb4adb8cb08afb15f460e475599f62cac6578755183d1f8e385974b086e030409e828e8fb3196c02d85871f0a05d23e8c93b0cc22054ba543bf85620efc3ea47b58faa32723cbc60509221f223a6c61118cd1cfe22786512a92448433491f101b91bc639f874d092e0b1c3cb81490b4225547b98e450de2320427986111c611bc623986f08f57031cae947978e7e387a3cac2b129551e4632d8175086e20ba3c1c1850c3e56a239fc73f092d1d9e3088e148e9b125c163800f0e7e052466c846b0cc23dcc60c86490882122c4708877233a5f9c063837119e246f43fd473fab4e198432d87ab02e91bde3238649183d007e2cc801e8da7161c2a646ad8c8e1b4a341c43f188515f660787d5183d15665be8b9512422e8a24bc4971c860b1c2be94470ab2125c34184730ca2049c05686f12fa2122c46f88e1232e21dc459919d047a19bc07f81010d5a19240f08f8b2fce052c018816d10ba21843b18849049a2b9481a80d08d5b31fc30886470b121ab2378c6510e6a3ef463f4683824e386c55b8c69015a38742c486550ceb13cc0ab46558c9211cc32891212a9219a402e80ff1256467432a46659f7a3232248c5ad0cb6133c2c780a90a7212fc248810b0acd1956490840a8c83) (ReplayFast.packedGroup 6 0x49341c241d3803e06140e9800d0406007c33096990541080e22883f92b9a10c41a141dd8c8e192462041d3a88e074c0ee800d24020d2c00f81d5305a061410186510cd224ac43b830508a20fe4ae6833f06e2266459d8b1f16b61acc37a84710196033c8909549033a00a4b2443718696007c0c2845107f2573419f982d0ca219a4495919d1252465c0ea837130061f543d3962d0c3e0c7c35495b316b10dc6c168b15166e261c238873e860b60b43288669125646741a5801f03aa2c6c5b2898f23561cfc3d3847108520fd45ab4203803e0614c168b2b16262c9c22883f92b9a10cc15a892b2746080a15ad19d08521e9c15241d3a88e07740069201056a074c32883051b22544464643058ca2007c0c2845107f2573419f86470cd224a44959197233a0c14a8898030f4e58b430f831f0d5256cc1bc43058ca2191c334892b1252465c00f818508a20fe4ae6833f060a11c4ad991210d520644b774305a33a30e41c191aa83a7003490081dd056a074c18f875483a7480437b800d003e06140ee82b507f20c140e9864f0d52187cb1687a72c4e3082182d20119610ad600f818500fe1eb41828651056a19a4495892f233a24141b8844d2a22600c3fd8c290f4e1c94af1958b18ce154c38385730df50dc63288669125646741a5801f03aa296461d873f235611c43d3900d07ea10a2182cca7182a53f4a8842b598da54446ba42a5a356600c60741dda88e0772151c36719d10a86304820283bb077424186612d32007c14ec82f12b90a663d3962c83bb5f340ee982d2582480459641dd89061984b4c801f03ba080e41786a883bb193c0ee86cf0cc9077690086f703a719a4015c1d312550036015801f001a0fe400f86612d3220ba0e9c877053900ae006802b124a4934b424057ab66221448b93c280570d2c00f800d07f205241fa82ed0cc220643e59007001618240ea91091d6e080c84a907d0296015c2ee802b21e24cd486283970dc24fa41414175867e1ce40c68170801b007c8d49201003e05d400680c19f220614b4287bb040e0e144a594b6801b007c8d7817501821814900801f030a187c31582070d521c54006864f15b619a4494892b232e46743da95b31a42347c6808921184d05d600f954b08f60304330833508a2413a060c60524020c7c0ba81d3018224920e9c01f0cc2206480390d71996074c103819103ba0a6415290c50fbe44420eecadb224211c469141d3830a007a0bac31f003e552c0ba418d843a228a0bac01f11ea0cfc23d86052402198440c900721ae061430f862b031a081c7f294bf21ca064487884e92fea19a4494919702ea0a6415290c522220a1cb948712801b4b1c1c9807703a64c4c0069372831b170c41d4175992e19bc692405b9a0634043478c22803f007c1a5818b06320d2c0c5801f0cc2016c18b9699061e3c9418d881c80b7007c09c87e300ab007c1a5818b0636007c22c834b03160ad42ab866100aa205418b81dd02ea04e402d9699031a3c9441f41dd8cc20d2c0c58557003e015440a831708b20ad40ba81390c9e5a64792883f19c233fc23283b082eb0d2c0c58319003d015618b8802803f0a840ba80550cc20774a23801f17ea16644b08966803f0a843028055003e2da2150c2a10cc201540ee817505460d2ca23870518162fcc4e68b9308da1cfa151c2a10cc201540ee817506960dc41828c0b0c8e047415191210fb21aaa1b8c3710c8e302a1b8c3f3067e11443288669125646746058bbd3006519c3d3929d17250c1633081dd060a135438243058cc207741a584d505471944334892b10ee0474890954900ba0a8c0ce8c0b139a1dec5c942a3936a2f9439f8b84854305d42ab8ba483bb5d3c1b841758c2a05d432882a1092a511c0ba865103ba01541a5818b1aee31bca88832116cd0a86a2382a102ea11b40f0865103ba19841b888ea854319840ee83711c5105d62ab81dd0542015415187f50cc2206428b8f250c9a05d47f242a38aae3382150c1dd0aae19841b88cfe853b308459694ff1961077602a834b063e062a08ec47117cd04262bb857116d9038e62f86f51ac5027e4a988e681271f8c5ff407b88965bccbf640558696062c395805511863ca42f8811c80ab0d2c0c5811d0212024c30280550fba027a02ac11d0b36015409d923880ab1cac80380930c0a04741a5818b0b361384084812720ca051c02a80e309761f7487285410a720094740960100f62782049c72b023a1384093834b03160bb48848093028204f429a8521207a4194888932d21e1024e3959109023a155c1a5818b0976187487280930276574a049d007005e138425988f7108623b492c831d0b36049c832814700aa038c740809303ba0a7488896010a3e27848788305262e44620eec403039a435c0ee9094853b3c94150829d0546435c86290b3050a408a3eec5b10fb91af62bc85410e1e1af4a94472b8cc220741a5818b063a0472084c2bb0212035c062468b98fe56cc6314377822a3aa212ac6890d1609520a8d69506ee549a08ec11d124a3c940a883438c12076638586a882a3047449294470aae0d2c0c5974b03b211ec0a8833483b31aa40c687f10ea906360e68ac50fc50476330872b102a047424e8e0708620cfc38582e30c161f8a08ec661102a5a14399872b08a2609c3dd834b0316155c24e83411c0e))) (q (ReplayFast.packedGroup 6 0x3372015c34b001a068400780c101361bdcc10892b233a007c0c2802b03ba3d72015c34b001a003c04d8c2100560ca4067844b04260d2c00f83f908a200340d0800f0182026c37b98211256467404182b119fe1fb4a3383630a4900ae1a5800d0342003c060809b0dee00aa067c34b001a003c04d8cb081830d2c006800f0136007caa581a10baa220204dc34b001a0684304809a813f46bc00f409b803e46bc04d86490c8e027c646409b803e46bc1a5800d0342193c334893511d224ac43b808308e644840cf89292a92040407f809b013e007c0ea80c1038a31bcb29853530025fb45608296818311cc1a5801f03aa310cb298535044a089c533829681370d2c00681a10c120d2c00f83f908a2531404f8185001a06842ea80830136191c32480dd067e11d438f80c105fa1b9cbfa83292b9a44eca5f82a909cd0306323982d2c9e2014441409b8696007c1fc8451001a020c23981852242064406082fd06f21b9c03180a3013a109c217843101362ad2060c34b001a068404184732242064400f8451298a027c2ea81d5018251843b78b331d7503062399121034a5ecc5ad819d131a1cfa04fc34b001a06840608609013d03061a5801f235e0304b4287252a961eec22e800d010611cc10a81850342175431986490686033c15881c5087e246446f88d304ba5ae2067c1831871027e1a5801f235e0304aa5800d010611cc0d0864f0baa0754aa48669224203fc494892b126a06948cb887711d2027c0e28c5f01c65fb4067814c813f007c8d7954b013e30e2060c34b003e552cb4287bb001a003c1fc96232b560302152c57719150a661c18d6a83a707147298798833b11cc89097b3034a2c6204fc34b001a068404184730c9244840d28d6a80af1824101400d80ae007c90091af1842007c006878307ea074c32491af033a015c900809f056a24ac14c428d87d645ea04fccf1013e3272006c1d3033a003402b9201051a0a9466a864908d21a3c1ea88e726ce237406398211fca168491c86db0cd10a9632482a519a6333487b8524854b192434788e711ba0a66c108cf2851b16b400f861f03a6067432480572402335434788e111e233fa0eec7a7054a33fa0e9c957033b015c900800d063a33820aed4c5184100ae015982081bb318c0c18c7e80b721dc29a4057801a0c8400f800d235e061406e81d308da015caa583f52f9a016c0ae971511be465c3378191051a0eb43df819d0c8e1ab456d97f519120fac1e2419d803e015c1fa800d030a074c8d7846d01ba552c02d815d2e2a237c8cb866f03220eb4470919d060a18143e4839f2c5905761a5801f235e03740e980572a960fd402d82ed03aa032a02dc1dd00b630f4611809f813e59ba02dc1dd2f9a11b4328834b003e06140ea805b0cd21814b1687a702ba1fe414c837712e10576c108d8480b70774be68929125624d48cb887711d219bc1be97df07d6341a02bc1d308da03741a5801f235e0bb40ea819d00ae5c5446f88e1232e4674065868b070a191cc1895b318f9015e0e9834b003e00348d7819d2f9a11b406e831d024e194417681d503ba0574219805b00ae19bc302829906fa608461e437d88da194429a84a080af194402d86690c9230e402b8c3c80b724d4474966f00b5074e06e801f001a46bc18e865106fa552c3d681d30cd619a428b81570d0e608463441d3803e003418e837d2a9635dc495919d03a50df606e801f001a46bc18e8651099e0d0c324819d09d219ac33485170ade19d21a1cc5f030631a20cec661092a00320a6c23d047601740a5816d10ba1d8c55081a5156d03761a5801f001a46bc18e81270ca2061417681d50c3e3e443c1814d08da5f340ce83430c8e60c406e90af05320df4308952718e90df6323846d0ca2217c1bbc5351d690a6600f818510ee21fc470897d2fbe5f0c1e3829881bb191c3f697cd08da194410a8929125624d41d8919704a621dc474823d01ba5f7c1f58c2e868711b42d6861f2e2a238c473883511ba0d0c3248adb0b9e32241f595270e061e9c1be87ea8687194433481d501961e5a0cec15d0b5a2c0c470919d23825f0a0aec65108da10cc11e866f03ba35a46208a671a0e0f440ce936702ba3e2a0a6c01f001a46bc18e8f910f5a16b430f81270ca206140a683bb089a10a44b8897b10fa23741a5801f063a1eb43288669232e07541bb8343047614d68cb87ed042a08f412980dc86ef0ddc3a64429a382600a1ddc7ad0b5a187c7128df7077634a4381866b07b224b4a9385cf106a1d9c1ce414d9ac630ec6ba8a59029a1844214451f88da60bc49a4517b0423872274c92912560ec48cb919d09d21f546fa95b31c3513a670e81a51bed133e6b181831add125618e96868867465c46f97cd094231043478d688777187c24883ba8853549c6b643b18ca224a44959197233a19bc11d84711bea37dc62f89211ac50e5ec10836c868711c46fc41d383a60d0a1c2cc630faa382a1c1ce0b16ba0afc63243798422081c30297dc86e3079c59e89a71b1d0d0e71387d51c5104165908c810c4a31e2065c6cf0c9211b432897151f16237c470919710ee19bc11e97ed00ba052c06780cb02da0414426885c860b10fc96042a18cb6159c2678e1683a70c740e942038ca219a449582150fda113c748873e801b007c00681d3030a2494b4287bb26a2) (q (ReplayFast.packedGroup 6 0xa762798b5e849f02846bb81dd014200e4127865116ce544415f950f0ae6384c754895c849f0774050819d0072337459395b7057e337c32787ef049d077663780a181420774367819d001a32c4149c6cf0c92395c1f08cc883bb07740508039052611b422086490916238443b82672fce1a545bd429383ba028401c8b3d0c922de457a88e11f8221dc2b897e704c31eac5b741dd833a00e459640a19886077414b8651014200e4006843f1eaa09843238c5d18a63234737873b029257243c682b484c30a5c01c80a10ca210fc7aa81dd08da48546298e6f12b9077662182970142198401c8af511ce2374b4c81dc849f20bc0a441dd99160a742d340a1964200e60ce80a129fa00e42d0824f0f2235dc13084f303ba38a2130c64902ae19a449588772fda031c42982459c52385c1228e1e849f028463741dd8e7623ba0c9c34318b9035e0068d6081973da46be40a18072168405082610326032c05484bb0c56574c33e969d0a72035c0a985af0525032e0ce84f5049e018c32880cb03ba0942065c0cb0c120dda065c00d0196377a127c651033a13d41638db307c2093a0c9c0390b420be405484bb0c56574c33e83490a72035c3b9819305250be601c80a104c21e440068c4318a6317417c8853018e074c1a1c25f18650be663c8c81191a181c7de4261833a028427a8039052e09843c8824d9fca093467942618b4202a425d862b0af23e2c0ad95c910825c8a0eec61103b9093665f8ceb0197181c0ee40a1864200e605080cb00721984126881b2e96387c082ce29113a0412126c7ef105e182470f41058c0e385a050c0390142032c71386490ca219a46bb892f106e24ac43b86492fda031cae9979d0e4a16ac70b40cb807231ba050c19d19c200e601c80a10c0a182472184910c120be472140a181960d0c01c824d06fa181408282610b3602846c342619afe15c47e041058c0a181c6bf80a90976166c29c95d309a6035c13085b102090df601c8343019609343248af511c221dcbf380c71f8215c42b7923906c7018c3048251905e38c2126cc4315ea23848ce87d50c1232043208c8c819700e406586090c0a390c30884911c6d032e17683430072075433083630196093440d974b0c12361a126c1d505da032c324846d001a1fbc2f886091ab20f8430893670f5635e2065c4410c9211b4328812701962bd47c588df11c205a40b0919710ee22cc337823d2fce008c128824d100d0d8e1a1800d06c60df461b8f6918810df657a88e1233a1f5464643638fde00e42f8860919010d0e01c819d06860d8c60e84a71f16056c3048cef2a4e18446734363833a00341b1864906fa0e0c1c28ca1195e11ac8ef43858c9213d4c188cfe8707328c1639199198d0df60ce86410c1233ca1b1c19d181e30440e288e1233a15f43f78609105e30621a1c039033a0d0c60e837d19f622740318ce70c0e0d8a1bec7ef0c120d8e4178cee868700e40ce8661052e0d8c1a1837d0b1233fc40d84f32e9633ac303841486fb06743f785f10c1210521b1c19d19610d0e22086492e2a60c447088772fce031c67f87ef105e3f9490f856f0ae248e43048ce2852f0674610414b8c3e124201cc297029600e43248c8a8073052c3248c43029619240b6846d2e2a147c46f866d232e15bc2b8866f032200e2149c62b020b5c8c26981548073049c0828c79007202a425d862b2ba6319429c84d304f905b60068c5c82971944334893511d224ac43b846d224210240ea8af506860174006882714a6461cbf38031029605b405c8292852f0d8c2b78297033a308467580a9097618ac44e867d0af214e467f8733099a04dc0c985ca86c719b40a68362852f067414b857119f90a5e0ce800d0cda0a5c324814d18250a5e336893511d224ac43b819d001a162414b8c21230e5f9c063854f2566429c1ab848c86c70674006836286ef0f841d74363926a23a424683eb19210d0e21e92c0852f0034664405180a250c427341b5897e174ca1c8050833b06740d982190e161aa40a4974f294d06762de819d036a0a5c1a183630ade15cc179837d2e9e16541bb437d888e0df41bb873b2b9235fa1bec4f31ada58dc13387c71a910dde10c83051af90d8e1a18649052e06741b1974f06ee0de6327899b1b210dde179819c86c70d0c324864f0cd624d447482971aee59bc684434398860a5e0ce82972e9e06d4327800d1436317464680c12ca2319214bc19d036a0a5c2b9856f0c9e286c10c8600860b197c37681c70ac50bceb1b800e852f06d400682970c9e543c15ad82918dd0a5e327950f18b906d60d98b3d0366067400681b52e9e2d545bd80c12ca22d72122c2f3077906d600681b3033a60b45908b55036a08962ca8b7a836b2d9c32782250c1260845ae81dd125606d45a4887702e61764bf684c3018e54620cec19d298a06ccad7419d833a193c0d99651053108963249821126a23a40d88b6683bb11ac39a41ada40631ba0cec38b0baa13f20acc4eb1bc9045e8088159035a045c0fa415988fe1764826816f0d7218ec0ac414d87c25fea080c46b18a5030630480c081c7091470f40dd8c122dc2067c5770ed903061e78492813f061417e409b965a0afc610402b967a40a46c7400d813e033c1a5800d001e030404d86f70342020cc10892b126a467447481c50056337c60a87d504ce) (ReplayFast.packedGroup 6 0x3400480370fea014462a85950539014601b86470fea002404d80970ca200e4a62800d00a224ac8ce891f18b901463348607053900de0048039298a00dcba78c76806f003401c809b298a00dc62d8b1f0f9230c42b9866d04be24bc45480d6806f0a8c004c09b012e194401c94c5006e002463a8021163900de04d8039298a0674006800903a630ac63a8c7708ae1c54a518284801300e4a62800d0012014438a8037185e1c040c990aa813700e4194809a80a300e4a62816c806f097c38390aa80134b0ca1992b304da09bc893803700a2002434495648137025c04d80ef1a6a350432880bd1a8503be04d800d0cc203bc6ef825f102a5e8485940ef8136198438a88150e0e444204dc039012e003422b87152946026c22580ef02ba34d432486510c22042c334892d106a093c3808d40849f42ac1ab835c82bb097c14290ab0e0e38da077c09b0e2a377c68c844b0c92194410a86110e0e19a478590ab21fe24ac46e861f10ee03bcbf683f708ea0b0c18e92c700fa0b1c2bf84730835026e38a94c518ba30cca6282851915025e04b824f01360ad416b8039298a067437b815d05f2247c4bd887d2a2e2cb217cc2b5033a33fa148c79105210b5e01c94c5033a00346098cc70b0e13ca04dc19d19d61844006819d0072531415a86f701350ad604b82a3ae9e00e214ec7910d51093e04b81b5865200e204dccc919fe327c3d7891f0e0e0f94a1b4097807253140ce809b012e1fc467f409b833a33f401c87ef012e067404d882f1fc9026ea62809a82bb06740ae8038812f067467e8039298a06740068661053a02a4315824f102a0a8c0da90b304be025c44e8c0c836b09b496194330369093e14e803908ae093a14ec19d0cc21c5415a88152b7a0a7215ac00d033a00e438a8cc908ae528c1428c9e8547304c44e8cc6853b5bdc64e80bd192d0a163818284852f01dc916428584be53448a7424f815218acc1384bb0b362852122c02b1aa509061f297b883a731546ed8b4d1982194415f41af8dd61862085c651105a19a2082cc5d153219546f640ef9bca060c6e540cb8ce25de205dc64f017503161ee8416817718248fe4097998e097c64e40398072032c6bb40398072085c385800d007202ec06580c516ce025c07781491e820d9c70a8647072d03be495919d0e2d025e01c80bb019603145b380ef06ce025c70b40ef807202ec06580c516ce24bc42b817f06ce3d7c70b80c70ae6542469540d787ca5972062c0cb017600e410b800d018a035c6e88e250b2a0c2a06bc19d019653f406280d7004238a2062c661103a035c06580bb0072526c0778e270aee0312077c0cb1c4e035c06580390cc22074a4d87250aee24bc41b94731a550316a2680c50291035e06580bb16cd032e082803901de02ec0ce80d71962042c0e98367035e025c06541d388da19446c8864706e1042e01c80ef020a035c0858367012e35fa0d7c00d012e355a085c7f5033a00e405d80ef020a035c658846d0ca20034330881d293603140a4889b1eaa122c46f91970cde08f4ad981910215035e077819d126a23a406b8cb0820b03bc05d8b3c81af11b406b40ef81de11b405d8039020a191c57a88e720ba23743d392d130420522082c0ef017600e410b81050e1619442368af511be465c11e866f0322239c46e843f1eaa0524ad9810b8c1203d433085a70cda15bc2b9812d02160d9c31583751c9a207431e901c821738dc6d98e391bfe214cb968173035e188a082c039042e1c2c077846d0176003408588df0209042e8cb80ef0ca211b411e80f50176052433781912b660034085803902fe19845aa8b7b16ba51347af81730ade031c06d8623035e2d240e9825f166906bea97846314860a140ab881d05ae52ec9a191dc82af118ca4d87330481042e49a88e908da0416c128b5481df02ec01c819d001a03bc10b81050e162cb40a4810b0ae60a8c2ca8cc8821760a46644105965a1c2c7f281050aee33f2082ccfd30a633fa077c0bb007206740068b2d01de15dc2b98cfd06ce33aa077ccc9042e5c1cc148148818b05fca82854b1ebd02eea7a8038814303144818146807302ec01c80a1035e03bc12687910b0e09142798e2881df02ec0d78649014200e407a8115056a19443c88157052608f4aa48883020a099c70e40bb8142389c14b81af014200e407a82b50ca203bc05d8d75167215dc12740bb81762d94c2980bd0ade0a72077c2b5007202840d7864901ea0454085829301de385a15ac19d0142338214bc1af0c92028401c819d0fde0a5c6b98cdd0ca220bc0ab8e1b14362d8a14bc0a1052e35da150c589126d0a5e0d7803901ea02ec32480a1033a33845b381578fde20bc07a811502160a4c0ab9548852711cc6d7424fb0a635da085c5890216043c49b8155097618ac2d885cc849b161cba941dd8c56083a0d7cc6f014306bc0508651007203d4236823d232e237cbb941af833a32c40ce81af014200341498b2c835f00e40ee865101ea11b411e919711be04540d780d7b04a035a0d7c46d038a60941634173835e05ca0eec0a10072067465881150c92067427a971511c221dcbf380c702d6018c417824c814300e407a800d052e1944236823d232e237c57a9825186d00e60508d77033a028412794fd0b0e077401c82b52a22543c2b982a112b90ad601c80a116cd))))) (q (q (q (ReplayFast.packedGroup 6 0xbe62d0892685ef165409c42f3a4560db2178c70b06d900de323803685bb118482281d30f4e056c2e842d7827200aa0fdc08b2df21c042868752832b1654354417b8b2a015e323805682df2c945a9864710c503663058892802751d40b781fb02f6004c06c417b8cbe05ec0b781951cd10b2e3278bfe8587548c35441c9849a072215bc2b128d90ad6bf2830c85533834bd28d428547193c2b986070ccd0a767a68b5c839701ac0e54299a58650cc11640a18146051409e80a082db1fbc429816d120d0a4e08a8e6e850f0ce4158825f04f20f2c79683608203038c007824f241e06ac080853d11ce23749448571097a09be33e8c78849f06ac071800f241e322a101c7ef048901461a59203035617540268050835706ac101824f04de0a1ca4f860b0c9e191c3348929232e01546ea8055301e3322143c1ab0406182c327826f0c8e19a449580550b42170462e426f8356080c02a826f293e37540d58203049e01546f78cc92c66060444d426f8356080c02a826f2e9e37ba137c1ab040601546ea81ab0406093c02a8c5d04a30784664424f84060bca106c60b0c9e19a449a88e9113e2192101c5950356483c101974f293e3232101c34b0356198410194e71032013425642038356483c64681ab241e1ddc0c08c43088a31bcb198c208357168402681ab293e5d3c382820d003e2e0c1018bda841b165402681ab2e9e302a0d5c04d003e06ac5ee42038e9e60820d5c04d17e6013402e873b040601340718ba508da06aa101c46323d208cc2e49262835702ec5c9414f8efe1a62071c04d2e9a1f8a02ec59518150146330974d103a0ffc1ac92952e610136015831900560c8c13780e3009a00ac00481270cc22074028805d058e053c06a81ab029637320d5c65115320d147ea8dee829f062c02682350c920754c10893511d20a1c10189251ba90176028818b01c6053c02e814b1c3d017602684470696194407180a90c9200240ea812707c2093c2fc9367075e02e40c8805d0c0a3e2c0ad816902c208341fe838b0356219c42380d0829f01440c5804d04de198440e802b017616547ea8e2880a309bc015814f00a20a6424b825105250a660288cc88527053c0158051009a257c67040bb888e192405d414f829e119c924825189ea33820a7c02b01c6053c2c780e104a1053e02684470c9200ac05d8ce10b1e03860a780e105ed080e3248609040638a2128c14b19e5093e328846d049d016e02d88e081c700ac18c802b0646038c031804d0c92385c6d9844108d6122c47388dd30420942071c02b0632038c191802a81c70a4c137804d024e184407182991b5e389c7148ac70caa338214cc64908820a64960826c853313d41f08259075e194467f40e38cc220740158051053238a42ca80e285331844884802b00a20f8480190d6852709bc01582918cc21a5a143c04d088213d4245426f864e00aa136ccc904da193c06a426d99c233fc27a86b0809b00ac193804c84b360948d894d4849f0f84bda41b383023232026c02b06460132056c0c912110136015920918de013405682591ed23232056c1b318410136056824f005611b4bd48725009a3232056c0ad18b909660c0802a849f00ac0288c2081af097c06b417587ea05d2122c1b30cc5071e2c381c683a7183c2a141b588a20aa204dc65f0135069e32f856c834311bc3ca419388aa17d2000c00105b9062e236829282db043c1dc415d8b461972084c21b0d0103be1638d9480130b04004405583aa015206ec34b031503561a581a081070d2c04140c981aa0ada04dd52f0b69025e3f785de80a30c6400740378c9e266a015c051006e00ac35480398c8620ba01bc0090fde20bc6c3802b805600dc3248009001a608449588771ac235fc3d586ae805700ac2708063001220bc6c3402b806e00e400483bd125603742b88009005600dc3248096805700dc1de892b0072002406e803908ae5d3c01b83bd125e20dc482892b10ee24a48cb86070c9e014432494c5033a00240068571196256cc3808b3d1ac200ac1228299303e1abc0b0817302d2031c06487710e4a154c40595ff095e130c2e18137006a142c28781a7050e1bfc1784051807200240288d7f00720144031882f0012361c04d8037007200241de892b01bb363cba782671b21026e2b8858900721d8402887010e2a43d204bc00d06f2358201bc0090072531462140098136025c01b844b0c92002401c800d01ba5d3cae4873701de056c148810a81df18acaf197230b5e1ef206ec09b012e00dc32480090ca20e04ae980c72fda21dc495866901ba0afcc108e428137002401c80518652014201bc009006e1664077844d0c8e13b44bd88dd01361fd4c10829c81df00dc01c94c52e9e323204dc1b5006f00e4a62809b006e0022010c6510041026e00480518c5602a42cd84bb0d7900de00695d30cfa031c3928b2118ba322c2bb88bb1865002604b86510136002401b8b6f06c6544201bc0970012026c00680370ca209643248b550c2220cc8e84037812e1944004825901362dec15180970ca2002412c8037012e026c004865104b22de400480970c9219443088669125621dcbf6892f106e003401c85710e02031c22b87710e4a0b2c2a9880b0f664acc8544037812e0024324865101362ddc084866b125621dc01c94c50fc9002604d8039298a) (q (ReplayFast.packedGroup 6 0x24ec07bcde52ab22ffa048c649009a218c5ee8c09088e19240269821125624bc43b8837044e031cbce95d30e4a16ac5fb40718e16086c21b82a1051d00d601a8009191a01c40d5816d190101c66458c8d009a037462e8b93024e06cc621807112763202038c61507ce11cc328821510c646dc0cc97970c6618c44418885232e21bc0b3978b010a245c41a89290f820d540f885e10ab6555c33640358012085c01a81ab0bee17a472240358012527c10b804d01ba00d4048807101ee1c2c6f240f78012039c10b889f11ce2374057c70b015d0356073816a815f390cae989011c61024671497071c3d01c6073804d18162ffc3f7891b1ebd00d6073804d006a01c45ee8ded0d3a15c4ae98dde80e311cc02689bd087a302424595d311ce2fdc46e860710b500d6073949f0ca201347148bf31ebe218c8db81990c16056c3188885232e021448b892903da178433695d309de385a004c009006a32fa004c03500e2024406e80091842020e5968ba5199254c443b892b08323cbc675400980e200d40048b2d184233fc04186492e9e32c48c98ce08123024401a802b02721fd400486090b2a0c9413640918056020e09c864f00e200d40048c2119fe1924ba78ce10c1213d49024075a16e3d02038c217006a0d0c06e8cc900e233fc2ca82f080e300d41a18ba501ba3324510807100121d84231974f297633843ba87a7232a53948f384f51132226c1ef82571962056c06388df11c624543e9836510e615744b290f9015e22f441a833b0d6a04b43f592b50daa234438c854480e32cb401ac035001201c4041809101761aa409c85e90b0e01d479289f32c0d02ee1638c53241e2f3a048c09100e2020c01a80bb001101d62f485872cd633d410e8075024902ee76591971252220c43b80bb02721aa43f285ad0c8e5ecc05e860511e102ee765919712523d0405d86472f660bfc431856f053d02ee765888310ee03543f2409180e2020c01a982d01ba2dec5888b2116aa11240b2810b08320242041c035005604e404180bb005604e401a80091d96465c4948f41005628c406ac6a51c7102ee0158139006a02ec1638595168d02ee038803508e600ac09c81d516f605ec5904071806a085c03882f101070b1c2ca8dc480e3085c17891950056003401a80711d96465c494802b001a020c5ee90c11bdd020e765919712523d044428917010a221c46080fd005611cc328805d0c16218c0cc86310c8e17843888d9103060ac417a4071806a08940b74035801200d4038974f1692314c3678dae80e300d4004808300e25d3ca95802b0ca22da405d8ecb2f66465c3248929017902ee015982d16ce08045884071801200d4041800d2e9e01c2041c035001204e4bb897eb00e311cc32880571d96465c49480711eaa1b3c21e8c5c80e31564637405796422d9c05d8b54806b002401a83430106085c5e7974f232a36bc44d96330bd20db201bc03b065d00d601a846300121ceca5d94e523ce17240638ad30ade153201ac009042e0d0c06e8b112e9e46545b3889b2c6600a2004c00919fa00d409c802b00ae00246798cb109aa15dc61086490f020e043a840358c9e015c2bb8009006e3324006801f2cfe570c67f86f718420dac3358725125624bc43b919d120a45148d580c70f4e571c2a98c9f19d612bc3038034806f002402b857700e22e9401b85770c1619b49078c21010f17b464f40718012015c2bb8071006f00dc67f407180120d0c610864900ae15dc327866b005624b441a91d70f4e18242ad8c9e80af2cb4004c0090106035402b80871d96220c8cb8877233a24a47a0800d1c6e59fcae184bb1c9a01c4645408796f2015e004808301aa0d5c041847301aa0154006834b010e2decae180571641021eb3f800c801303fc00486511b86021c09c8db91aa60afc26a8c52810f03fc00480871b8a0b1c6e18577006d021e07f80091b8615dc54282c70ca20a74318864918a60d0c5e7860b033219b4494892f125a465c4898905010a20d41f394e10bc617840fd80d903de03e407b87c10992021c0af83aa853b03fc0048dc30aee19443358609125a20d404282c7053a2f3c0cc87111a250a7630482c70056475c3d3855b1a250986770836c81ff002476591971252220c45980ff1bda09843248c8b068630247978e370dbe19f4ae98d8f0e4a031c222949c84c33b2c44188772f660bfc2b98e370702574c72180c70c161abc6048343191503fe0048ecb232e24a481485770c92513409c802b017a034610b82f0817b2e4c6408f2f070231e2004c009169100a63858b70801319445aa8b7900122dec0148139167a0efc05e82608053191c4ce8863162200ac9048b210caa181c20c8b6e80132de40048b71027200ac58887ef0ca23b84aac8b2080131fbc239821500122c4430591b71e6626f444191970c6660b45b38929042e118c206866d167a15c414e978b16de11d419b867d2ba610e43998850801300ac004920930590026015874500122674239840d1642111c33e87e130425524890810b125603fc0b4802910ee2114068822682df05bc583435988b20fd40c68175067e1c7c39c88fe86af3b2c2bb9197125251321a4c6470aee1b7433543458c8e0f7cbfd88c4802303b40084013802600aa1a1d1950055096e305825b11190c3643b86af018e025a16ec4bb05b9) (ReplayFast.packedGroup 6 0x22cc33083e703de056c1bd8f5f0c76031c0808b6f0c5a1c041ce85ce8203101c20880fbac2219f207cc4550dad03b632f837a81bb19843d040578686015c5d280d5a402002202bc34300ae085c06a801f17ba049c02e81d881ab0d0c02b812700121fbc05a8bbd01aa2fcc57a88e711ba0984231823101b6476c1a18057001219847a08bf7252e160c33e8a430e7620740ab40d580ae049c10b82f100ae0d0cba78c090aee007c5ee8609289a24bc4968837106a2ec4a3980bb8a46156a05ac3170d95026e004831b005501d618b802a80af01d402b804d003e2f74a4f804d0012302c02e8bf317fe3da42758ba480eb118c3308057293e039c11985f7103a53cc2e494f880af0d0c58840178cb659ac090805680270f9cb59400f8056013409c4009801208640078013002e480cba781d8802f004c007800904321ddc2f481488027004c0ea8075002e02ea009c0130baa005c00480fb179d02460e380350ad5004e00b80090026049c09c819d179d004e00b8091002501d600780090cbe08642c381c70dda01d2048c04d179d004e00b82d71609003e00480170432370c009800f01760242007c0170012004c62986490cbe003c10c802b009a04e45a4864f0aee19ac49588770d5e031c04b8dc509ee0d2426185e51b5d004e0078219003a004c5a48bcf074e36bc1ef84ab0c1602463858db880eb54043d4803502a6134403181a701da3ec201ac54d0cfa130c01a40578f52161c41486cd09b2191431185b31041012e32f8219094a093448683b4806b018c0d3402986a602d200bc017024e002400780290fea08643858194802f012c01a8009001e005c014848303aa0864901870b0092483c590404b806a0024007801700961ddc00b80290c8e1fd4004800f0cbe044c34c84bd0b1201c42b397a90cfa1bbcc03824308ce015c64089bb1c3d015e004800f0c9e483c3e8824e806b00241d38029002e00240078219003a1c2c5b3834506d900a600b8009001e086401a83a700525d3c646920f0e163912014c009002e00a401a83a7001e086438580571902390c2bb898880af483c3058c8b0aee0f9cc1c892f125a241441b8085106a07ec137872528e630ca01ac02900ea00d402b8029002e0024007920f191a31bc39d814d1e5e09ba01ac029024e002410c8035061501d6093843a806b015c00b80290012003c10c80351c5222bc47388dd1e5e4a2471c856f0609015e0148127002e0024007821900ea015c18540758052049c0048219061600a400b8009001e182c03a8e291142393203ac127081a0cc202bd20f0c1631bc4508c8a806b276c0044029802e002401a80572406002400782191642483c0144057806a0e9c0044035802e0024007821900ae012c01a8075115e238443b95310e16320203ac009043203e201ac00f241e00d2025d82d0095015e004801d001208645bd8b67005200240078017115e239c46e92890ade026a025cb210db22d9a01ac10118dd005e01a80170012003c3fa821900ba1c2c5ff40358012003c00b802b009a0bda00bc0170012003c10c804b18162e4c3f7864900ae2fcc2358035177a4644588805124562ffa02bc0170096302c3f78b9300120864ba78c0900ae2ef441182bf24560b2a02bc323002e012c6058b930c920024007821902726084495865f0619012e004800f069600ac02681390c9e012c241846b087a015c75588e111ce21dc46e8f4100ea323471c8649300a1e2c3574075890600d600486610069012e004804b00ea59446a18009001e18e470682a904f226ca03ac0090056086432f86f30bc9012e01580090cc238a401acfd5094a207200bc009001e086400b8449068600d403a80510856012c5ff407588d6191c5888eab11ce3b1c46e87250e1619f41b682a317ed00d61d38bf2802f00241a18c0b29ce2c443f7800f002e026c130843d0b063aac03a8bf6802f197c00b84792d8606a48268119181607d4364802a802f38a45f986170055002601a8cbf006a002402680dd19922e9400b8cff0c8e01c4679920f041a527c61040178012162401a804d01ba33245d2818119620ac4222807119e606ac907860b19fa3084a4f80e7002e02446708f5f2ba653cc39286330c6a13d444f85c519d6172448c88df0ae251048bf4091806a002402680dd19922e94a4f8163041a33ca01ac035058e00240268bcf01223714323844901aa314c0b2810b08321d7a06ac035058e00240268bcf01223714328949f031636bc1ef83b30c2603546d94091801200d40268091017601c46dc4091809a2f3c163949f02c636bc4de8db8806b00d400481050356024409282670d8504960268bff0832018c32d828f0d9a0a82082c0350012013406e80910c8e0494431821f08e6049c0af81050832184c6ef415f8b12113c32386512a62059443a887f0216465c4be8613047a13b407a8063051e38c2092c04d024e30244e686550b121a7c2798bff17ee3a143854091806a191c2398009009a0374048886301ee03fe0388c8081ef191c10b949f002e1c9407b868501f31c2c70f40f78c8e3b1c6ea40918c8e11cc0268b93293e005c5f987251d8d00d601a86510012013406e809101ee209460540f7801206ac328804d01ba05b407b40918c92013406e809101f2302c6f78e45088e059408583810fcd03e6328804d01ba))) (q (ReplayFast.packedGroup 6 0x243f7802b0be23202015c04d00422e4c00489bd005501261228c208057070c610402780aa009c015804900ba19240048c0b1c1a041cc1b819127be33fa024c049005700ac004831700ae003c9d1893511d2165471481b11c19015e007802118ca0304646402780aa009c02b807500bb017409c976516225cdc5de40758012111c3248c0b241e0594354810b2f2633fa02bc02700aa01260108b21191a00842ca94d512f6237405e4027806e0154013805700ea017409c86a90092548c367808319fd0176907805c80eb2c445b380cf241e0b0a02bc05500ae003c04d85951c5239341f084aa80af0894007402780421a346468c6f0c8e01d4a918595004d015600480550c92111c02b80bb012a115c05780c301aa0594870974f021615bc06c857719fa0376091828081b32dc444b8b2c815f04e490793a3252a2f9c49691d7079e225204ac05500ae02ec32480af00921cbc04a8e57177a1edc6b540958c922c443db8b5c80af01542238649001202ec04a80d101860354a98816521c25d3c43b810b1256015c79785771c6e0e0472140d58c922c445de974f0f0215dc60440d1862e002204ac649015e012406181492a46033c3678094819f2c440f08b2c8187193c9078b112a222ef2057c0af001102ee004802b062e002401580af86360a4202ac055004202bc5c98b2118de0f7c2558c8b0e760e5405ac57304dd015601080af17262c84004974f19160154336892f062e1cc462140af80422c84057800f005600847a0874504dd02be057893511d20084b378c32815f00240158021062e31ba04acba519620f7c72b4075a5823082024c02118de2d9c6bb80492a21015e5b89793165901561528b208093002490094fc806f01d4004402180ae1854010803700ae01540048049064237b2024c05700aa00dc8ca8d61012a01246f784430c8e008425c92c10e12037c66440958042527c01b805700aa3752024d4e70043035401b805700aa33240048057004200dc02a80490636358457a88df232e603c05d4049806e015c02a8dd50c2a002401080bb006e015c02a80212e9e37bc32386510cd224b4042804903320e3c68c40218092025401b805700aa33246f68021232a358204ac049006e015c02a8ded1bde15dc30a98390bda3462024c03700ae01545aa4037801202d401b8057015e01241ef8cff0c8e025205ad637016900de00480b5002e118c02b80b529760154004831b008e1cec3fa87610186182cc1387b102fa00da061c32106d902d602b804909060f7c05a8661019e206c06882170e16030a068c0df29be54f486b40c380ae02d407380af00920f7c06140cfa9ce02d2061ccfd19e6123447388dd251215c4ae98cea816b085c385836d00ae182c327804907be02d40618e4d2ff642ba061c0570c1601241ef84ab068a2dea05ac04900ae0f7c057860b016a03b400440b599fa12ac59640af815e002400b8057015e02d42fb804908da26f402a80f71c8902ee00b836c815f015c05a80e7009210f41ef954111ce23744de8217015d02d602b8049137a034200bc2170eb2005a043d5272e4e5a5201bd4e50b8e13c48549101006e440a024c05703aa021c05a80bb293e012205dc00900ae021c05a80bb03aa012610b80c30bd20122061c595010d02ee0d582931c3d02d6043805703aa085c05a949f0b2a036205ac057010e075410b8e27016a37e41e680bb16ce036432380570c9e182c462819b019e24b43a38d768177039c05d85712ba6385a05dc64700ae002405d8e1f09d60fc467040bb8c9e614c05d40b580ae021c0ea8217016a030c06cc70b0091030e7138b670c8e015c327860b019e02ee8ca8d76816b015c04380df0d4e3382043c087016a0c7c00440b5810e02ec714873b016a15cc33e8e16816b015c0ea8e29100202ec02b91e7018e0e4469540878176049c00480dd010e15bc2bb85731c9a38dc3f78afb0fe60db402b86150012480467e840d1b1e066491c9529018e1c946a0838f130222dc4384087810e02d4706805700aa07543308815307224a48cb90ed19fe1004c0d40b5824e085c17885d50f9602d40618e0a816b015c305866d125a20d4042892f120a24a4489864f07ce17b40fd8d2305ba34d2043c0871c9a015cc1c892f232a36441808d42810f049c06880570c1619b449680850012021c07c8cfd03321c446a0408780ae182c3368009016a03e404340b580ae182c336892d106a02144978905125622cc49491970c9e0664a70823b0e22104420380b507ce07ec06c8d35025203ea05ac0570c1619b4496808503321c440048127016a342206ec0bb1c52389c2bb80dc817702ec080949f0bee38a2080cb672e9e2dea05dc101017615bc0048b6716f62de43f7857116de2bec08287f316e104160049201165a015c02a80b5008e2cf45bc95d32a52031c3928b35050a260430c86e511625b1c8cb8e868177040405d805716ce2d741e6810516e2064c14d8b2c820b015c305819b0cda24b4042888a817702ec080d49f01ce479c71440bb82022dec5bc8139167a015c30a9839125624b445988c7106a2cd405d883082030404082949f01be3382082c00916ce03e4596410180ae0404a4f80e71c523d7c0ad825b07c634aa080cb7b16f2015c00481d50baa465459e81990c1619b44949197260e24b441a80851256) (q (ReplayFast.packedGroup 6 0x5660048b8c82af002460141538012359a0a6c0091b15050e0048cac827300246b8412b80122eba092c0091a6d04860048d16823b002468741198012341208bc0091931042e0048d1c821300246934107801234f2082c009187d04060048c6a81ff002463940fb8012316207cc0091a7d03de0048c2c81db002462640eb801236a2071c009190503760048cf681b3002472440d78012392a06ac0091af5034e225908481a353c40bf81730c52034c20988090411033e10c854905726132065d1af0105030e32c92df2a6609c2060c58b0ef902f6004823e8177002467c40b58a2a33a2057c5d70286002a04dc009190d0256a2f80618012018202dc46d0c96110492f85f900b6237a041c00306da4624041809503f208140ff92d1045e53c4a82841f2556534c24c85fe812b000c1b6817f0c3e4044104822d01b603aa041c00306da05fca78861f0a6e082c0dd862280eb002471a405d80125e5202ac43d0195000ea238002808f002428d4003a98a000a013c6592d69000e00194dd000646240134003801237aca628002801f0024704400380061ebc00680470636012402880091a7e003c1b38e3480a300246c64047800600243fa881f2ea1003e30680d7048222ac4b54003801a045c004967d001a175410b800f00a2388c7258cf91e9e36341f0843d2dda118c02386531e9a4f9470488df11c223948cb88b31152575407a87591a7e097c06b8e350b1a429c001812b025a0b3480582af1fdd0146004800f001a0c6c7a7400da2860034028944701dd01462de94c5001a0144004805500af00246f5405580aa00ce004803280ab53a45b94051a88e00246e7800908862d3c0108cc4801b0034028805504ca1fd43ed4055801200342ea9651047d014602894dd001a01441329189102e5322028c0092312392a026c0091e9d003e004918916e500368a1800919f20024329800f001a11240248f551b7d01260048b74801b0124a6e800c80935314015403780122f8a015c0091c450036a62800c804f205ca654023801236fa007d1891b8a003c21e9189228600245b98cf70043194c7aa400fa98a003a00fc80d1f41003e004800d23125374710400da4120cc2004c0092402008c004800d0636008401387f50046003400f8009062e1984026800f0c9e206c7928f29061e00ac5968cfd19c211943fe402b8046003400f8009062e198402680270fea206c7928f29061e0084323800f005611943678b5d23f256ca015c023003e003c026800d00120c5c5b38e2702f237e2010c0270046007c007804d0012003418b802116423084637846d0d6e098c39280b52441009e011800d2cfe009c011801f009a0034004831716f633fc3678e28804f008c00f800f001a00840048c8d1842009c0c18c64804f1fbc0848358804700240118027005606ac0ac80368057012401b802b004e013401180091bda2f7402a84eb00a2484c6f240558046009c0248009006e375402a804d17ba1bf40e18dca8093009c00480370046080c6f74037809200da02ac0711bc901460118009233a1f5402a404980120c7401340378056009c02680231baa09445ee4027809200dc0138023004200245aa8c5d17ba3584a8b887712561d6476a8f2f1bca1a446ef404981a20122013c049004e008c0108b5518ba37b4adb80d11ac100de01b80498042008c0048b5518ba375436792011991009e024802700561924011800916aa37b402885770f02015618b8d60809300dc013c0230092009c028c61517b9009e01380498056008c3248b551bda37bc2bb878105223582015c02118ba008e015804900a2008c02a860b0c2622740388e3080ab0124015805100462274038804d302500ae028802b004618540268c0a80930144011804d00910146015802300a201545b484190c2a302a02ac0210c121aa430a80568057008c30a802b00e200ac02680230c122ffa024c02100e2259a015c0510092115c0048023063e00ac0048b690c1204e402a402b804200aa02bc61107022e2202ac0550ca21dd42c180dc80ab0e045b88d87057e0f0a028c0270045012601180490c2a182402e404980461854011804900aa1924028800f02722fcc588872f1cae2ef202ac02118ca31bc19c843d03620f2447088c7004e2e4c30586131902021c63c4049804618540248051001e2ffca918ba480a318240114049804601240138bf30d9e2c42024c021004e00ae30a8b92804f18240074023804e0024011864900a254c443b892b0cd219342f980711fc9008e0118027004230840d68049004232340158c6508d20962024c0230056009c00487ef00921924028953110ee238402a81070362064418e93df19c101561228cd480a3009c011804d00122e9402884eb17fd01263f7802100920022011c02b004e1944026812700120bb402a8649088e042c334816502d2058449589cd023a21dcaa4912100461aba02ac0090632194402680211726319462183cd032e11142fc831d18dd00ae0158649004e002402b953110ee24ac334807100a9015e02b802700bb01340388bfe80af009c01580090632013490793a3177a038c49a8ba511d22bd418e8bf280ab070c7f2402b804e00840158c8d01fe1124323804d00422e4c0d588c5191624ac8ce87fb0faa1c94bd48c428057009c010802b18de0c74004402b8042) (ReplayFast.packedGroup 6 0x29407581d9001203b20c6c32300360c64084810701ee0026004864b06990296191802b286a05e418c83e900120634038801b032a06740528858831b006c8ca95b511be23848cb919d236e060c4a880dc82f304140af40e5820a0c6419180e5138e46540c0815702b205e40f0864b08d60d32072c389033606b40c6832706320c8c00d80e506e61c5406480f881cb1c5407280e1049645c20cdc19b03a209b40c68105064e0c8c38a9365071209920d6c38900c106362c7818d248601820cdc9490336075c0f2908c83373ff40ed8fe8831b163c082832706320c8c0cd801b103e05c40748147031a401c88490d7035a41f40f2815e835b0dcc4f080f88337163c921418d9ce2607429f41758886598a082c1050c520002086c5d30af248a42a0410587120002071c4412c6502fe22082ea814f049c053810501c6539c05f4105a8be0362079d17d0389038e0538b8e817f036405f945f171d02fe06c84830b3e039ca6f94810b8a53ca053c0a716f2322ca1a80bf29ca056c48e8cfc817f33f40f39632814f2de4ba68b79014e02fc7058c8b03360f4c0ea860f0f86118c5bc952f0baa1f2c2419447252e37b41ff810d290e45bc84d906b1196428c33b970312c645ac8b1824d0fd102fe241881728b6029e0ea85d50906038c00d80e5103e511c06f81c71bda382c1ff87af0f8645dc3ce9174807f01d4ba685931bfe4b4c27e8e30807b11b4b1a95d6804b008c14d8025063e095a012c023053600fc07c8105004a00f414a831f0482126c3f7828f07ca05d402b403d804a041414a831707ca417c0b34025820a0c7c12087ef09360a541478317035e00940f88703007a029ca9780db017e059ca6887150c32160c94b8a42817f0c7c0da818c814f1c0c18b81f109360a54147831f063a061c26e8167036a0cfc7b89211201100f68f38159019a4104825825f036a059a012c295007a608c1478295063e1c5401280a70ef23fd481683030252415a012c31f04821c5423b829509361fbc0229721004a09fc0dc81dc808b086c5559617093d00f614a81ad063a0c5cc119319063e090438a831d062e1fbc24d8295051e11dc05f803d01e6087415d80451a5e14b42a695692ad9011638a81dd005a1de201ec045007a081c108852f0ef255a417d9607005902fe1478295060602fc18941ad852a0c7c18e800306da06f42b286193045041618f8295051e0c5c1208033020a0f940b484dd07b206b2082d0a100fa014201fc02305360a541478317007e041402841af80660914850410583aa03e41128033214201f612f8056807f008c18f829b052a0a3c18e8317045600fc07c8089043e07541f790a11fea091405981870e06433c697852d0a9d00fe011829b0456075418f8241052a0a3c18e831701f200fc07d84dd020900fe01f8779035e4b1a01fd4e5007e1e1c03e863f07810a7607b83a7022d08ae14a831720bd06360c6871f067e085c11586f1242201ac804429b80460c74024417582ea1c7a14bc44b294a0b4a14ac31d063e0a4e24e829184820122147c3172f420c7408741ef92b23a9a08ed743052e1de2077c0ed03de04740f08089006603bc0b283e304e341c47fa92fb2e7107a62c2865706de07a42b5426982361532131c69b10a20d1a0fec6892cbd07de23980fd1112593a01fc03f2149062e019817c82e303940af414b8056043c1f08056821f00cc02440e587da00aa070c3330036207a064c81b200e3c3485940018002018404f83270646006c40f8327050102b640f828080db0f640d44001864e006c030831906460fd440f800100da5aa4ac7858f04e101b600d832300c2207c000820501ca07f479880ad02960fd4131829100d902b619180610002062c0fe820505be09a40a38a110159000600d832300c2207c1fa80e50632052c064817103f207dca56818b01c2252c131828f021e02b455f821b107a207c148848100010a463e6803722a2458414a9020851f006c191881f00c21164064814705be0a0403682910d821afc29c838700f22afa131c12501ee045c08586930211062e00d881f0b1e0a020b8c061019205c40c581452fad05c6087813d02e1062e03080c903162844404418b80c20fd4070801b0646207c0a580c903160a3c14886c104c614e2148c70f24d25b1a147c18b0a7e098e269817182e208220c5c715049646048c1909d203e1414131818a8297006c1938323103e052c140c71504e3092c888426f88865212136c2e12f51099600d881b00da03e2004c0092c49098e004891084b7002426d4259801218da00dc0090035095e00487b884a300241cd424f80120b92126c0090f9d092e004824a848b00246f3424380121c82120c009129d08fe00496ec847b002480a423380125e32117c0092ec1089e0048f42844b00244b7420d8012486a105c0092cc1080e004960284030024b1e41fb801257d20fac0090af507c60048bba83df00245a241ed801235320f0c009179107660048dbc838f002472341c3801232120ddc0090b0106ce0048c60835b00246e441ab801237f20d4c0091be5069e0048d80833b002463d4195801238f20c9c0091c7d062e0048ce48307002460d417f8012333a0bec009198905ee0048cda82f300245f6416f801238420b4c0091ab5059e0048bd882c700246e74161801237a20afc0091809)))) (q (q (ReplayFast.packedGroup 6 0x2fdc2fc81a51bfe02d463c91df00b502d60688002808b10148f140318b524b4cba6800a800f37fc01f80310716011405a8c79062a001a05acc71062a35e2018c009090637fc05f9209058201140a48c79000f192c329846d042a110c3f6803d091605d476396e511be2384393919704a621dc11d91450346067c05c8031000e102c391876900420acc46b88ad11b21e6c1aa833c808b02fc67180cb008a50d40014045819602fc3fa8c17008a02d4660404580c6110c1fa833f08b2519c4709223091632d4233804506b1032e05f8ca9019632a44858c17051a325a065c0bf0196025459440cb824e032cadb8c16817f018c22180d519c62e6c0748b292742238443b88b3233a02fc65495bb0e52305c0768cb508f603bc85f8cc081df085c19f845b2c165782076d19d0e525e3c31a88b3088611ac158949d0bb6031caf08cc0817f2e6c9d088e111c6021443b80e901da32d405f95c315e6305a05fc46b198204148d980bf182d03b65948b9b00c6325c05983e9011239741878cc10e36305ca3a815b0c1e07ca074c0e9182e212c0048ca881d350d465487292742238445988c729be3dcc0ad8cc1018a325a06ac0d501d203b4258846d11be465cc078c71286a35e47b987292366375a076c46d17123dcca1a8bd52f322eda074c48302923a4c5fb40d5a2fa3f42005c7cb001638c43e18dfe805b192ca7a80ec80475314000800f07ee035407c80e900020124229831701fe02ec01180ef20ae3bac7fa8ee72faa023403a81dd247a00b408e839281ff000406a831707ee02ec01180ef20ae5bc42c182e681df03a402b83e501f10356b2880d481d3000408740d5aad602f2007c15d013602ec06a800e81cb187c2d6882f0fae173a06ac0490066015c7a6819301ca03a406a804881cb00cc02b8f4d03260394074c0d900265d943c8815e81cb3d340c9876104822cbc417838102be12dc03a40d58ec2009402640c983223dfa05fc5852b8102960d9827901d90176221844d0271004e009805d02bd021e0438163088203ea043c43d088e0402040c2cd287e22c202ec0d70fde20bc05e405584a20582009c0d701ca035c052808101b203a40098167005602fc019805d01b2003c19c822f0a7a239442b88e1118e237c46583df08c652ec3d3805502b63d7c06381310116075c4918037010e01d205fc03301fd004e07480d70036029404080d900660324009804b02f9004e01580130366054c0668d148027036400d80130096060a009c0d9005606c4471808508d20f7c00d80bf02ca031c39d963100260352064c02b006603fc0ea803300360f7c18d83fb2c9a3ba407782771f021dfc05e80c9112e05fa0b3c3b70f4e05740bd817f04065394019815b02fa0ea48e3853c81d3035c052808101b2059c39e80e924c605bc0c0818a82df1cf4074926301ea0d2c3d394e502f2056c0bd805502fd03a60ea803307fe00cc00d831b01de03fc05e889702fe03a408b416781ae006c052808103aa059c019822707fe06340ea822700660ffc06a808b01663fd207fc15d02f9035607f816f049e06ac1af80d4831b03640c68ff5025a1664865418d806603d400d807f04e2061c0ad97c90a4e14c414580bc82cf036433c87a702ce060607a944702f3006c0a594e503aa0ffc2fe8149006e1f2c2e3860f22dd059e0a1817b02fe080c21f94e50066056c4a2817c82bb225c05e40a581ae5d3c06c408181b20204052831f02ba01240198233001e008c02b8259046e0ce41e6839882bb065c0074081814a0204087814b03aa5cfa0a3c1d5043e05943684023809203f40114081828e0574007814b017a00ac024803300ae10f40cb84710912012446f88e30066232c04280571fba5be43df808100e9057600d8819028f036440780d682370e9c0264113902a0e82088c11107ce0f94095411182420fbc0b34105aeca3302081c0d710263932075c02b08d6008a074c7a32f49039600d804881c31d041ad40c9879210f40d88ee5216a434446f82ef287d030606092030055030605280c108d6032415e800900a1032604d944700c10306030920101823dcc07640c1a40200240f680a5057a0294900800903da018490181fb02ba05c48bd40b188d60ac44a681c0814b006c06b405f88b2236a021c5ef0a2655ea004c009064e0c8c0c088168013516c004804300c20cfc00d80a5020a0c9c18c832301c205c4a2382812d323c9486b858f031a017c1d2903705b2051cc0e80c880bf0c8c193831901c20024030805f024e0a044f090c50f8a13842c7826b222243f49ed81f521e1010e8ca80a501ca06340828323030203a402f83270cae481c7ec82db0086030490384c300c6481c32b8111043649c2021c589027a14ac02192510161039618c85892d5203a402f81050646039432b8efb240e3f6420182e11db203ac804852b023503ae29493ba81cb03a402f810506460184bd482e129e617142e1874a814b017c07280a50c36017a072c1130cbe162407485670ad6051c03785212739029608283232e9a100c193801b044e5a8a02fc0e5028a490c0728009827a050403f8105064e0c6419182c1024e006c0bc8009046a5d3479882272bd2206c0c880a5207a4314832848d00be02e44718103010a213c0f588470a8d0296af480eb02125bf40d44009864650d400d8319031a) (q (ReplayFast.packedGroup 6 0x940ab808900c20e9c06e80fd021e058412f844529ae04c441c970480c3055c0e180cd00c101961d380ba80c3112c05a816504be0adc069405d801235da020c8fb0ff500be020832900c2006c00485a1005e0504733805d030a003c21080a105aa05cc032803680bb050402085a1027a0ca400d81270ec2206487e9065207a3f143c29111023a093487290f10976130cbd1402f80820ca400d8819008216843b0812721fa401c017818302de05e48729111262243c2017c4bb032a4394487802f23ee064a020c061288e006c00480d901820104012809d00ba0614007801b103e0a0431584bb0b36043202ec0d900da207c06b828102a2017488a81fd20fe56f202ec05d01b21ca409c81a703e258cc0a1409d80360104012881f013a05c486b409d80120184a238041004a034404f801b01b20304036881f0e2a092c8b88065067e1ce41f58e290272040439481ef230a15bc0fe827d022a128c585406d8232041c0848117062a03da032c20100da0422020c06100360bb40688451013a010440a909880830bb40688061013a0fe40c282fd0e2a0024228944701b2030411e801b2952019440a804080cb0464083810b01ee028c237825d2d5a0352020c3f91e56019402081b6813b036406082ed01a202740388243039a02a411283d681530734121810b07b604aa051c119020e3dbc07b409d81a2018400d8112812b0494767811680db0804036402d887e3b3a007c001040a271a000c0012ca20f1c10281f900020fd41fb800f0152020c04381ff005a058c0be80fb08da121447088770b0605cc33e95d32e46578c93a86c507461e7c993827b0ad500b600083f7005600041fb800f015201240168515009a54ac06b402d801e02a400083f50106026a007c00107ea003c0ff80e4801f00041fb800f02920fd4041804903f20814015817b009a026c07c805702ce43fc28a878f2772035c92b9315015d003e00083f501290006007804900020fe40304001801e0124000800f009200b4054801b064202b2016c02b03fe08140fc80f9001e0124054809d07fa57a400d80a3078e01fc117802d028a050409e80d1297204fc3b097cd0026038c0d9817f2a82099c47040e384f2121c47288a905560a9c37c825d2c0a05b485d402d803607b40ec843f005a09bc0718a110e4a0be406c400f8336049ca62800e833700cc1fe419589c206ea0c9c4e10965063e27084ca800f13fc003418d8a02001a046c08d000d062e2ba8006830713ec003418189f2001a0bdc60d000d05e6277800682eb1424003416f8a0e001a0b6c503000d059e383800682bb1c0400340c382da24ea05bc59f0a9d019e0c480c2809702dc02540278dc6019a00fc01f004d047627c88fc801b0bb40064105824e020a05bc0b7003503fe2df853281df166491c40ed887a0d42074c44d059d019e03395550505005600a818e81c71ca4a4240d5889e1fb481c892081a30cb40048332815f02bc73e408b8116001a065d65101b903268a389390e1902fea2d801a8173006c08740b58066015a04bc00701160b04019821f03aa049c0b280971fce0c447f04097856a4094b8f9336811f195ca4b4037806e24fa03cc08f000d01de3fa8761096a004a03ac7f50ec21394009403f8b6e1532018c44b019a53fca4e862f1f2a22c2014c59f061200a2003c0750abe001a013d4770b3a1cecb03880d2ec6195c0e4400ba962006a003c00b1c2e009c0038d34804f01d4718803117ee009c63c800b1c2e038c6758659043201dc6ef803f16de345406380cd012e35fa03bc07701c633ac22083ed007e2dbc24688e12d0a21dc11080cd23f501de3f780e319d611041f681651bbe1174b428725007e2dbc24688df11c2244c43b88b30e8a35fc06694ff05a618bc31882af03a6572c6ff400b804e31e4718803117ee183c03a800b1bbe059422383e700ee33ac0cc97970e863dfc207886d1c72231c7e1983480ef00c45fb800b1bbe0f9c0138c7902ca38c430780750a9261340648e38801701dc5b7802718f238c40188bf70c1e01d4228807919d61524c26800b1c72064419f83f328ce21b41c78d3480f301dc5b78e3100622fdc3078075033234d405983ef01120e3c43591972b5a56cca7084671bfe03d419f83f31fda52fc1b74077804e31e4718803117ee183c03a800b063a36cc01f8ceb033246dc4418885010a1d0c6ef83a108a20cfc1f9881128ce38e202dc56700de04dc8eb97e50d8e393c1114031a28601d2013c00b1c620e2c0138e17074e4f44675815b0062511c00183290012377c14c8d351c6e1c541428d7e80632fdc0188b6f1c622fdc675819902b634d405983ef01125e5c7f48473254a01e403b8ff9058a3fca018c31d1a6a36cc1f794ae804f38c40138e3900ea00c403a8e9319d6196423e904d2dea06fca668623045a06242dd80c2804f38c403a8463060e33ac02d802717ed016e03a80b51c6100c605a8bf6804f58fc48e40079c6238e403a83eb0906016c675800b28a2001c18386a308be377c14c840523c635fa003c00b1c7231e432583eb1c62016c675821900ea018ca288bf72eca377c003846b1b6650f41878b6f1cae35fa003c3eb1c7238c402d8ceb00ea51445fb860f0716110c24488e3010a009c1c78b6f000e00c471b402780ea11f4013405b888601d42368ecf0ca6) (ReplayFast.packedGroup 6 0x5e0188bf3000a2ef40af84432e8a238432b8af31726085ca3a80f1240e1b7c07f4005802e2f3c5d88005181600d45c98019004100d600b8bcf000a302c0188bf301e6057a00cc03117e6057c0738f7317ba0f7405887252245005e01882c100320cd40188bf3000a302c21f815f2e8a238432b8af32e5e2e4c07a8017007a2ffa00cc15f00622fcc0028c0b08da00645c98315011e302200cc03117e62ec40738f73045a2f740ad832118121ca400c88e11166231c0624021962200c45f98005181610fc0af8eab004223845ff8af30e16085c5c94005806a2f3c0af85850cae016458881150ad61d6c3ae813700b61bb4211880b0e4a00145d8405b8eba073c07084c080b300c45f9815f0cae00d45e7843f024e01640a4803d01ea016c1bd8b9280b7057c2c286570ad61d6c3ae8567024e1fbc10f92bb00b6137a02cc55f02bd00d63f7803117e610fc01a8b111eaa0084317919304c22e4a01ac15f292200c45f9815f29ce2e4c176846d042a5c54470803501ea07a47ec80c701da5a145ee403580622fcc21f82ed007a030c5ff403180620c5c018831f181201645de403182be00c4a298c0880632f3c0058b1102be161438e8b9300622ef428e8035181601b45d2847301fa01cc0638fd90e4a2bcc42a8883046e064403f818b00c604d40f7922b0c3605d47d4407f8b0a381431087571cca5172039c15f0e3a2e4c605872d0702062a018c00b1622057c38e8b93089603340398c0b296a033c3928ba5293a591c01840738562158202cc059063a2c4202cc15f0e3a2e4cadb8c0b296a60d44088733026e16143ae82c909a21ba40c5815d230100d65ff8035174a194c0af871d1726147418b8c0b16222e940af8bcf00b2595201ac15f0a2230249018b110e3a2e4c0678c0b2b0e16144e380730316057401a872503dd01ce313815e80db057cc2682192386018c29d406980ae1ebc06b400380060db201dd0f5031a436a005c00900e6342403980090076527c017859f00160204901807f06520c741588c9f186608542398f6f0ac2035412e80c7066e01a477d89c72f3a481c9f982c90936127430281fd027a1714289981506fe081c0ae8d1924ca2ec201dc06d0016350c017859f007501ce017859f00da00ee24e800b06520c74004803b00d201ca01dc02f0b3e01b424e8329063a002409d814127e60dbc01d9169128d01ce039802e810300bc2c994db240600bc19480810b264b4c721408186523024036832919fa00bc408949f00fe0ca4239810319160164983407f863a0ca46e1802f00da204418e8dc5240600bc036849d09360c740048d531a261ca438194711b32511c6298ea703de25dc2b7883525a60d046dc807f179e0fbc30787e9086a1efc448407fa8be00ba039c329138e0b24a0b802f0b3e0c7400493f3027a0b24738803b201101b6a2d802e80d35da42a840559fea43340ef9086802b00541949453009100ee89d82e8802b514c006c025001a0ac41928050801b0c9405a834b001a005402a806d07ee00ec7bd4055802a02d41a5832500d2531402a806d8b0e52f202ac325004a015405a8015007601b4006831f06520d2c03f95e9051201ccbf293a70d421e4c2cc808d201d01fe04087af00fd0206466815280ff112403f809f036501fe237828680db531411e4069801a0c7c1d3863900d2084c0528ede80d30c9402883a7001a00ec02a80b508921fb4012831f00d202940d9846f06720f2ca1f978b114a22c445f82a72e0a04a40d04069804a082c05a805508921fb401d80cd059a22c445c887d0c9608a445a88a7001a0d3c469835501d21c94ae48053811a059c156400d8076005402a80b508921fb4012832502320ac400682352ca20a740858213019a0202006c055002a0c9408c8117004a03f42398215056200ec05a84490fda0c7c19487af00d20fdc029821708aa00348f6836d2132098c3bf882a80d30d2c085825b079e0d8201dc03b01f1014e08c87ed01ee192c066834f2dc500ee19280b504be014200ac01527a20c9400a80b500aa056c01d812b03e2097c012844923da031cb8288b50f5e232201dc01502b606240bb806d016a0d2c00a811109760c9422a967b074e009419491ed048e02ec029847301fa025c03f8069214a01bc830905920a6415482d81990d7600eca0c86e311da49640c7409789761664bcb836d0c3a135a036c061065202cc0ad8015016a0d2c1d38217004a044405d847301fa41840cc8e5f05e5005605a834b064a0ca400a849d0f261e3c3c494bd2c0e025c03683110aa1025e1a58111025607c412f867d02ce44c2036c1112b9202cc03185eb03a2179c3164015816a0054095806d01ee0c9408c80cd016a015404b864b004a0ac414b87250cf9005604e80b506960c94194825f03e2022405080152662401a050c325188602d40f8808902ca3f9c1928329030e03bc059409d80aa02d4224834b004a0c94194809d297a429c0508ff1030e574c059409f819a027a050c12f014203dc04f8118814302240f88159013f5c14b2395ba813b02d41a583250652166405980612f423fc2036c0f702ca04aa030c08d011604aa02ad74f06520154192974f029a1114083825f004a0ca4030806d2e0a22e443e88b1232e1d8400994c503865fb43179655019501b606380cd23da070a030c14d020e))) (q (ReplayFast.packedGroup 6 0xe405e4003800a01340018015017a002c05d40038006049c11a8291002a0b8c0cc8033016a006c0ea809b07ae003c2548146802b00cc00d81270522205440e9707001e3b9a001c71d0005003e00a82928007000c00a82568007000c09380151df60a42001c81100063f8c00c4003803a003c4088025074e0834a7280f5101e1fbc3ff8002803b2044032400fa98a20441d38025017202ec07e849d0222415a001c0d9024e085c2aa867d0c9a000c0c5800e80370f9c02b40038cb6000c0024017804a03f405d400f81164c32003c01b000e003c004801d002a005c148401d82965cd200dc007001e006c00e814b1dce5c1a00ec0230031001e30f801d037a018c2d685fb0cb608240aa821d2562001a00ec1bd0b5a17ec10783f710325c1c104821d02a9005e00a88148023012406380cd23da026a005c011002a00441d38029009259441488b2f04ae0014005801708ae202c10c95230cbe19f42aa85b91eb241da00bc011002a00740088029002d00760148011064a131c1484011805201240088051005600bc0878057087a052c24688e110ee007404d800b210900760148049009a01d401480490056043c02b843d009a052c06b8069091a23848ce87f70e4a086432f858701210046014802f009200ac01880eb007e035c008801c807f00a4024804d007e01dc04d403f80520124026821f009500c6014804906360132017c029029601240268005005600bc04d810f091a015c47285151152035c39d80312b9203e400f8052806300a40158049005e026c08780570a2a078c06b402fa88e0412014d201240603ac00d80df013600a401580d71d6600fc02b4029af56057a00ec09b1d6602d2008c011003a3dcc087401d803a00a2016c049016601847fa4029874e004402480290236052c20280752e6900a61848082802346541d380290022123c8ed823101b609cc19540118492004420e822d240e16fc033401f80a201f407c400b803e026a004c04f001200b40388e4280130024016805900e200c40228415008e002c02e8041090a017c472883701a200bc32b859f00e200b408a8d390ad61c0c3a4875d0eb6016c3b581370dda1c94211880a80bf33cc64083151c890176016800900e2361a02cc02f042e5edca6f84250cae4d5c1c44047808e0fb4018c071005a002c70f402d809e002c0178239001600b47138059005e1fbc2cf803102ba195c05f83890d8e481c938821b1e120a840644031897602da016c045005a011c1f6800900823b3c610804707da1234471883511ca20dc004802d00823b3c0228059005e1fbc02e96850e4a33f40b5815d00621dac3df87490f4a038432b83890592481c3748f0924e1017602c8009005a010402383ed091a238c0428ecf0c1e01740f995d3008e011403c8c9e80bb011c022816519910166016804703aa01140058009018e01641f680411d9e30846588d151992123422e87bb04aa2384b42887711661c9411082d102b609741c6874a80b301140058ce1018e00b4023860f001600246378d770896016402e82212fda056c0b286311baa09d422e87bb04aa0e346fc405d8c1e194c0cc887510f2465c4898085260e17843a184110c62375475c807a80b304ec01784c506dd00b602f804700b20174016800b1c4d017ea73805d00be011c02c802d005e183c0058e2924ca05742d286272901017e0059447008e016402e8dd5005b0fb4016405d80b2511c023800b001201746aa83ed2d2e603a02ec04700b20f9c02f800b00b9017e21e8ece80b3511c10f8059014e01140048cc91962539c67f9471193d0166022800b19c1011e01780470c520012027c02f0cae167c77d87890efe3f6409d856a808f0e240174045805e1964a2c800b2402053c068404188821a0a01dc03b1ff5001e8729109000e401a01fd74d021d00f611f804701ae026c220826726dd00d60bd81670fd500c60ae817b0fd1008680c925e803f059405a4019802a00bc00bd399004900160188bf317620fac00f8bbd0032302c0108017162200145d2815f2cde238443b95bb17261a8c14c804517b9007e01880191816008400b8b1117e6057c8ca8b930a2a2f745d883eb2cde23844728877233a22a4b7f91452356056c06387a700be3df412e8052803300640028ba5003e048c5e7401f80622fcc00b8b11003e00145d2802108fa057c69d8b930882006407a8eab11ca215c01a8132803f007c2b78005174a138c0af401f802e2c440af818b003e3022010c019000a2e940918be7003203d400b8b1100622fcc5e7803d004230240c5803f1726110402088e111ca215c099804f006a302a027caf302bd0106018804f17e500fe01e8005174a047c0af4021807a00145d2815f0042047c5c9402197ce00c45f983d5004100f60af8597000a138c5d24035802e2c440af80c7019a3f643a28bbc804300c45f98441002e2c440028ba502be007cb1b8c0b179e11ac24288e110ee56ec8a28bbd018e146200cc15f000a2e9432c91a108fa0064604859d25a6024a00cc005174a057c32c91a1085a3d2c10c87610b0a19cc0f4803f138d005e0028ba5006248040688005174a057c2cf8f6706d2057c0028ba51ece20346059201179e00c45f98009177a10fc2cf928f0cb2086406380e71726192c02087252b9209a2002c005177a057c00b910b1815) (q (ReplayFast.packedGroup 4 0x1403c808b166900063398000802b18a400040138cae0002008c5850001003e33f8000801b19ec000400b8cee0002003c6270001000e2c88001800200240244001800600340038127029600040af800b0066101401680bb024e4bec00780110291003e09385d50b5a1874aa980ab2e024294037806b20ae42d4864908701fa065c013400b824e0004003803302be052c0018405005a3fd42c68089219604840848117025a10f42369541012a237c30e91971e2a0152003c0010066049c0a580030ec2002c00983ff0fea225c01b4001806603e40158007020a026c00080030ec2002c009812702960c6c0fd86030f5e02d2003c02b0002041404381270296000c3b0800f007a12143fa873d076e238c00987a7106a57240038035029100060158051020a026c093801507fa002c043814b001e12144708877002e0004a7f80d30c5e056c06b80bb0656049c001873b2b921fbc082809b010e052c24288df232e008411d80f50322161c3ac88530da615a410496072fca010c04c91dc802f56ec28a8168802b049c0a597a1003e4282008c1cb0332421a007c23f001608ba001c04d0006531404d800f0482049c001803905c6002c05a8447009a000c01180d9024e009400b80bb08e6194cb278051110600440fb88b3293a1d9483c400f8006) (ReplayFast.packedGroup 2 0x2600440068009002a001c0028007002a0024059800100263fdc00187151ffe060401d800b200d000e00a8007001202cc0008ff7001e3ffc0c080030075003e00a8007001202cc00780031ff5003e003856f2776003a000c00700c616dc00a80090166001472e8000800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41288 : (runProg 6 (evenMask 217) (s41288,get4 s41288 0) p41288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h80 h84 h88 h102 h103 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s41288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3199,(R (R Z6788 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z606,(R (R Z4188 u63 63) u127 127),Z606,Z606⟩,⟨(R (R Z1463 u84 84) u124 124),Z5047,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2240,Z5693,Z2240,Z2240⟩⟩,⟨⟨Z146,Z3460,Z7208,Z146⟩,⟨Z960,Z4408,Z960,Z960⟩,⟨(R Z1604 u127 127),(R (R Z5182 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6018,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨Z317,Z3649,(R (R Z7469 u16 16) u80 80),Z317⟩,⟨(R u88 Z1179 88),(R (R Z4732 u63 63) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1834,(R Z5315 u84 84),Z1834,Z1834⟩,⟨(R u60 Z2645 60),(R (R Z6321 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z499,Z3976,(R Z7807 u64 64),Z499⟩,⟨Z1355,Z4907,Z1355,Z1355⟩,⟨(R Z2056 u38 38),Z5494,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2877,Z6536,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,(R Z6883 u64 64),(R u65 Z31 65)⟩,⟨(R Z692 u16 16),(R (R Z4249 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5072 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,Z5745,Z2273,Z2273⟩⟩,⟨⟨Z176,Z3505,(R (R Z7400 u16 16) u80 80),Z176⟩,⟨Z1004,Z4469,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5208,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6126,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3735,Z7490,(R u103 Z345 103)⟩,⟨(R u88 Z1237 88),(R (R Z4767 u63 63) u127 127),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1853,(R Z5361 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z529,(R (R Z4047 u63 63) u127 127),Z529,Z529⟩,⟨Z1389,Z4933,Z1389,Z1389⟩,⟨(R u102 Z2072 102),Z5530,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2933 113),Z6588,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,Z6948,(R u65 Z64 65)⟩,⟨Z768,(R Z4296 u84 84),Z768,Z768⟩,⟨(R u29 Z1503 29),Z5100,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z5858,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3540,(R (R Z7420 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1095,Z4545,Z1095,Z1095⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5237,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2551 113),Z6212,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3793,Z7536,(R u88 Z391 88)⟩,⟨(R u93 Z1286 93),Z4816,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1870,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1870,Z1870⟩,⟨(R u102 Z2777 102),Z6392,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,⟨Z1410,Z4967,Z1410,Z1410⟩,⟨(R u106 Z2172 106),Z5582,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z3007 60),(R Z6652 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3415,(R (R Z7076 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z901,Z4345,Z901,Z901⟩,⟨(R u93 Z1535 93),Z5133,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z5974,Z2435,Z2435⟩⟩,⟨⟨Z285,Z3615,(R (R Z7450 u16 16) u80 80),Z285⟩,⟨(R u88 Z1134 88),Z4676,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1818,(R (R Z5267 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z465,Z3854,(R Z7632 u64 64),Z465⟩,⟨Z1329,Z4853,Z1329,Z1329⟩,⟨(R u103 Z2021 103),(R (R Z5442 u63 63) u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2840,(R Z6446 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z575,Z4132,Z575,Z575⟩,⟨(R u60 Z1426 60),Z4992,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2211,Z5638,Z2211,Z2211⟩,⟨(R u60 Z3068 60),(R (R Z6716 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3208 u110 110),Z6793,(R u65 Z19 65)⟩,⟨(R Z613 u80 80),Z4206,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5053 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2248 60),(R (R Z5701 u63 63) u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z158,Z3465,(R (R Z7298 u16 16) u80 80),Z158⟩,⟨(R Z983 u84 84),(R (R Z4419 u63 63) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5188,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6028 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z329,Z3665,(R (R (R Z7473 u16 16) u64 64) u80 80),Z329⟩,⟨(R u88 Z1183 88),Z4740,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1838,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1838,Z1838⟩,⟨Z2651,(R (R Z6326 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u106 Z503 106),Z3992,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1359,Z4911,Z1359,Z1359⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5499,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u88 Z2881 88),Z6546,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3321,(R (R Z6932 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z696,(R Z4254 u84 84),Z696,Z696⟩,⟨(R u93 Z1490 93),(R Z5077 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u106 Z2281 106),(R (R Z5752 u63 63) u127 127),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z185,Z3512,(R (R Z7404 u16 16) u80 80),Z185⟩,⟨(R Z1011 u24 24),Z4496,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5212,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6146,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,Z3758,Z7495,Z354⟩,⟨(R u88 Z1247 88),Z4774,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1858,(R Z5371 u84 84),Z1858,Z1858⟩,⟨Z2749,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z534,Z4055,Z534,Z534⟩,⟨Z1393,(R Z4941 u84 84),Z1393,Z1393⟩,⟨Z2076,Z5537,Z2076,Z2076⟩,⟨(R u60 Z2947 60),Z6602,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,Z6953,(R u65 Z68 65)⟩,⟨(R Z774 u80 80),(R (R (R Z4309 u63 63) u84 84) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1507 29),Z5105,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),(R (R Z5865 u63 63) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z249,Z3566,(R (R Z7435 u16 16) u80 80),Z249⟩,⟨Z1113,(R (R Z4550 u63 63) u127 127),Z1113,Z1113⟩,⟨(R Z1788 u39 39),(R (R Z5246 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z3800,Z7548,Z406⟩,⟨Z1304,(R (R Z4825 u63 63) u127 127),Z1304,Z1304⟩,⟨(R u102 Z1966 102),Z5421,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2787,Z6406,Z2787,Z2787⟩⟩,⟨⟨Z559,Z4105,Z559,Z559⟩,⟨Z1414,Z4974,Z1414,Z1414⟩,⟨(R u106 Z2182 106),Z5593,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6666,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3427,(R Z7106 u64 64),(R u65 Z115 65)⟩,⟨Z926,Z4362,Z926,Z926⟩,⟨(R u29 Z1554 29),Z5142,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5986,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u102 Z289 102),Z3619,(R (R Z7454 u16 16) u80 80),(R u102 Z289 102)⟩,⟨Z1140,(R (R Z4690 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1822,Z5275,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R (R Z6307 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z476,Z3863,Z7708,Z476⟩,⟨Z1336,Z4862,Z1336,Z1336⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5452,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2852,Z6500,Z2852,Z2852⟩⟩,⟨⟨Z585,Z4143,Z585,Z585⟩,⟨Z1430,Z5002,Z1430,Z1430⟩,⟨Z2220,Z5645,Z2220,Z2220⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6764 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3306,Z6807,(R u65 Z23 65)⟩,⟨(R Z617 u80 80),Z4215,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1474 29),Z5059,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2259 60),Z5712,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z162,Z3491,(R (R Z7304 u16 16) u80 80),Z162⟩,⟨Z988,Z4428,Z988,Z988⟩,⟨(R u88 Z1637 88),(R Z5195 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2510 113),Z6052,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z334,Z3691,(R (R (R Z7478 u16 16) u64 64) u80 80),Z334⟩,⟨Z1192,(R (R Z4750 u63 63) u127 127),Z1192,Z1192⟩,⟨Z1845,(R Z5338 u84 84),Z1845,Z1845⟩,⟨(R Z2677 u84 84),(R (R Z6332 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z512,Z4010,Z512,Z512⟩,⟨Z1369,Z4919,Z1369,Z1369⟩,⟨(R u103 Z2064 103),(R (R Z5508 u63 63) u127 127),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u88 Z2885 88),Z6564,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,(R (R Z6937 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R (R Z721 u80 80) u110 110),(R Z4262 u84 84),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1494 93),(R Z5086 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),(R (R Z5778 u63 63) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3527,(R (R Z7409 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R u29 Z1044 29),(R (R Z4510 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5221 u63 63) u127 127),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2527 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3762,Z7516,(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1251 88),(R Z4789 u84 84),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z1862,(R Z5378 u84 84),Z1862,Z1862⟩,⟨Z2764,Z6358,Z2764,Z2764⟩⟩,⟨⟨Z542,Z4071,Z542,Z542⟩,⟨Z1400,(R (R (R Z4951 u63 63) u84 84) u127 127),Z1400,Z1400⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5545,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2978 106),Z6620,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨Z87,Z3385,Z7062,Z87⟩,⟨(R u49 (R u1 Z849 1) 49),Z4314,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),Z5113,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z5956,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z270 u38 38),Z3585,(R (R Z7440 u16 16) u80 80),(R Z270 u38 38)⟩,⟨(R Z1118 u24 24),Z4567,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z1797 103),Z5254,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2575,Z6252,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),Z3818,(R Z7566 u64 64),(R u65 Z440 65)⟩,⟨Z1315,Z4834,Z1315,Z1315⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z5429,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u103 Z2816 103),Z6424,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z563,(R (R Z4119 u63 63) u127 127),Z563,Z563⟩,⟨Z1418,Z4979,Z1418,Z1418⟩,⟨(R (R u106 Z2187 106) u110 110),Z5604,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3051 u127 127),Z6680,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,(R (R Z7191 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z932 u84 84),(R (R Z4367 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1565 29),Z5151,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2466,Z5998,Z2466,Z2466⟩⟩,⟨⟨(R u102 Z293 102),Z3635,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u102 Z293 102)⟩,⟨Z1166,(R (R Z4707 u63 63) u127 127),Z1166,Z1166⟩,⟨Z1826,Z5301,Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z488,Z3873,(R Z7722 u64 64),Z488⟩,⟨Z1346,(R (R Z4893 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2047,Z5459,Z2047,Z2047⟩,⟨(R (R Z2866 u24 24) u64 64),Z6510,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4166,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1434,Z5010,Z1434,Z1434⟩,⟨Z2224,Z5653,Z2224,Z2224⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3313 u124 124) u127 127),Z6833,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4239,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1479 29),Z5067,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2264 u42 42),Z5738,(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨Z166,Z3498,Z7323,Z166⟩,⟨Z997,(R (R Z4465 u63 63) u127 127),Z997,Z997⟩,⟨Z1645,(R Z5203 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2514 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3722,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u103 Z341 103)⟩,⟨(R u88 Z1230 88),Z4756,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1849,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1849,Z1849⟩,⟨(R u49 Z2682 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z519,Z4041,Z519,Z519⟩,⟨Z1381,Z4926,Z1381,Z1381⟩,⟨(R u102 Z2068 102),(R (R Z5520 u63 63) u127 127),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u49 Z2902 49),Z6576,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,(R (R Z6943 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z746 u16 16),(R Z4274 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1499 93),Z5090,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2312 45),(R (R Z5788 u63 63) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3533,(R (R Z7415 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),Z4531,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5230,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2531 49),Z6192,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z380,Z3767,Z7522,Z380⟩,⟨(R u29 Z1255 29),Z4802,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1866,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1866,Z1866⟩,⟨Z2773,Z6378,Z2773,Z2773⟩⟩,⟨⟨Z546,Z4077,Z546,Z546⟩,⟨Z1406,Z4960,Z1406,Z1406⟩,⟨(R u106 Z2165 106),(R (R Z5576 u63 63) u127 127),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2990,Z6636,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3397,(R (R Z7072 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4325,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z5122,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z5966,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z281,Z3594,(R (R Z7444 u16 16) u80 80),Z281⟩,⟨(R u88 Z1124 88),(R (R Z4585 u63 63) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u103 Z1808 103),Z5262,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2579 49),Z6270,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3827,(R Z7587 u64 64),Z455⟩,⟨Z1322,Z4845,Z1322,Z1322⟩,⟨(R u103 Z2009 103),Z5437,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2823 103),Z6434,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z568,Z4124,Z568,Z568⟩,⟨(R u60 Z1422 60),Z4986,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2198,Z5612,Z2198,Z2198⟩,⟨(R u60 Z3061 60),Z6694,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,(R (R Z7196 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z941,Z4378,Z941,Z941⟩,⟨(R u93 Z1582 93),(R (R Z5156 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u110 110),Z6006,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z305,Z3642,(R (R Z7465 u16 16) u80 80),Z305⟩,⟨(R Z1172 u24 24),(R (R Z4719 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1830,(R (R Z5306 u63 63) u127 127),Z1830,Z1830⟩,⟨Z2628,(R (R Z6315 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u106 Z495 106),Z3877,Z7733,(R u106 Z495 106)⟩,⟨Z1351,(R (R Z4900 u63 63) u127 127),Z1351,Z1351⟩,⟨(R (R Z2051 u38 38) u39 39),Z5467,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2871,Z6520,Z2871,Z2871⟩⟩,⟨⟨Z599,Z4182,Z599,Z599⟩,⟨Z1451,Z5042,Z1451,Z1451⟩,⟨Z2236,(R (R Z5662 u63 63) u127 127),Z2236,Z2236⟩,⟨(R Z3181 u64 64),(R (R Z6784 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3205 u110 110),(R (R Z6789 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z607,(R Z4190 u84 84),Z607,Z607⟩,⟨(R (R Z1464 u84 84) u124 124),Z5049,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2241,(R (R Z5697 u63 63) u127 127),Z2241,Z2241⟩⟩,⟨⟨Z147,Z3462,Z7209,Z147⟩,⟨Z962,Z4414,Z962,Z962⟩,⟨Z1606,Z5183,Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6020,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3651,(R (R Z7470 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R u88 Z1180 88),(R Z4735 u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1835,(R Z5316 u84 84),Z1835,Z1835⟩,⟨(R u60 Z2646 60),(R (R Z6322 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u106 Z500 106),Z3983,(R Z7822 u64 64),(R u106 Z500 106)⟩,⟨Z1356,Z4908,Z1356,Z1356⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5495,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2878,Z6540,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R (R Z6886 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z693 u16 16),(R (R Z4250 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5073 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2275,(R (R Z5746 u63 63) u127 127),Z2275,Z2275⟩⟩,⟨⟨Z178,Z3506,(R (R Z7401 u16 16) u80 80),Z178⟩,⟨Z1005,Z4470,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5209,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6132,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3739,Z7491,(R u103 Z346 103)⟩,⟨(R u88 Z1241 88),Z4770,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1854,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1854,Z1854⟩,⟨(R Z2731 u101 101),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z530,(R (R Z4048 u63 63) u127 127),Z530,Z530⟩,⟨Z1390,Z4935,Z1390,Z1390⟩,⟨Z2073,(R (R Z5531 u63 63) u127 127),Z2073,Z2073⟩,⟨(R u113 Z2939 113),Z6592,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,Z6949,(R u65 Z65 65)⟩,⟨(R Z771 u80 80),(R Z4300 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5101 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3542,(R (R Z7421 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1101,Z4547,Z1101,Z1101⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5241,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2552 113),Z6224,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z392,Z3794,Z7537,Z392⟩,⟨(R u93 Z1287 93),Z4820,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R (R Z5417 u63 63) u84 84) u127 127),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2779 102),(R Z6398 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z555,Z4099,Z555,Z555⟩,⟨Z1411,Z4968,Z1411,Z1411⟩,⟨(R u106 Z2176 106),(R (R Z5583 u63 63) u127 127),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3009 60),Z6656,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,(R (R Z7080 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z906,Z4346,Z906,Z906⟩,⟨(R u93 Z1536 93),Z5136,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2446,Z5976,Z2446,Z2446⟩⟩,⟨⟨(R u102 Z286 102),Z3616,(R (R Z7451 u16 16) u80 80),(R u102 Z286 102)⟩,⟨(R u88 Z1135 88),Z4678,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1819,Z5271,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z470,Z3858,Z7703,Z470⟩,⟨Z1330,Z4855,Z1330,Z1330⟩,⟨(R u103 Z2022 103),Z5443,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2841,(R Z6448 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z579,Z4134,Z579,Z579⟩,⟨Z1427,Z4997,Z1427,Z1427⟩,⟨Z2212,Z5639,Z2212,Z2212⟩,⟨(R u60 Z3072 60),Z6732,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3209 u110 110),Z6795,(R u65 Z20 65)⟩,⟨(R Z614 u80 80),Z4210,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z5056 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2249,(R (R Z5704 u63 63) u127 127),Z2249,Z2249⟩⟩,⟨⟨Z159,Z3467,(R (R Z7299 u16 16) u80 80),Z159⟩,⟨(R Z984 u84 84),(R (R Z4420 u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5189 u63 63) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6030,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3670,(R (R Z7474 u16 16) u80 80),(R u103 Z330 103)⟩,⟨(R u88 Z1184 88),Z4741,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1839,(R Z5328 u84 84),Z1839,Z1839⟩,⟨Z2660,(R (R Z6327 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u106 Z504 106),Z4000,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1360,Z4915,Z1360,Z1360⟩,⟨(R u103 Z2061 103),Z5501,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u88 Z2882 88),Z6548,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3323,(R (R Z6933 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z714,(R Z4256 u84 84),Z714,Z714⟩,⟨(R u93 Z1491 93),(R Z5078 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u106 Z2283 106),Z5774,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨(R Z188 u84 84),Z3515,(R (R Z7405 u16 16) u80 80),(R Z188 u84 84)⟩,⟨(R Z1014 u24 24),Z4498,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5216,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6160,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z357,Z3759,(R Z7500 u64 64),Z357⟩,⟨(R u88 (R Z1248 u84 84) 88),Z4782,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z1859,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1859,Z1859⟩,⟨(R Z2755 u38 38),Z6350,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z536,Z4062,Z536,Z536⟩,⟨Z1394,(R Z4942 u84 84),Z1394,Z1394⟩,⟨Z2083,Z5538,Z2083,Z2083⟩,⟨Z2953,Z6604,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3378,Z6986,(R u65 Z69 65)⟩,⟨Z776,(R (R (R Z4310 u63 63) u84 84) u127 127),Z776,Z776⟩,⟨(R u29 Z1508 29),Z5109,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z255,Z3572,(R (R Z7436 u16 16) u80 80),Z255⟩,⟨Z1114,(R (R Z4551 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1789,Z5247,Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3813,Z7549,(R u1 Z408 1)⟩,⟨Z1307,Z4827,Z1307,Z1307⟩,⟨(R u102 Z1969 102),Z5425,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2794,Z6408,Z2794,Z2794⟩⟩,⟨⟨Z560,Z4108,Z560,Z560⟩,⟨Z1415,Z4975,Z1415,Z1415⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z5597 u63 63) u127 127),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6668,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,Z7126,(R u65 Z116 65)⟩,⟨Z927,Z4364,Z927,Z927⟩,⟨(R u29 Z1555 29),Z5143,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5988,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z290,Z3620,(R (R Z7455 u16 16) u80 80),Z290⟩,⟨Z1146,(R (R Z4691 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1823,(R (R Z5276 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u113 Z2605 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z480,Z3864,Z7710,Z480⟩,⟨Z1341,Z4863,Z1341,Z1341⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z5453 u63 63) u127 127),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6504,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4146,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1431 60),Z5006,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2221,(R (R Z5646 u63 63) u127 127),Z2221,Z2221⟩,⟨(R (R u60 Z3078 60) u64 64),Z6766,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3310,Z6809,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4230,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),Z5060,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2260,Z5713,Z2260,Z2260⟩⟩,⟨⟨Z163,Z3493,(R (R Z7305 u16 16) u80 80),Z163⟩,⟨Z991,Z4447,Z991,Z991⟩,⟨Z1639,(R Z5196 u84 84),Z1639,Z1639⟩,⟨(R u113 Z2511 113),Z6058,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3716,(R (R Z7481 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1193,Z4751,Z1193,Z1193⟩,⟨Z1846,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1846,Z1846⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6334 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z513,Z4012,Z513,Z513⟩,⟨Z1370,(R (R Z4920 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u103 Z2065 103),Z5515,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u88 Z2886 88),(R Z6567 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3331,(R (R Z6938 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z722 u110 110),(R Z4264 u84 84),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1495 93),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2300 45),Z5779,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3528,(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z192 u84 84)⟩,⟨Z1065,(R (R Z4511 u63 63) u127 127),Z1065,Z1065⟩,⟨(R (R Z1734 u38 38) u42 42),Z5224,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2528 49),Z6180,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3763,Z7519,(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 (R Z1252 u84 84) 88),(R Z4793 u84 84),(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨Z1863,(R Z5380 u84 84),Z1863,Z1863⟩,⟨(R u102 Z2768 102),Z6360,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z543,Z4072,Z543,Z543⟩,⟨Z1401,Z4952,Z1401,Z1401⟩,⟨(R u109 Z2121 109),(R (R Z5550 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z6624,Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z88,Z3392,(R (R Z7068 u16 16) u80 80),Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z4317,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z5958,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z275,Z3589,(R (R Z7441 u16 16) u80 80),Z275⟩,⟨(R Z1119 u24 24),Z4574,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1798 103),Z5256,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2576 49),Z6256,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3820,Z7580,(R u65 Z441 65)⟩,⟨Z1316,Z4836,Z1316,Z1316⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z5430 u63 63) u127 127),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2817,Z6426,Z2817,Z2817⟩⟩,⟨⟨Z564,(R (R Z4120 u63 63) u127 127),Z564,Z564⟩,⟨Z1419,Z4980,Z1419,Z1419⟩,⟨(R (R u106 Z2188 106) u110 110),Z5606,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u60 Z3054 60),(R Z6688 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R (R Z7192 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z933 u84 84),(R (R Z4368 u63 63) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1567 29),Z5152,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2467,Z6000,Z2467,Z2467⟩⟩,⟨⟨Z294,Z3637,(R (R Z7461 u16 16) u80 80),Z294⟩,⟨Z1167,(R (R Z4708 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1827,(R (R Z5302 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3874,Z7723,(R u106 Z489 106)⟩,⟨Z1347,Z4896,Z1347,Z1347⟩,⟨Z2048,Z5460,Z2048,Z2048⟩,⟨Z2867,Z6512,Z2867,Z2867⟩⟩,⟨⟨(R Z591 u16 16),Z4168,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1440,(R (R Z5011 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2225,Z5658,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3314 u127 127),(R Z6838 u64 64),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4240,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),Z5068,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u106 Z2269 106),Z5739,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z167,Z3500,Z7351,Z167⟩,⟨Z998,(R (R Z4466 u63 63) u127 127),Z998,Z998⟩,⟨(R u88 Z1647 88),(R Z5204 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2515 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3724,(R (R Z7486 u16 16) u80 80),(R u103 Z342 103)⟩,⟨(R u88 Z1231 88),Z4757,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1850,(R Z5353 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,⟨Z1382,Z4927,Z1382,Z1382⟩,⟨(R u102 Z2069 102),Z5522,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u49 Z2913 49),Z6578,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,(R (R Z6944 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),(R Z4275 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,Z5091,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5853,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3534,(R (R Z7416 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u93 Z1082 93),Z4534,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5231,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 Z2532 49),Z6196,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3769,Z7524,(R u88 Z382 88)⟩,⟨(R u29 Z1261 29),Z4811,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1867,(R Z5408 u84 84),Z1867,Z1867⟩,⟨(R u102 Z2774 102),Z6384,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z547,Z4078,Z547,Z547⟩,⟨Z1407,Z4961,Z1407,Z1407⟩,⟨(R u106 Z2166 106),Z5577,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2991 106),Z6638,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3399,(R (R Z7073 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4326,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),Z5125,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5968,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u102 Z282 102),Z3595,(R (R Z7445 u16 16) u80 80),(R u102 Z282 102)⟩,⟨(R u88 Z1125 88),(R (R Z4586 u63 63) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u103 Z1809 103),Z5263,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3829,Z7606,Z459⟩,⟨Z1323,Z4847,Z1323,Z1323⟩,⟨(R u103 Z2010 103),Z5438,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2829 103),Z6436,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z569,(R Z4126 u84 84),Z569,Z569⟩,⟨(R u60 Z1423 60),Z4989,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2199,Z5613,Z2199,Z2199⟩,⟨(R u60 Z3062 60),Z6704,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,(R (R Z7200 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z957,Z4398,Z957,Z957⟩,⟨(R u93 Z1590 93),Z5178,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6008,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z306,Z3644,(R (R Z7466 u16 16) u80 80),Z306⟩,⟨(R u88 Z1175 88),(R (R Z4720 u63 63) u127 127),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1831,Z5308,Z1831,Z1831⟩,⟨(R u60 Z2633 60),(R (R Z6316 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z496,Z3878,Z7735,Z496⟩,⟨Z1352,(R (R Z4903 u63 63) u127 127),Z1352,Z1352⟩,⟨(R (R Z2052 u38 38) u39 39),Z5468,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2872,Z6524,Z2872,Z2872⟩⟩,⟨⟨Z600,Z4184,Z600,Z600⟩,⟨(R Z1460 u84 84),Z5043,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2237,Z5666,Z2237,Z2237⟩,⟨(R Z3182 u64 64),(R (R Z6785 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3206,(R (R Z6791 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z611,Z4194,Z611,Z611⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5050 u63 63) u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2242,Z5698,Z2242,Z2242⟩⟩,⟨⟨Z148,Z3463,(R (R Z7293 u16 16) u80 80),Z148⟩,⟨Z979,(R (R Z4417 u63 63) u127 127),Z979,Z979⟩,⟨(R (R Z1627 u16 16) u24 24),Z5185,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2494 49),Z6022,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3656,(R (R Z7471 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u88 Z1181 88),Z4737,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1836,(R Z5322 u84 84),Z1836,Z1836⟩,⟨Z2647,(R (R Z6323 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u106 Z501 106),(R Z3988 u84 84),(R Z7836 u64 64),(R u106 Z501 106)⟩,⟨Z1357,Z4909,Z1357,Z1357⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5497,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u88 Z2879 88),Z6542,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,(R (R Z6902 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z694 u16 16),(R (R Z4251 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5074 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2277,Z5748,Z2277,Z2277⟩⟩,⟨⟨Z180,Z3508,(R (R Z7402 u16 16) u80 80),Z180⟩,⟨Z1009,Z4471,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5210,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6136,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z347,Z3741,Z7492,Z347⟩,⟨(R u88 Z1242 88),Z4771,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1856,(R Z5363 u84 84),Z1856,Z1856⟩,⟨Z2734,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z531,Z4050,Z531,Z531⟩,⟨Z1391,(R (R Z4936 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2074,Z5532,Z2074,Z2074⟩,⟨Z2942,Z6596,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,Z6950,(R u65 Z66 65)⟩,⟨(R Z772 u80 80),(R Z4306 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),Z5102,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R Z5862 u63 63) u127 127),(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩⟩,⟨⟨(R Z244 u101 101),Z3559,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z244 u101 101)⟩,⟨Z1102,Z4548,Z1102,Z1102⟩,⟨Z1765,Z5242,Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R Z6231 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3795,(R Z7538 u64 64),(R u88 Z398 88)⟩,⟨(R u93 Z1292 93),Z4821,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z1962 102),Z5419,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2780 102),(R Z6399 u64 64),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z556,Z4100,Z556,Z556⟩,⟨Z1412,Z4969,Z1412,Z1412⟩,⟨(R u106 Z2177 106),(R (R Z5586 u63 63) u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3045,Z6658,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3422,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z907,Z4350,Z907,Z907⟩,⟨Z1552,(R (R Z5137 u63 63) u127 127),Z1552,Z1552⟩,⟨(R Z2456 u64 64),Z5978,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z287,Z3617,(R (R (R Z7452 u16 16) u64 64) u80 80),Z287⟩,⟨(R u88 Z1136 88),Z4685,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1820,Z5272,Z1820,Z1820⟩,⟨(R u113 Z2602 113),(R (R Z6305 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z471,Z3860,Z7706,Z471⟩,⟨Z1333,Z4857,Z1333,Z1333⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5448,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2843,Z6494,Z2843,Z2843⟩⟩,⟨⟨Z580,Z4138,Z580,Z580⟩,⟨(R u60 Z1428 60),Z5000,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2217,(R (R Z5642 u63 63) u127 127),Z2217,Z2217⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6733 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3304,Z6800,(R u65 Z21 65)⟩,⟨Z615,Z4211,Z615,Z615⟩,⟨(R u29 Z1472 29),(R Z5057 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2250 60),(R (R Z5707 u63 63) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z160,Z3488,(R (R Z7300 u16 16) u80 80),Z160⟩,⟨(R Z985 u84 84),Z4422,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5192 u63 63) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z331,Z3689,(R (R Z7476 u16 16) u80 80),Z331⟩,⟨Z1186,Z4745,Z1186,Z1186⟩,⟨Z1843,(R Z5329 u84 84),Z1843,Z1843⟩,⟨(R Z2675 u124 124),(R (R Z6328 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u106 Z505 106),Z4001,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1362,Z4916,Z1362,Z1362⟩,⟨(R u103 Z2062 103),(R (R Z5502 u63 63) u127 127),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2883,Z6552,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,(R (R Z6935 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z719 u80 80) u110 110),(R Z4258 u84 84),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1492 93),(R Z5083 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2293 u124 124),Z5775,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z189,Z3524,(R (R Z7407 u16 16) u80 80),Z189⟩,⟨(R Z1015 u24 24),Z4500,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5217,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z360,Z3760,Z7513,Z360⟩,⟨(R u88 (R Z1249 u84 84) 88),(R (R Z4783 u63 63) u127 127),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1860,(R Z5376 u84 84),Z1860,Z1860⟩,⟨(R Z2757 u38 38),Z6351,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z539,Z4064,Z539,Z539⟩,⟨Z1395,(R Z4946 u84 84),Z1395,Z1395⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5540,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z2957 60),Z6606,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,(R (R Z7053 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4311 u63 63) u84 84) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),Z5110,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,(R (R Z5871 u63 63) u127 127),Z2382,Z2382⟩⟩,⟨⟨Z261,Z3574,(R (R Z7437 u16 16) u80 80),Z261⟩,⟨(R Z1116 u24 24),(R (R Z4552 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1791 u39 39),Z5252,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),Z6238,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3816,Z7550,(R u1 Z414 1)⟩,⟨Z1309,Z4828,Z1309,Z1309⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z5426,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R (R Z2808 u39 39) u63 63),Z6412,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z561,(R (R Z4117 u63 63) u127 127),Z561,Z561⟩,⟨Z1416,Z4977,Z1416,Z1416⟩,⟨(R (R u106 Z2184 106) u110 110),Z5602,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3049 u124 124),(R Z6670 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,(R (R Z7173 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z930 u84 84),(R (R Z4365 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1556 29),Z5146,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5992,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u102 Z291 102),Z3632,(R (R Z7458 u16 16) u80 80),(R u102 Z291 102)⟩,⟨Z1148,(R (R Z4692 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1824,Z5298,Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3866,(R Z7711 u64 64),(R Z483 u42 42)⟩,⟨Z1342,Z4866,Z1342,Z1342⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5454,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6506,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4148,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1432 60),Z5007,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2222,(R (R Z5649 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6768,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3311 u124 124) u127 127),Z6812,(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4236,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1476 29),Z5062,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2261 60),Z5715,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z164,Z3495,(R (R (R Z7306 u16 16) u64 64) u80 80),Z164⟩,⟨Z992,Z4450,Z992,Z992⟩,⟨(R u88 Z1641 88),(R Z5197 u84 84),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2512 113),Z6070,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3718,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u103 Z336 103)⟩,⟨Z1200,Z4753,Z1200,Z1200⟩,⟨Z1847,(R Z5341 u84 84),Z1847,Z1847⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z6336 u16 16) u80 80),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z516,Z4032,Z516,Z516⟩,⟨Z1374,Z4922,Z1374,Z1374⟩,⟨(R u103 Z2066 103),Z5516,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2893,(R Z6568 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,(R (R Z6940 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z724,(R Z4266 u84 84),Z724,Z724⟩,⟨(R u93 Z1497 93),Z5088,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2301 45),(R (R Z5782 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3530,(R (R Z7412 u16 16) u80 80),(R Z193 u84 84)⟩,⟨(R u93 Z1070 93),(R (R Z4512 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1735 u38 38),Z5225,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2529 49),Z6184,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3764,Z7520,(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 (R Z1253 u84 84) 88),(R (R (R Z4798 u63 63) u84 84) u127 127),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z1864,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1864,Z1864⟩,⟨(R u102 Z2770 102),Z6366,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z544,Z4073,Z544,Z544⟩,⟨Z1403,Z4955,Z1403,Z1403⟩,⟨(R u109 Z2122 109),Z5572,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2982 106),Z6630,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3393,(R (R Z7069 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4318,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),Z5117,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z5960,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z276,Z3591,(R (R Z7442 u16 16) u80 80),Z276⟩,⟨(R Z1121 u24 24),Z4576,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1799,(R (R Z5257 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u49 Z2577 49),Z6260,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,Z7582,(R u65 Z446 65)⟩,⟨Z1317,(R (R Z4837 u63 63) u127 127),Z1317,Z1317⟩,⟨(R (R u102 Z1976 102) u110 110),Z5432,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u103 Z2819 103),Z6428,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z565,Z4122,Z565,Z565⟩,⟨(R u60 Z1420 60),Z4981,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2189,(R (R Z5607 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u60 Z3055 60),Z6690,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,(R (R Z7194 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z934,Z4370,Z934,Z934⟩,⟨(R u93 Z1580 93),Z5153,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2469,Z6002,Z2469,Z2469⟩⟩,⟨⟨Z300,Z3639,(R (R Z7462 u16 16) u80 80),Z300⟩,⟨(R Z1169 u24 24),Z4716,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1828,Z5303,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z491,Z3875,(R Z7731 u64 64),Z491⟩,⟨Z1348,(R (R Z4897 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2049,Z5462,Z2049,Z2049⟩,⟨Z2868,Z6516,Z2868,Z2868⟩⟩,⟨⟨Z593,Z4174,Z593,Z593⟩,⟨Z1442,Z5015,Z1442,Z1442⟩,⟨Z2230,Z5659,Z2230,Z2230⟩,⟨Z3158,(R (R Z6782 u16 16) u80 80),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3315 u124 124) u127 127),(R Z6868 u64 64),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4247,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z5069,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2270 106),Z5741,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z172,Z3501,(R Z7387 u64 64),Z172⟩,⟨Z999,(R (R Z4467 u63 63) u127 127),Z999,Z999⟩,⟨(R u88 Z1650 88),(R Z5206 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2516 113),Z6114,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z343,Z3729,(R (R (R Z7487 u16 16) u64 64) u80 80),Z343⟩,⟨(R u88 Z1235 88),Z4758,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1851,(R Z5358 u84 84),Z1851,Z1851⟩,⟨(R u113 Z2708 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z524,(R (R Z4045 u63 63) u127 127),Z524,Z524⟩,⟨Z1383,Z4931,Z1383,Z1383⟩,⟨(R u102 Z2070 102),Z5527,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2921 113),Z6580,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R Z748 u16 16),(R Z4276 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),Z5096,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z5855,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3536,(R (R Z7417 u16 16) u80 80),(R u1 Z201 1)⟩,⟨(R u93 Z1083 93),Z4538,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1751 102),Z5233,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2549 113),Z6200,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3773,Z7532,(R u88 Z385 88)⟩,⟨Z1278,(R (R Z4812 u63 63) u127 127),Z1278,Z1278⟩,⟨Z1868,(R Z5410 u84 84),Z1868,Z1868⟩,⟨Z2775,Z6386,Z2775,Z2775⟩⟩,⟨⟨Z548,Z4080,Z548,Z548⟩,⟨Z1408,(R (R Z4965 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u106 Z2170 106),Z5579,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2994 u124 124),Z6644,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3412,(R (R Z7074 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z883,Z4330,Z883,Z883⟩,⟨(R u93 Z1533 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u102 Z283 102),Z3613,(R (R Z7446 u16 16) u80 80),(R u102 Z283 102)⟩,⟨(R u88 Z1132 88),(R (R Z4587 u63 63) u127 127),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z1810 103),Z5264,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2588 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z460,Z3830,(R Z7611 u64 64),Z460⟩,⟨Z1327,(R (R Z4848 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u103 Z2011 103),Z5439,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2832 103),Z6440,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z573,(R Z4128 u84 84),Z573,Z573⟩,⟨Z1424,(R (R Z4990 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2209,Z5615,Z2209,Z2209⟩,⟨(R u60 Z3066 60),(R Z6708 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨Z139,Z3456,(R (R (R Z7201 u16 16) u64 64) u80 80),Z139⟩,⟨Z958,Z4402,Z958,Z958⟩,⟨(R u93 Z1591 93),Z5179,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6012,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z308,Z3645,(R (R (R Z7467 u16 16) u64 64) u80 80),Z308⟩,⟨(R u88 Z1177 88),(R (R Z4730 u63 63) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1832,(R (R Z5309 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u60 Z2637 60),(R (R Z6318 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z497,Z3879,Z7742,Z497⟩,⟨Z1353,Z4904,Z1353,Z1353⟩,⟨(R (R Z2053 u38 38) u39 39),Z5471,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u88 Z2873 88),Z6528,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z601,(R (R Z4186 u63 63) u127 127),Z601,Z601⟩,⟨(R (R Z1461 u84 84) u124 124),Z5045,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2238,Z5667,Z2238,Z2238⟩,⟨Z3183,(R (R Z6786 u16 16) u80 80),Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3207 u110 110),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R Z612 u80 80),Z4198,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),Z5052,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,Z5700,Z2247,Z2247⟩⟩,⟨⟨Z152,Z3464,(R (R Z7296 u16 16) u80 80),Z152⟩,⟨Z980,(R (R Z4418 u63 63) u127 127),Z980,Z980⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5186 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z6024,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z328,Z3661,(R (R Z7472 u16 16) u80 80),Z328⟩,⟨(R u88 Z1182 88),Z4738,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1837,(R Z5325 u84 84),Z1837,Z1837⟩,⟨(R u60 Z2648 60),(R (R Z6324 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z502,Z3989,Z502,Z502⟩,⟨Z1358,Z4910,Z1358,Z1358⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z5498 u63 63) u127 127),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2880,Z6544,Z2880,Z2880⟩⟩⟩,⟨⟨⟨Z35,Z3320,Z6903,Z35⟩,⟨(R Z695 u16 16),(R (R Z4252 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5076 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2279 106),(R (R Z5749 u63 63) u127 127),(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z182,Z3510,(R (R Z7403 u16 16) u80 80),Z182⟩,⟨(R Z1010 u24 24),Z4491,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5211,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6138,Z2522,Z2522⟩⟩,⟨⟨Z353,Z3756,Z7494,Z353⟩,⟨(R u88 Z1243 88),Z4773,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1857,(R Z5368 u84 84),Z1857,Z1857⟩,⟨Z2736,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2736,Z2736⟩⟩,⟨⟨Z533,Z4052,Z533,Z533⟩,⟨Z1392,(R Z4939 u84 84),Z1392,Z1392⟩,⟨Z2075,Z5536,Z2075,Z2075⟩,⟨Z2946,(R Z6600 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,Z6952,(R u65 Z67 65)⟩,⟨(R Z773 u80 80),(R Z4308 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1506 29),Z5104,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z5864,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z247,Z3564,(R (R Z7434 u16 16) u80 80),Z247⟩,⟨Z1105,(R (R Z4549 u63 63) u127 127),Z1105,Z1105⟩,⟨(R Z1787 u39 39),Z5245,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2554 113),(R Z6232 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3799,Z7546,(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),Z4824,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 Z1963 102),Z5420,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2782,(R Z6400 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z557,Z4104,Z557,Z557⟩,⟨Z1413,Z4973,Z1413,Z1413⟩,⟨(R u106 Z2178 106),Z5587,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6664,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3424,Z7100,(R u1 Z104 1)⟩,⟨Z908,Z4361,Z908,Z908⟩,⟨Z1553,Z5138,Z1553,Z1553⟩,⟨(R Z2457 u16 16),Z5980,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u102 Z288 102),Z3618,(R (R Z7453 u16 16) u80 80),(R u102 Z288 102)⟩,⟨(R u88 Z1137 88),(R (R Z4689 u63 63) u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1821,Z5273,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z473,Z3861,Z7707,Z473⟩,⟨Z1335,(R (R Z4858 u63 63) u127 127),Z1335,Z1335⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5449,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2846,Z6496,Z2846,Z2846⟩⟩,⟨⟨Z581,Z4142,Z581,Z581⟩,⟨(R u60 Z1429 60),(R (R Z5001 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2219,Z5643,Z2219,Z2219⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6749 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3305,(R Z6805 u64 64),(R u65 Z22 65)⟩,⟨(R Z616 u80 80),Z4213,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1473 29),Z5058,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2252 60),Z5711,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z161,Z3489,(R (R Z7301 u16 16) u80 80),Z161⟩,⟨(R Z986 u84 84),Z4426,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5193 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3690,(R (R Z7477 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1187,Z4749,Z1187,Z1187⟩,⟨Z1844,(R Z5335 u84 84),Z1844,Z1844⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6330 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z506,Z4005,Z506,Z506⟩,⟨Z1368,Z4917,Z1368,Z1368⟩,⟨(R u103 Z2063 103),(R (R Z5505 u63 63) u127 127),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u88 Z2884 88),Z6560,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3327,(R (R Z6936 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R Z720 u80 80) u110 110),(R Z4260 u84 84),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1493 93),(R Z5084 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z5777,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3525,(R (R Z7408 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1042,Z4506,Z1042,Z1042⟩,⟨Z1712,Z5220,Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z366,Z3761,Z7515,Z366⟩,⟨(R u88 (R Z1250 u84 84) 88),(R Z4787 u84 84),(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z1861,(R Z5377 u84 84),Z1861,Z1861⟩,⟨(R u102 Z2763 102),Z6352,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z541,Z4070,Z541,Z541⟩,⟨Z1396,(R Z4947 u84 84),Z1396,Z1396⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5541 u63 63) u127 127),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z2959 60),Z6608,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,Z7057,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4312 u63 63) u84 84) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1510 29),Z5111,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z5954,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z264,Z3575,(R (R Z7438 u16 16) u80 80),Z264⟩,⟨(R Z1117 u24 24),Z4566,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1796 103),Z5253,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2558 113),Z6244,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R Z7556 u64 64),(R u65 Z434 65)⟩,⟨Z1310,Z4833,Z1310,Z1310⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z5427,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R Z2810 u39 39),Z6416,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z562,(R (R Z4118 u63 63) u127 127),Z562,Z562⟩,⟨(R u60 Z1417 60),(R (R Z4978 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5603,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6672 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,(R (R Z7188 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z931 u84 84),(R (R Z4366 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1564 29),(R (R Z5147 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5996,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u102 Z292 102),Z3633,(R (R Z7459 u16 16) u80 80),(R u102 Z292 102)⟩,⟨Z1161,(R (R Z4706 u63 63) u127 127),Z1161,Z1161⟩,⟨Z1825,Z5299,Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z486,Z3868,Z7716,Z486⟩,⟨Z1344,(R (R Z4867 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2030,Z5458,Z2030,Z2030⟩,⟨(R (R Z2865 u24 24) u64 64),Z6508,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4152,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1433 60),Z5008,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2223,(R (R Z5652 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6770,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3312 u124 124) u127 127),(R Z6817 u64 64),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4238,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),Z5063,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2262 60),(R (R Z5716 u63 63) u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z165,Z3496,Z7318,Z165⟩,⟨Z993,Z4452,Z993,Z993⟩,⟨(R u88 Z1643 88),(R Z5198 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2513 113),Z6078,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z340,Z3719,(R (R Z7484 u16 16) u80 80),Z340⟩,⟨(R u88 Z1229 88),Z4754,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1848,(R Z5347 u84 84),Z1848,Z1848⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z6338 u16 16) u80 80),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z518,Z4036,Z518,Z518⟩,⟨Z1380,Z4923,Z1380,Z1380⟩,⟨(R u102 Z2067 102),Z5519,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u49 Z2895 49),Z6572,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,(R (R Z6942 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z745 u16 16),(R Z4270 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1498 93),Z5089,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2304 45),(R (R Z5785 u63 63) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z194,Z3531,(R (R Z7414 u16 16) u80 80),Z194⟩,⟨(R u93 Z1076 93),Z4529,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1736 u42 42),Z5229,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2530 49),Z6190,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3765,(R Z7521 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1254,Z4801,Z1254,Z1254⟩,⟨Z1865,(R Z5403 u84 84),Z1865,Z1865⟩,⟨(R u102 Z2772 102),Z6368,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z545,Z4074,Z545,Z545⟩,⟨Z1405,Z4956,Z1405,Z1405⟩,⟨(R u106 Z2164 106),Z5573,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2989 106),Z6632,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3395,(R (R Z7071 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4322,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),Z5121,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5964,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u102 Z277 102),Z3593,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u102 Z277 102)⟩,⟨(R u88 Z1122 88),Z4584,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1800,Z5258,Z1800,Z1800⟩,⟨(R u49 Z2578 49),Z6268,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3825,Z7586,(R u65 Z447 65)⟩,⟨Z1321,Z4838,Z1321,Z1321⟩,⟨(R u103 Z2008 103),Z5433,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2820,Z6432,Z2820,Z2820⟩⟩,⟨⟨Z567,Z4123,Z567,Z567⟩,⟨Z1421,Z4985,Z1421,Z1421⟩,⟨Z2197,Z5611,Z2197,Z2197⟩,⟨(R u60 Z3060 60),Z6692,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R (R Z7195 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z936,Z4374,Z936,Z936⟩,⟨(R u93 Z1581 93),Z5155,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2478,Z6004,Z2478,Z2478⟩⟩,⟨⟨Z302,Z3641,(R (R Z7464 u16 16) u80 80),Z302⟩,⟨(R Z1170 u24 24),(R (R Z4718 u63 63) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1829,Z5305,Z1829,Z1829⟩,⟨(R u113 Z2617 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3876,(R Z7732 u64 64),(R u106 Z492 106)⟩,⟨Z1349,Z4899,Z1349,Z1349⟩,⟨Z2050,(R (R Z5463 u63 63) u127 127),Z2050,Z2050⟩,⟨(R u88 Z2870 88),Z6518,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z594,Z4176,Z594,Z594⟩,⟨Z1445,(R (R Z5020 u63 63) u127 127),Z1445,Z1445⟩,⟨Z2235,Z5661,Z2235,Z2235⟩,⟨(R Z3180 u64 64),(R (R Z6783 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3316 u124 124),(R Z6873 u64 64),(R u65 Z30 65)⟩,⟨Z671,Z4248,Z671,Z671⟩,⟨(R u93 Z1485 93),Z5071,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2272 106),(R (R Z5742 u63 63) u127 127),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z174,Z3503,(R (R Z7398 u16 16) u80 80),Z174⟩,⟨Z1003,(R (R Z4468 u63 63) u127 127),Z1003,Z1003⟩,⟨(R Z1655 u80 80),(R (R (R Z5207 u63 63) u84 84) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z6120,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3733,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u103 Z344 103)⟩,⟨(R u88 Z1236 88),Z4766,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1852,(R Z5359 u84 84),Z1852,Z1852⟩,⟨(R u113 Z2714 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z525,(R (R Z4046 u63 63) u127 127),Z525,Z525⟩,⟨Z1388,Z4932,Z1388,Z1388⟩,⟨(R u102 Z2071 102),Z5528,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2927 113),Z6584,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,Z6946,(R u65 Z63 65)⟩,⟨Z750,(R Z4294 u84 84),Z750,Z750⟩,⟨(R u29 Z1502 29),Z5097,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3538,(R (R Z7419 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1091,Z4540,Z1091,Z1091⟩,⟨(R u106 Z1753 106),(R (R Z5234 u63 63) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2550 113),Z6208,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3774,Z7533,(R u88 Z389 88)⟩,⟨(R u93 Z1281 93),Z4814,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1869,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1869,Z1869⟩,⟨(R u102 Z2776 102),Z6388,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z550,Z4083,Z550,Z550⟩,⟨Z1409,Z4966,Z1409,Z1409⟩,⟨(R u106 Z2171 106),(R (R Z5580 u63 63) u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2999,Z6648,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3413,(R (R Z7075 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z894,Z4332,Z894,Z894⟩,⟨(R u93 Z1534 93),Z5127,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5972 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z284,Z3614,(R (R Z7447 u16 16) u80 80),Z284⟩,⟨(R u88 Z1133 88),(R (R Z4588 u63 63) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1815,Z5266,Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R (R Z6297 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z462,Z3832,(R Z7622 u64 64),Z462⟩,⟨Z1328,Z4849,Z1328,Z1328⟩,⟨(R u103 Z2012 103),Z5441,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2835 u127 127),Z6444,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z574,Z4130,Z574,Z574⟩,⟨Z1425,Z4991,Z1425,Z1425⟩,⟨Z2210,(R (R Z5616 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u60 Z3067 60),(R Z6712 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z141,Z3458,Z7205,Z141⟩,⟨Z959,Z4405,Z959,Z959⟩,⟨(R u93 Z1593 93),Z5181,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6016,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z314,Z3647,(R (R Z7468 u16 16) u80 80),Z314⟩,⟨(R u88 Z1178 88),(R (R Z4731 u63 63) u127 127),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1833,(R (R Z5312 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u60 Z2642 60),(R (R Z6320 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u106 Z498 106),Z3881,Z7800,(R u106 Z498 106)⟩,⟨Z1354,Z4906,Z1354,Z1354⟩,⟨(R Z2055 u39 39),(R (R Z5472 u63 63) u127 127),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u88 Z2875 88),(R Z6532 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z605,(R (R Z4187 u63 63) u127 127),Z605,Z605⟩,⟨(R Z1462 u124 124),(R (R Z5046 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2239,(R (R Z5671 u63 63) u127 127),Z2239,Z2239⟩,⟨Z3195,(R (R Z6787 u16 16) u80 80),Z3195,Z3195⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41288 ok41288)
