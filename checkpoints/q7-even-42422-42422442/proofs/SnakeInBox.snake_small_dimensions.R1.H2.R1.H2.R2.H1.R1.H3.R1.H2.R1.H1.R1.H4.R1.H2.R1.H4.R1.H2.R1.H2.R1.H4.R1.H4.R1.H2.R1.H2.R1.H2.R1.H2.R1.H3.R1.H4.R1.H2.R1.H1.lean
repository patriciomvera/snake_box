import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s31917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 936839987327189024) (lf 57349)) (node (lf 6509830175) (lf 6346391615862070296604) (lf 6509830175) (lf 6509830175)) (node (lf 1581121) (lf 792718755963994124) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 8707610875103090622472) (lf 14967038111) (lf 14967038111))) (node (node (lf 10268778631) (lf 3359103) (lf 8560172045895129923620) (lf 10268778631)) (node (lf 1400875) (lf 864777998195752990) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 1130511268676403222) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 6493992581253686394892) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035244966473235529736) (lf 810742495423397932) (lf 9003074058645175894072) (lf 10035244966473235529736)) (node (lf 105564995961004) (lf 11677958190) (lf 105564995961004) (lf 105564995961004)) (node (lf 1071978771065159822) (lf 1044931880975925296) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8523800663) (lf 7674674275065304383502) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619768341) (lf 13690830915) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639129) (lf 9371909869724328706120) (lf 12416639129) (lf 12416639129)) (node (lf 15101255893) (lf 9076428662987640897544) (lf 15101255893) (lf 15101255893)) (node (lf 3178761) (lf 9076843000750429503508) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3440973) (lf 1062950674377408544) (lf 1597587)) (node (lf 29140078338053) (lf 94568469331996) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 698140415144149006) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 7674728314962298044424) (lf 1990885) (lf 1990885))) (node (node (lf 3020136461) (lf 954846689523949592) (lf 7674728331454972461094) (lf 3020136461)) (node (lf 97318390292645) (lf 6641611587432091074604) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 108862053597216) (lf 1679563) (lf 1679563)) (node (lf 15906726059) (lf 8560226075896518934540) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465171) (lf 95668451377198) (lf 9003083072441500418116) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 116560312827956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 1130534360702631992) (lf 16309199059) (lf 16309199059)) (node (lf 7986913385) (lf 9003083042754686468110) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094462601) (lf 1335420) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056381) (lf 139652339056726) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 666607513789169672) (lf 778323) (lf 778323)) (node (lf 3375389) (lf 6493992586751244533782) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 1044949469739221024) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 7822320292945868685340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670170696942895236) (lf 1071941932995690510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 8707908112678497615880) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828892453707908) (lf 878307490923020316) (lf 7674728336952530599984) (lf 918828892453707908)) (node (lf 1433647) (lf 900814491796176940) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 882795697320525860) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 738668406630514702) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 954863182198366262) (lf 9003074071839315427408) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 112162400469046) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1130531063107223622) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566573) (lf 1098959680723746836) (lf 8389566573) (lf 8389566573))) (node (node (lf 18143888187405) (lf 86871619387416) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074925) (lf 1130493675550572552) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 6789077433839769534472) (lf 2056395) (lf 2056395)) (node (lf 3309861) (lf 7674674279463350894614) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3244399) (lf 7674593222366639472676) (lf 4765048839)) (node (lf 12416589989) (lf 95668115193886) (lf 12416589989) (lf 12416589989)) (node (lf 57729259987013) (lf 1130511268542185492) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 7231790286609372577804) (lf 15369543845) (lf 15369543845))) (node (node (lf 2214715401) (lf 819741998096760862) (lf 7674728341350577111096) (lf 2214715401)) (node (lf 131403519221903) (lf 7379517380278345973806) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027415751) (lf 936839992360697894) (lf 14027415751) (lf 14027415751)) (node (lf 16577880243) (lf 7305649321597894688782) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834835) (lf 13087801408) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 963875881695756352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 1130537662458789992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1024097) (lf 8560117993903508357140) (lf 1024097) (lf 1024097))) (node (node (lf 86441664369572614550798358) (lf 105563317338136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309039) (lf 1130533257969762312) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 1071931485487104008) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 9076861016248450646038) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 882802288551657504) (lf 1138821)) (node (lf 4362346525) (lf 7822131141761518780444) (lf 4362346525) (lf 4362346525)) (node (lf 96716463925156082222497824) (lf 1130511268005314572) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1843297) (lf 7305703361494888349704) (lf 1843297) (lf 1843297))) (node (node (lf 13490135177) (lf 734172511369134104) (lf 8560226089090658467876) (lf 13490135177)) (node (lf 15772000427) (lf 9371846796239801221150) (lf 15772000427) (lf 15772000427)) (node (lf 14027399365) (lf 1062934734277804054) (lf 14027399365) (lf 14027399365)) (node (lf 16577781927) (lf 9002749775282748817420) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090458612367368) (lf 918828892922937388) (lf 8707755023276515573828) (lf 10035389090458612367368)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 1071953478740197424) (lf 5436448841) (lf 5436448841)) (node (lf 140204310421719) (lf 9002893891570336563214) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31338296188951) (lf 963886874261880899) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953526425) (lf 1144024264971616328) (lf 12953526425) (lf 12953526425)) (node (lf 15101255833) (lf 6051171642093026263048) (lf 15101255833) (lf 15101255833)) (node (lf 3375377) (lf 738672804677025814) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 891820483057057824) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 7822230220953321111580) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 738675560569667598) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 9076680864566774104072) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049483) (lf 13087473688) (lf 8560226090190170095654) (lf 95118293049483)) (node (lf 97318390243469) (lf 7527082324569524437036) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663115) (lf 138004279394336) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 9076842996352382992396) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 954862087988478004) (lf 9002947965552190685254) (lf 46732801187861)) (node (lf 134702591025317) (lf 123157382692916) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 1130512371275055172) (lf 16309182611) (lf 16309182611)) (node (lf 7986815033) (lf 7305586274501646270484) (lf 7986815033) (lf 7986815033))) (node (node (lf 10268876937) (lf 17047249022) (lf 10268876937) (lf 10268876937)) (node (lf 2056383) (lf 17046683772) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 6789068426640514777096) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 7674584207470803320854) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 1107999865461932064) (lf 13221666949)) (node (lf 12282355879) (lf 112160655638556) (lf 12282355879) (lf 12282355879)) (node (lf 47833655336967) (lf 1130538755930636302) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564549) (lf 9003074032256896827400) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154370575) (lf 954852741669879836) (lf 9076680886557006659632) (lf 3154370575)) (node (lf 61026049810471) (lf 116559775957036) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 1130517866685792292) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 882783596853854222) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957683957892) (lf 100066497888310) (lf 9003074085033454960744) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 1008906380411404342) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832803989) (lf 1130534361642156102) (lf 14832803989) (lf 14832803989)) (node (lf 115457101795695841518534718) (lf 7674584206371291693076) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 85837127663781805736280076) (lf 94568200896536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 1130500272620437512) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 8707538817509052563464) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 8560172038198548529174) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 7305703376888051138596) (lf 13355786375)) (node (lf 15637880997) (lf 98966650126366) (lf 15637880997) (lf 15637880997)) (node (lf 57729259986953) (lf 1044920335634071572) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 9076473701182937939980) (lf 7047274567) (lf 7047274567))) (node (node (lf 5436088335) (lf 918821190502998046) (lf 9076680890955053170744) (lf 5436088335)) (node (lf 8781505959783715651750) (lf 819750798014988334) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 1062940781927301158) (lf 16040730823) (lf 16040730823)) (node (lf 8389566517) (lf 9076536752677232869390) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985488019) (lf 1144019866924638272) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 12885917760) (lf 3825655861) (lf 3825655861)) (node (lf 16577650899) (lf 1130537662727225452) (lf 16577650899) (lf 16577650899)) (node (lf 1729451534465105984) (lf 8707745989688981749780) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 999886538786652302) (lf 7896107267041817853976) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 1130537656016338952) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 6493992579054663139336) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 828752495148040224) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 1062946276330831904) (lf 1138823)) (node (lf 6510092321) (lf 9371657643955939688476) (lf 6510092321) (lf 6510092321)) (node (lf 106115624304824) (lf 1044920335097200652) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321425) (lf 9002803816279254106120) (lf 15101321425) (lf 15101321425))) (node (node (lf 9597722763) (lf 810737553325326360) (lf 8707908128071660404772) (lf 9597722763)) (node (lf 59926403964965) (lf 117658348077086) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490495625) (lf 90170355646496) (lf 13490495625) (lf 13490495625)) (node (lf 7047258185) (lf 9002803818478277361676) (lf 7047258185) (lf 7047258185))) (node (node (lf 10134659219) (lf 94568939749420) (lf 8707800059272789360708) (lf 10134659219)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1130538758212337712) (lf 14027432137) (lf 14027432137)) (node (lf 140204310192311) (lf 9002902898769591320590) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31337759285257) (lf 116556554731587) (lf 31337759285257) (lf 31337759285257)) (node (lf 516139) (lf 123158993305676) (lf 516139) (lf 516139)) (node (lf 15101141145) (lf 7305550239107557474312) (lf 15101141145) (lf 15101141145)) (node (lf 3195157) (lf 882787994900365334) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 1098986069003108384) (lf 4630618117)) (node (lf 15369347237) (lf 100066027552796) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115941660810297348) (lf 1130504671069667342) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 8781541966586139164680) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093893) (lf 711654507528044572) (lf 9076843010646034153510) (lf 112710479093893)) (node (lf 130304812884133) (lf 9371756731943835041836) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 135247849324571) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 9076897039547911536652) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525670547) (lf 98966986260532) (lf 9076843028238220197958) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 1144013269855338548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879364) (lf 1062957274601717828) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 860217) (lf 738671705165398036) (lf 860217) (lf 860217))) (node (node (lf 237595) (lf 6346382606463792283672) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 1130481580922486792) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 8559955857719852957704) (lf 1810587) (lf 1810587)) (node (lf 3440927) (lf 7231916392896497319958) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1099008059235991584) (lf 1006706695)) (node (lf 11208532105) (lf 9371909845535072895004) (lf 11208532105) (lf 11208532105)) (node (lf 12027736550504384708614) (lf 137998641659924) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443580645) (lf 9076897037348888281096) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 10469531676) (lf 9002902917461288992816) (lf 96217938911367)) (node (lf 91277957943850287122169894) (lf 1008900882853265452) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 1071946881670430756) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 1062927584633028622) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30238650343447) (lf 900827140743299136) (lf 9076870070726705397868) (lf 30238650343447)) (node (lf 101717107859607) (lf 1144014369366966326) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 1130531063778312272) (lf 134705007206597) (lf 134705007206597)) (node (lf 1148555359906676926) (lf 7305703368091958116372) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 990878240020267148) (lf 6715425574329711493144) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 1130511267736879112) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 747672307484590088) (lf 6241820749) (lf 6241820749)) (node (lf 3375405) (lf 8560181045397803286550) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 9076590807967389319204) (lf 11208417415)) (node (lf 15637815433) (lf 7379517371482252951582) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874249) (lf 1130537656821645332) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 828739301008474124) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435924489) (lf 10603749406) (lf 9002902921859335503928) (lf 5435924489)) (node (lf 3288719405) (lf 864786794288775214) (lf 3288719405) (lf 3288719405)) (node (lf 16040681671) (lf 828759098861748272) (lf 16040681671) (lf 16040681671)) (node (lf 134706483601589) (lf 7305703364793423233038) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782210711) (lf 963880284506996808) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 112163608428616) (lf 4362543157) (lf 4362543157)) (node (lf 16577650887) (lf 5239505895649074839560) (lf 16577650887) (lf 16577650887)) (node (lf 3219847) (lf 8560181044298291658772) (lf 3219847) (lf 3219847))) (node (node (lf 18144022470681) (lf 9371846792941266337816) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 698139315498287116) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 7674584199774221926408) (lf 6376054815) (lf 6376054815)) (node (lf 3359035) (lf 1044925280483049504) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3408201) (lf 882806686598234144) (lf 1204363)) (node (lf 1368227) (lf 7379472334386467536924) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 1098963530625744908) (lf 565315) (lf 565315)) (node (lf 942183) (lf 8560117987306438590472) (lf 942183) (lf 942183))) (node (node (lf 13624270987) (lf 900803493190197272) (lf 8560081975002093977638) (lf 13624270987)) (node (lf 59927477723173) (lf 9371954882630858309662) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035209) (lf 101165472088096) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 8707691942095406694412) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161207443) (lf 900827139535339566) (lf 8707908145663846449220) (lf 14161207443)) (node (lf 64325255864357) (lf 900818889842688052) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 1130517868027969592) (lf 123159329734856) (lf 123159329734856)) (node (lf 1112522164304265398) (lf 8707908115977032499214) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330428900450345582600) (lf 1144031961552699459) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564861) (lf 14228095060) (lf 1564861) (lf 1564861)) (node (lf 123159665246360) (lf 8781289765007005958152) (lf 123159665246360) (lf 123159665246360)) (node (lf 3375385) (lf 1062931982679539734) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 1062958370958917664) (lf 9463472261)) (node (lf 125906229502117) (lf 105563585773596) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 936833944174329870) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 8707800026287440527368) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918820095354028164) (lf 878297595318222876) (lf 7674674293757002055728) (lf 918820095354028164)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 747687708499165220) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 6493929531958414721038) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626117) (lf 864791194952532022) (lf 8707908152260916215888) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 9371810780636921724982) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509764628) (lf 1130538759554515012) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007723) (lf 882786895388737556) (lf 1007723) (lf 1007723))) (node (node (lf 1302683) (lf 85772107743256) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 1130485978969063432) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 9076464691784659927048) (lf 1826971) (lf 1826971)) (node (lf 3178789) (lf 9002803823975835500566) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 6494001601647080685604) (lf 2617368583)) (node (lf 15637815463) (lf 1144000075715805212) (lf 15637815463) (lf 15637815463)) (node (lf 14430036103) (lf 792718756500865044) (lf 14430036103) (lf 14430036103)) (node (lf 15906676933) (lf 6789041407241773760524) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739465) (lf 1144003926019784732) (lf 9003074054247129382960) (lf 1006739465)) (node (lf 91277957943849737030778894) (lf 98967723868206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 882796796832153638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896691) (lf 6125057700878335901710) (lf 16577896691) (lf 16577896691))) (node (node (lf 84022336846697872777953286) (lf 963875879145463872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 116561118134336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1107999867945271376) (lf 1761367) (lf 1761367)) (node (lf 8523849793) (lf 9002803822876323872788) (lf 8523849793) (lf 8523849793))) (node (node (lf 1302559) (lf 7084369463003828371480) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1130517864806744072) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 891787497707929608) (lf 6241755165) (lf 6241755165)) (node (lf 3506479) (lf 9002947939163911618582) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122313) (lf 3441021) (lf 8560118002699601379364) (lf 1122313)) (node (lf 1044931881714614408) (lf 9371765731446508404766) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128106595147973) (lf 1130494776001740822) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1044912086343483404) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288604681) (lf 1144001175226966046) (lf 9002947957855609290808) (lf 3288604681)) (node (lf 11879702701) (lf 116559910174766) (lf 11879702701) (lf 11879702701)) (node (lf 16040648847) (lf 891809493645049904) (lf 16040648847) (lf 16040648847)) (node (lf 134706416484532) (lf 9002803819577788989454) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 7896026202252887867526) (lf 1144024264971190339) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 954873080487510088) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 6789032397843495747592) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 8707800032884510294036) (lf 3482023) (lf 3482023))) (node (node (lf 2214846489) (lf 123155503644696) (lf 2214846489) (lf 2214846489)) (node (lf 12819226783) (lf 76974068596748) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 9076536749378697986056) (lf 17114603743) (lf 17114603743)) (node (lf 3506491) (lf 792724797103849504) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 1098969576328445984) (lf 155653)) (node (lf 2214830105) (lf 6641539521041959993372) (lf 2214830105) (lf 2214830105)) (node (lf 35737953509409) (lf 828747552983023628) (lf 35737953509409) (lf 35737953509409)) (node (lf 2089183) (lf 9002758780282980319240) (lf 2089183) (lf 2089183))) (node (node (lf 13490004103) (lf 3383707) (lf 7674737337554715590692) (lf 13490004103)) (node (lf 3154485291) (lf 9371810767442782191646) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 1130512368188047382) (lf 15638012103) (lf 15638012103)) (node (lf 16040911047) (lf 6789140486433576091660) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389081661311385608) (lf 819749701120606252) (lf 9076861034940148318264) (lf 10035389081661311385608)) (node (lf 1466419) (lf 139649654702126) (lf 1466419) (lf 1466419)) (node (lf 1071978771065127054) (lf 1130531061630828592) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523800631) (lf 8707691943194918322190) (lf 8523800631) (lf 8523800631))) (node (node (lf 13745439023113) (lf 13691805772) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 123158724870216) (lf 12953526453) (lf 12953526453)) (node (lf 14430150857) (lf 5460875831733246869512) (lf 14430150857) (lf 14430150857)) (node (lf 3211529) (lf 9003074038853966594068) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 1071957873766367264) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 95667980976156) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 1130485979371716622) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 8560172030501967134728) (lf 1876163) (lf 1876163))) (node (node (lf 5167620109) (lf 963853888912908312) (lf 8707745999584586399782) (lf 5167620109)) (node (lf 97318390292621) (lf 7527055302971760164908) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 138001997414432) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 8707800028486463782924) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004497941) (lf 1144009973803499566) (lf 8560226107782356140102) (lf 29139004497941)) (node (lf 134702322573461) (lf 954862085371232308) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 1130537659237564472) (lf 14295916691) (lf 14295916691)) (node (lf 7986913337) (lf 9076897040647423164430) (lf 7986913337) (lf 7986913337))) (node (node (lf 10268893321) (lf 1015875) (lf 10268893321) (lf 10268893321)) (node (lf 1564851) (lf 15033401440) (lf 1564851) (lf 1564851)) (node (lf 1007711) (lf 6051198663690790535176) (lf 1007711) (lf 1007711)) (node (lf 3391773) (lf 6789140491931134230550) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 1062963868517138464) (lf 11074117765)) (node (lf 10847144912193109418018) (lf 109961632350236) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670172895966150788) (lf 1130534357884059662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 9003056017858387312648) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 900805692213452828) (lf 8560172052492199690288) (lf 1171471)) (node (lf 26941189316623) (lf 7822338316140471222316) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 891802896575283236) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291503) (lf 747675606019473422) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822122132367603810436) (lf 963877534855512118) (lf 9076861048134287851600) (lf 7822122132367603810436)) (node (lf 65424767508503) (lf 116560447045686) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 1062958374113345606) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852565098911132447113276) (lf 1107966880112705556) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85835946946058649289785356) (lf 7379472332187444281368) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094074909) (lf 747682759421771784) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 7231799291609604079624) (lf 1663131) (lf 1663131)) (node (lf 3326245) (lf 8560117995003019984918) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 8560036937906308562980) (lf 9597689991)) (node (lf 11879620745) (lf 783713204902936606) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 891797948303196180) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 9002677717688710758412) (lf 1892455) (lf 1892455))) (node (node (lf 3288457225) (lf 864780749256523806) (lf 8560172056890246201400) (lf 3288457225)) (node (lf 131403384971407) (lf 7527091332868290822190) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040730827) (lf 1130517866820010022) (lf 16040730827) (lf 16040730827)) (node (lf 9224480056519836713138) (lf 7674584203072756809742) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301511) (lf 105564056027200) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 9371909865326282195008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 1130538761970434152) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1024065) (lf 8707691946493453205524) (lf 1024065) (lf 1024065))) (node (node (lf 86441664369572614550798350) (lf 864774699660869656) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309023) (lf 1071941932593037320) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 1098953083653980168) (lf 14832804045) (lf 14832804045)) (node (lf 3506485) (lf 9076897045045469675542) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 891809487940616224) (lf 1204357)) (node (lf 6509830173) (lf 8264852999531353325596) (lf 6509830173) (lf 6509830173)) (node (lf 106115691389105) (lf 891797947766325260) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321745) (lf 7674638242969750470664) (lf 6510321745) (lf 6510321745))) (node (node (lf 900803497552822404) (lf 702645109250031640) (lf 8707800041680603316260) (lf 900803497552822404)) (node (lf 15772016811) (lf 112160789856286) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 1130534358420930582) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 6789194529629104635916) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 918841537910636588) (lf 9002902928456405270596) (lf 1204243)) (node (lf 16308936883) (lf 819754096549871668) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 1098975076504469552) (lf 6510223437) (lf 6510223437)) (node (lf 140204310421687) (lf 9076680867865308987406) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31337759301641) (lf 14227767363) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 116561923440716) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14430052505) (lf 6124958618387998687240) (lf 14430052505) (lf 14430052505)) (node (lf 3408145) (lf 747680004065984534) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 936856480001851424) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 98966515908636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 747682759824424974) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 7674737322161552801800) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093899) (lf 89620399226904) (lf 8707800042780114944038) (lf 112710479093899)) (node (lf 130304007577765) (lf 7822230229749414133804) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 129752774836256) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 9003074034455920082956) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 83418980840614172431630340) (lf 954862082686738484) (lf 9076734941847163109446) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 1008905280899776564) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 936856485035114564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 958569) (lf 8559964871516177481748) (lf 958569) (lf 958569))) (node (node (lf 12416393365) (lf 139648916504700) (lf 12416393365) (lf 12416393365)) (node (lf 1466539) (lf 698134917183275016) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 7231790284410349322248) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 8560027923010472411158) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 1062977062656868384) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 116558702215196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 698140415546802196) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564517) (lf 9076861008551869251592) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911371) (lf 954848888547205148) (lf 7674737344151785357360) (lf 96217938911371)) (node (lf 34637770711055) (lf 954857687324721196) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 1044925283906158628) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 891790796242812942) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230220957885309060) (lf 1144014371850010678) (lf 9076861061328427384936) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 9371954895824997842998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416773) (lf 1130537660177088582) (lf 16443416773) (lf 16443416773)) (node (lf 140204310388927) (lf 9002749779680795328532) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85837127663780156267462668) (lf 7084333434206809341976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 828747552714588168) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 8781325793804024987656) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 8707745990788493377558) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3539315) (lf 7674638258362913259556) (lf 10134610055)) (node (lf 15637717129) (lf 810734802667208734) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874309) (lf 1130531059751780372) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 738667307118886924) (lf 7047274535) (lf 7047274535))) (node (node (lf 5436219407) (lf 918841536971112478) (lf 7674737348549831868472) (lf 5436219407)) (node (lf 8781505959783715651726) (lf 9371765740242601426990) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027382927) (lf 1071947981182058534) (lf 14027382927) (lf 14027382927)) (node (lf 7852433461) (lf 6494001589552452780046) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 918844280247222339) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558553) (lf 139650862661696) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430134423) (lf 1108015261108060268) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 9002893894868871446548) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459926) (lf 8265042148516679974936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 1107970729612066824) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 6789140484234552836104) (lf 6510338135) (lf 6510338135)) (node (lf 3506487) (lf 882795691481792544) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1071953475719790624) (lf 1204359)) (node (lf 303139) (lf 6420241642551826022428) (lf 303139) (lf 303139)) (node (lf 106115624304816) (lf 1130531059214909452) (lf 106115624304816) (lf 106115624304816)) (node (lf 15101305041) (lf 7231952413996934955016) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476770955) (lf 819744752580083736) (lf 8781695104366632828964) (lf 11476770955)) (node (lf 26941055082509) (lf 9371909846634584522782) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 91269867290656) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621353597059760200) (lf 7231952416195958210572) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013707411) (lf 107213927448620) (lf 8781587035567761784900) (lf 12013707411)) (node (lf 31339638579237) (lf 864790092823658548) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 1130511270958104632) (lf 15101206733) (lf 15101206733)) (node (lf 1144050111280365782) (lf 9076689875064563744782) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 31338296188937) (lf 1144030862041055299) (lf 31338296188937) (lf 31338296188937)) (node (lf 1007679) (lf 13691224140) (lf 1007679) (lf 1007679)) (node (lf 123159665344712) (lf 7674485120582419595272) (lf 123159665344712) (lf 123159665344712)) (node (lf 3277077) (lf 891795194289324054) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 1107993268392067104) (lf 2483200005)) (node (lf 12148056197) (lf 9371765730346996776988) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115943859833552900) (lf 882790748645785614) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 9002902895471056437256) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835717) (lf 878288799225069596) (lf 9003074048749571244070) (lf 112711552835717)) (node (lf 130303739076749) (lf 8264961094718503436332) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 135250333057056) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 666610812324053006) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86321931657349) (lf 98964368547892) (lf 9003074066341757288518) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 7896071254737473241142) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544200348022960848916) (lf 1130533261996294212) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1024123) (lf 747678904554356756) (lf 1024123) (lf 1024123))) (node (node (lf 253979) (lf 7084252369413516525592) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 698139315229851656) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 8707529810309797806088) (lf 1827027) (lf 1827027)) (node (lf 3473695) (lf 7305703369191469744150) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3228009) (lf 1108015258624950304) (lf 1543577607)) (node (lf 15637733541) (lf 123155772080156) (lf 15637733541) (lf 15637733541)) (node (lf 14430052551) (lf 738675560972320788) (lf 14430052551) (lf 14430052551)) (node (lf 15638241477) (lf 639588115048153100) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480967) (lf 13087506460) (lf 9076689893756261417008) (lf 10671480967)) (node (lf 91277957880799342247591950) (lf 9371954890327439704108) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629901) (lf 792724804284579878) (lf 130306960629901) (lf 130306960629901)) (node (lf 1990771) (lf 1071934784021987342) (lf 1990771) (lf 1990771))) (node (node (lf 47830836387863) (lf 918841539252813888) (lf 9076897092324469669996) (lf 47830836387863)) (node (lf 135802102669479) (lf 7896107289032050409536) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 1062963871671484496) (lf 121510330671253) (lf 121510330671253)) (node (lf 9408965512754617893054) (lf 7674638249566820237332) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990895282651873428) (lf 7084360455804573614104) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 891797947497889800) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 792708304429383688) (lf 8389369941) (lf 8389369941)) (node (lf 3457325) (lf 9076689879462610255894) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 7231952429390097743908) (lf 13355901063)) (node (lf 15637880969) (lf 7896026205547059920926) (lf 15637880969) (lf 15637880969)) (node (lf 12101424440460528091144) (lf 1130538756333289492) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986798663) (lf 882782497342226444) (lf 7986798663) (lf 7986798663))) (node (node (lf 3288604685) (lf 13087522846) (lf 9076689898154307928120) (lf 3288604685)) (node (lf 4362477615) (lf 109962840309806) (lf 4362477615) (lf 4362477615)) (node (lf 13624729743) (lf 1130504673351368752) (lf 13624729743) (lf 13624729743)) (node (lf 134705544077493) (lf 7674638246268285353998) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 6715326495144419672198) (lf 13422362691) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639449) (lf 918844283468480584) (lf 3825639449) (lf 3825639449)) (node (lf 14430036119) (lf 630578716770140168) (lf 14430036119) (lf 14430036119)) (node (lf 3293443) (lf 8707754996888236507156) (lf 3293443) (lf 3293443))) (node (node (lf 2214846493) (lf 112160387203096) (lf 2214846493) (lf 2214846493)) (node (lf 12819292335) (lf 1130484879725854732) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 8707601867903835865096) (lf 8523603999) (lf 8523603999)) (node (lf 3391803) (lf 1062939679260966944) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 891813885987192864) (lf 1335435)) (node (lf 1400995) (lf 7527046286976412385308) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 1107970729880502284) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 8707691939896383438856) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 918817891968114712) (lf 9002803832771928522790) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 10604216350) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012041) (lf 138001057775648) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 9076680866765797359628) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 918841538044854318) (lf 9076843027138708570180) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 9371846808334429126708) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 1130531062167699512) (lf 1728595) (lf 1728595)) (node (lf 1144050110474928310) (lf 9076842997451894620174) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 84122774184073) (lf 15033720928) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 139652204838996) (lf 1548467) (lf 1548467)) (node (lf 123159531028632) (lf 9002650693891923230728) (lf 123159531028632) (lf 123159531028632)) (node (lf 3408153) (lf 1098960780235374614) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 1071965570347876384) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 864776898684125212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 1044920335231418382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 8781587002582412951560) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 810737553593761820) (lf 8707691961886615994416) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 864785694777147436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323595) (lf 792723704772952100) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307833036972) (lf 7231799294908138962958) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117108525670533) (lf 878307492667850806) (lf 9003056057440805912656) (lf 117108525670533)) (node (lf 1499191) (lf 7896107283534492270646) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 936857584546742342) (lf 14295916741) (lf 14295916741)) (node (lf 2089211) (lf 891794094777696276) (lf 2089211) (lf 2089211))) (node (node (lf 1269907) (lf 7084261376612771282968) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 85221278220296) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 675614713043927048) (lf 1728715) (lf 1728715)) (node (lf 3195173) (lf 9076590800270807924758) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 6789149506826970382372) (lf 4764852231)) (node (lf 12416508041) (lf 6420241643651337650206) (lf 12416508041) (lf 12416508041)) (node (lf 8486466154191170060422) (lf 1130500273425743892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 7674485122781442850828) (lf 15906676901) (lf 15906676901))) (node (node (lf 2214715405) (lf 1144000075715338268) (lf 9076861030542101807152) (lf 2214715405)) (node (lf 97318524510351) (lf 810743598760230958) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 1130511269750145062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662547) (lf 6493992582353198022670) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517438318590189256710) (lf 1008911880586788928) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 954868682440998976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1062977065811017832) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040481) (lf 7231952420594004721684) (lf 1040481) (lf 1040481))) (node (node (lf 18144022421519) (lf 7379517368183718068248) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592311) (lf 1044920334828765192) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 936823494652723208) (lf 8389369885) (lf 8389369885)) (node (lf 3178801) (lf 9076734915458884042774) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133852209159) (lf 3473789) (lf 8707691955289546227748) (lf 40133852209159)) (node (lf 1044936279761125512) (lf 7527136360068471586846) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 110514274869385) (lf 792718756635082774) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1062926485121400844) (lf 16577798375) (lf 16577798375))) (node (node (lf 5436088329) (lf 783720904101576748) (lf 9076734934150581715000) (lf 5436088329)) (node (lf 106114751783085) (lf 117659421818926) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978771065159878) (lf 1130512369932877872) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1103514964915290292) (lf 9076590795872761413646) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551489900678) (lf 1144024269602144328) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 9371900862525073948744) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 7674476113383164837896) (lf 135804116164759) (lf 135804116164759)) (node (lf 3514795) (lf 9002947938064399990804) (lf 3514795) (lf 3514795))) (node (node (lf 35736342749209) (lf 9371954879332323426328) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325167) (lf 738675560435449868) (lf 17114325167) (lf 17114325167)) (node (lf 15101321375) (lf 6789149491433807593480) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 828753594659684384) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 1107976775717404704) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 7084261378811794538524) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362543153) (lf 1130504670935449612) (lf 4362543153) (lf 4362543153)) (node (lf 1826975) (lf 6789194527430081380360) (lf 1826975) (lf 1826975))) (node (node (lf 10268778629) (lf 3506559) (lf 8560181053094384680996) (lf 10268778629)) (node (lf 11745468587) (lf 109961766567966) (lf 11745468587) (lf 11745468587)) (node (lf 13490512009) (lf 936833944711200790) (lf 13490512009) (lf 13490512009)) (node (lf 16040911015) (lf 7674584201973245181964) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090458612383756) (lf 878307491996762156) (lf 7674737355146901635140) (lf 10035389090458612383756)) (node (lf 3691421747) (lf 1144009971320455214) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 1062946279485440048) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986667575) (lf 7674728318260832927758) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301653) (lf 112158508154947) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 13422788680) (lf 106115288703129) (lf 106115288703129)) (node (lf 14430150809) (lf 5534662808028219293704) (lf 14430150809) (lf 14430150809)) (node (lf 3293449) (lf 9076861015148939018260) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1098979471933243424) (lf 1089541)) (node (lf 10773348927599370608674) (lf 7379508363183486566428) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1663171) (lf 85221680873486) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 8707745983091911983112) (lf 1876131) (lf 1876131))) (node (node (lf 5167751181) (lf 10939990040) (lf 9002893904764476096550) (lf 5167751181)) (node (lf 130304007577771) (lf 95669054717996) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 114359611818016) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 9002947933666353479692) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190542357) (lf 819754099167117364) (lf 8707800060372300988486) (lf 46731190542357)) (node (lf 103916265447573) (lf 9371900851529957670964) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 1130538758749208632) (lf 16309215443) (lf 16309215443)) (node (lf 974953) (lf 675621310113693716) (lf 974953) (lf 974953))) (node (node (lf 12416393367) (lf 1597564) (lf 12416393367) (lf 12416393367)) (node (lf 1564843) (lf 139653010145376) (lf 1564843) (lf 1564843)) (node (lf 1007699) (lf 6124985639985762959368) (lf 1007699) (lf 1007699)) (node (lf 3440925) (lf 7231862349700968775702) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 1071971067906097184) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 7822338307344378200092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1098963530759962638) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 9076842994153359736840) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154239499) (lf 918820090991370268) (lf 8707746005082144538672) (lf 3154239499)) (node (lf 61026184060967) (lf 7896125292435443646508) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510062301381) (lf 1130512369127571492) (lf 121510062301381) (lf 121510062301381)) (node (lf 1648378493627318318) (lf 792711602964267022) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7822230220957885309074) (lf 12215148598) (lf 9076897076931306881104) (lf 7822230220957885309074)) (node (lf 30239992635415) (lf 117659958689846) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804037) (lf 1130533262130511942) (lf 14832804037) (lf 14832804037)) (node (lf 2089087) (lf 6493992585651732906004) (lf 2089087) (lf 2089087))) (node (node (lf 85837127537679366701088780) (lf 7527046284777389129752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107765) (lf 1130494775062216712) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 7305586267904576503816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162407) (lf 7305793441184017317910) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3309935) (lf 6789194542823244169252) (lf 10134560903)) (node (lf 15637815461) (lf 7379508364282998194206) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874311) (lf 1130512368053829652) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 675616912067182604) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435940873) (lf 864777994370547742) (lf 8707746009480191049784) (lf 5435940873)) (node (lf 131403384938639) (lf 7896026214343152943150) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415695) (lf 1044926383417786406) (lf 14027415695) (lf 14027415695)) (node (lf 2007157) (lf 8560027918612425900046) (lf 2007157) (lf 2007157))) (node (node (lf 100615985504407) (lf 105561438314560) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 123158187999296) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248573974) (lf 1071986464089030764) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389402689) (lf 9002839851673342902292) (lf 8389402689) (lf 8389402689))) (node (node (lf 86441664369572064459407374) (lf 7527172385566955733016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 1130534357481406472) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1107960283042938888) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 747687700647411744) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 936845484885409824) (lf 1335429)) (node (lf 4362346521) (lf 86871887822876) (lf 4362346521) (lf 4362346521)) (node (lf 869299194305118384) (lf 1130512367516958732) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510223393) (lf 8560081958509419560968) (lf 6510223393) (lf 6510223393))) (node (node (lf 1138699) (lf 711652308504789016) (lf 9002947946860493013028) (lf 1138699)) (node (lf 8633859947400709554314) (lf 116558836432926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 1130537656955863062) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 7674638245168773726220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 11544059948) (lf 9076689904751377694788) (lf 1543675923)) (node (lf 12282388627) (lf 9371765743541136310324) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 1130537658700693552) (lf 6510223433) (lf 6510223433)) (node (lf 140204310323415) (lf 7674737325460087685134) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 18143619751945) (lf 14228676692) (lf 18143619751945) (lf 18143619751945)) (node (lf 516157) (lf 954875279510765644) (lf 516157) (lf 516157)) (node (lf 15101239497) (lf 6493893499862860808200) (lf 15101239497) (lf 15101239497)) (node (lf 3457297) (lf 792716001010778134) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 1044942872669356064) (lf 4630585349)) (node (lf 12148121765) (lf 810733703155580956) (lf 12148121765) (lf 12148121765)) (node (lf 42336097181701) (lf 1130494775464869902) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892515) (lf 8560181037701221892104) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835723) (lf 83571205759000) (lf 9002947947960004640806) (lf 112711552835723)) (node (lf 103915728511117) (lf 8264952087519248678956) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162635) (lf 130852286480416) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 9076861010750892507148) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657363) (lf 12080930868) (lf 8707908146763358076998) (lf 86321931657363)) (node (lf 134702322458773) (lf 12080611380) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 1044942876092203076) (lf 1744981) (lf 1744981)) (node (lf 958521) (lf 8707538824106122330132) (lf 958521) (lf 958521))) (node (node (lf 12416393353) (lf 139646433460291) (lf 12416393353) (lf 12416393353)) (node (lf 1466523) (lf 1130480481410842632) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 7305577260705321746440) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 9076536757075279380502) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 1099005860212703264) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 954848891231698972) (lf 11879637157) (lf 11879637157)) (node (lf 12027736542807803314182) (lf 1130485979774369812) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6778560549) (lf 9003083039456151584776) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480971) (lf 963856087936163868) (lf 8560181059691454447664) (lf 10671480971)) (node (lf 61026049777679) (lf 117659287601196) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 1130531060825522212) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452463) (lf 936826793187606542) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 1144014369366499382) (lf 9076897090125446414440) (lf 1237015)) (node (lf 101717107957911) (lf 12214829110) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295802005) (lf 1130538759688732742) (lf 14295802005) (lf 14295802005)) (node (lf 1148555360443678942) (lf 6789194534027151147028) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 121506572181645) (lf 7379481339386699038744) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 1130504670667014152) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 9076473698983914684424) (lf 8389402717) (lf 8389402717)) (node (lf 3309863) (lf 9076680872263355498518) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 8560081973902582349860) (lf 11208351879)) (node (lf 12416589961) (lf 9371756724247253647390) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 1062934734143586324) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 747674506507845644) (lf 7986864231) (lf 7986864231))) (node (node (lf 2214699017) (lf 954849988058832926) (lf 8560181064089500958776) (lf 2214699017)) (node (lf 1450033) (lf 7379562416274619760686) (lf 1450033) (lf 1450033)) (node (lf 14966988943) (lf 1130537658029604902) (lf 14966988943) (lf 14966988943)) (node (lf 68727329169461) (lf 6789194530728616263694) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488007) (lf 918844288233209928) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 1144019866925105216) (lf 4362543159) (lf 4362543159)) (node (lf 14967038151) (lf 1130538762373087342) (lf 14967038151) (lf 14967038151)) (node (lf 3187075) (lf 9076680871163843870740) (lf 3187075) (lf 3187075))) (node (node (lf 999903581552459918) (lf 109961363914776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 1130538755527983112) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 7231862342004387381256) (lf 6510338079) (lf 6510338079)) (node (lf 3178809) (lf 891802890870751264) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1098975073886666784) (lf 1335431)) (node (lf 319523) (lf 6641602571436743295004) (lf 319523) (lf 319523)) (node (lf 106115624272048) (lf 1062934733606715404) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095056) (lf 7305739390291907379208) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624254603) (lf 864780748853870616) (lf 9076843009546522525732) (lf 13624254603)) (node (lf 59926672416805) (lf 123155906297886) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638077641) (lf 137999849668640) (lf 15638077641) (lf 15638077641)) (node (lf 15638257865) (lf 7305739392490930634764) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161191059) (lf 1144008874291871788) (lf 9002947964452679057476) (lf 14161191059)) (node (lf 33538930286629) (lf 7822320306140008218676) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101206729) (lf 1130512370469748792) (lf 15101206729) (lf 15101206729)) (node (lf 1144050111280365750) (lf 8560226076996030562318) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10330428900450345598996) (lf 14362001475) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 417835) (lf 139651667968076) (lf 417835) (lf 417835)) (node (lf 1008923978503880856) (lf 8559928836122088685576) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3162391) (lf 936831191234117654) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 936857579513495584) (lf 4630683653)) (node (lf 15369412773) (lf 7527136358968959959068) (lf 15369412773) (lf 15369412773)) (node (lf 117111747322053) (lf 891797947900542990) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 9076689871766028861448) (lf 1990851) (lf 1990851))) (node (node (lf 112711552966797) (lf 774708756574732316) (lf 9076861025044543668262) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 100067101294636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 135248185573408) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 675618011578810382) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 99516339658901) (lf 1144013272338382900) (lf 9076861042636729712710) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 105565330604086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509879316) (lf 1071964473856475204) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1040507) (lf 792714901499150356) (lf 1040507) (lf 1040507))) (node (node (lf 221203) (lf 7379400274593406222360) (lf 221203) (lf 221203)) (node (lf 2056347) (lf 1130484879457419272) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 8781316786604770230280) (lf 1827019) (lf 1827019)) (node (lf 3490079) (lf 7674638250666331865110) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 1108016358136594464) (lf 2617319431)) (node (lf 12416589991) (lf 10469998620) (lf 12416589991) (lf 12416589991)) (node (lf 13490512007) (lf 747682760227078164) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 6051171644292049518604) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745353871) (lf 89620667662364) (lf 9002947953457562779696) (lf 11745353871)) (node (lf 91277957943850287122169870) (lf 11543740460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 1130500274633703462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986913395) (lf 1098956382188863502) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447000599) (lf 954868685058244672) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 109964048269376) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 1130533262801600592) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040509) (lf 8560081965106489327636) (lf 1040509) (lf 1040509))) (node (node (lf 990895282651873420) (lf 7379508360984463310872) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 1130512367248523272) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 828737101985218568) (lf 6241820701) (lf 6241820701)) (node (lf 3359023) (lf 8560226081394077073430) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 7305739405685070168100) (lf 13356032135)) (node (lf 828759099600830600) (lf 8264961087021922041886) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912455614661) (lf 85222217744406) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 891789696731185164) (lf 7986798631) (lf 7986798631))) (node (node (lf 5436088333) (lf 89620801880094) (lf 8560226100085774745656) (lf 5436088333)) (node (lf 4362477613) (lf 900815591307804718) (lf 4362477613) (lf 4362477613)) (node (lf 16040681615) (lf 882802294390292528) (lf 16040681615) (lf 16040681615)) (node (lf 134706416615636) (lf 8560081961807954444302) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7895918115861830975622) (lf 13423370312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 9371864833728054919240) (lf 4362543129) (lf 4362543129)) (node (lf 16577650839) (lf 6051162634893771505672) (lf 16577650839) (lf 16577650839)) (node (lf 3350935) (lf 9076689878363098628116) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749213) (lf 116558433779736) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819292319) (lf 698140415009931276) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 8781388844198808289288) (lf 15101321431) (lf 15101321431)) (node (lf 3440955) (lf 1098968476816801824) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597579) (lf 3375437) (lf 936849882931986464) (lf 1597579)) (node (lf 1466531) (lf 7895981168451274506268) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1130538755796418572) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 9002839845076273135624) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 918841536568459288) (lf 7674674288259443916838) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 139648580960286) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560226109437932765320) (lf 107762541953056) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 7674737324360576057356) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 11678277678) (lf 9003074065242245660740) (lf 1220629)) (node (lf 64324987297813) (lf 112162266251316) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 1062950677531951160) (lf 5839167571) (lf 5839167571)) (node (lf 9372058511608756486326) (lf 9003074035555431710734) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101715094462613) (lf 15033172035) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 123159664394326) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 9076437670186895654920) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 1107967979624333334) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 1098987168514752544) (lf 11074084997)) (node (lf 1368103) (lf 9371810766343270563868) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1130531059349127182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 9002947931467330224136) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828892453707914) (lf 864780749122306076) (lf 9002839867066505691184) (lf 918828892453707914)) (node (lf 8707709974640019669132) (lf 7527172396562072010796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 1130500274499485732) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 7305586271203111387150) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136348821) (lf 900819991971561526) (lf 9076843033735778336848) (lf 117110136348821)) (node (lf 31339772796967) (lf 109963377180726) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416787) (lf 1130517868967493702) (lf 16443416787) (lf 16443416787)) (node (lf 2056435) (lf 1044916484389994516) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 7379409281792660979736) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 137997836353544) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 6124994647185017716744) (lf 2056403) (lf 2056403)) (node (lf 3227941) (lf 7231952421693516349462) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3309933) (lf 7231871364596804927524) (lf 2617434119)) (node (lf 15637880999) (lf 7527046288075924013086) (lf 15637880999) (lf 15637880999)) (node (lf 1646665) (lf 1130504671472320532) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 8707502790911056789516) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288457229) (lf 774708756708950046) (lf 9076897059339120836656) (lf 3288457229)) (node (lf 97318524477583) (lf 9371756733043346669614) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 891803996086911014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 6789140487533087719438) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546404981246148614) (lf 12886237248) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 9371900858127027437632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 1130533264412213352) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1040449) (lf 7305739396888977145876) (lf 1040449) (lf 1040449))) (node (node (lf 86440483642843358226989070) (lf 100065759117336) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362592303) (lf 1130531058946473992) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 1044909887320227848) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 8707908120375079010326) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4899151881) (lf 3506557) (lf 7305793448880598712356) (lf 4899151881)) (node (lf 1044936280432230536) (lf 7822284265248361283614) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14027399367) (lf 1130500273559961622) (lf 14027399367) (lf 14027399367)) (node (lf 15638257863) (lf 1098955282677235724) (lf 15638257863) (lf 15638257863))) (node (node (lf 5436219401) (lf 878297596391964716) (lf 8707908139066776682552) (lf 5436219401)) (node (lf 12953460911) (lf 9371909855430677545006) (lf 12953460911) (lf 12953460911)) (node (lf 999913480043151502) (lf 936845489918836784) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 134705476960436) (lf 7231952417295469838350) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 7896026205551422750854) (lf 954875276826345539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 117661166649416) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 8707493781512778776584) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 9076734914359372414996) (lf 3547567) (lf 3547567))) (node (node (lf 53328528793625) (lf 10201563160) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325151) (lf 747682759690207244) (lf 17114325151) (lf 17114325151)) (node (lf 1827031) (lf 7305658325498614562824) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 882796790993436704) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1106053) (lf 3195205) (lf 828759092217905184) (lf 1106053)) (node (lf 53328528777241) (lf 7526983236581629083676) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362477601) (lf 882790748511567884) (lf 4362477601) (lf 4362477601)) (node (lf 17114587295) (lf 7231916385199915925512) (lf 17114587295) (lf 17114587295))) (node (node (lf 13490004101) (lf 3178881) (lf 9002902910864219226148) (lf 13490004101)) (node (lf 11611234443) (lf 900806795214782494) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 1130531059885998102) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 8560027917512914272268) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090458612383752) (lf 900827139401121836) (lf 8560181070686570725444) (lf 10035389090458612383752)) (node (lf 12282405043) (lf 7084369478396991160372) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 1130533260654116912) (lf 1712209) (lf 1712209)) (node (lf 69826975031351) (lf 8707745986390446866446) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 18143619768329) (lf 1144026463994478659) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 139651399532616) (lf 12416622745) (lf 12416622745)) (node (lf 15101255881) (lf 639585916024897544) (lf 15101255881) (lf 15101255881)) (node (lf 3326217) (lf 9076897043945958047764) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3375445) (lf 1107986671322202144) (lf 872488965)) (node (lf 10773348923200854310916) (lf 7527082315773431414812) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728707) (lf 137998239006734) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 9002893888271801679880) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 10201096216) (lf 7674737338654227218470) (lf 42334217805837)) (node (lf 130303739125925) (lf 7379508371979579588652) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925323) (lf 127553751547936) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 9076734909961325903884) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801155093) (lf 864790095440904244) (lf 8781587036667273412678) (lf 46732801155093)) (node (lf 101716973625493) (lf 117659824472116) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 891820488761327684) (lf 14430134419) (lf 14430134419)) (node (lf 974905) (lf 6789077440436839301140) (lf 974905) (lf 974905))) (node (node (lf 101715094446217) (lf 17046986878) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564827) (lf 1144037459111149664) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 6493920521460625080328) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3473693) (lf 7305649325995941199894) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 1098992666072973344) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 7896125283639350624284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 1130537656418992142) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693605) (lf 8781713103371979554824) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154239495) (lf 918841536836894748) (lf 9002893910262034235440) (lf 3154239495)) (node (lf 61026184060943) (lf 112161729380396) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323589) (lf 936838892849070116) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718443) (lf 828740400520101902) (lf 17114718443) (lf 17114718443))) (node (node (lf 7822230218758660702340) (lf 13087719478) (lf 8781713156148537688168) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 123157516910646) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 1071965573368102982) (lf 16443482325) (lf 16443482325)) (node (lf 8523800687) (lf 7231862348601457147924) (lf 8523800687) (lf 8523800687))) (node (node (lf 85837127663781805736280084) (lf 8264916047727113371672) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 792718755695558664) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 8559964864919107715080) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 7674728322658879438870) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3342703) (lf 7231916400593078714404) (lf 11208302727)) (node (lf 12416491657) (lf 7822230222052832739358) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 936833944576983060) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 8707538819708075819020) (lf 7986815079) (lf 7986815079))) (node (node (lf 3288604687) (lf 878307491057238046) (lf 9002893914660080746552) (lf 3288604687)) (node (lf 7010555477762724118670) (lf 100067235512366) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 1130531060959739942) (lf 14966988999) (lf 14966988999)) (node (lf 8389566549) (lf 9002749776382260445198) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171548823) (lf 1144019869408149568) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 1008911877969543232) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430134471) (lf 1099008061853302892) (lf 14430134471) (lf 14430134471)) (node (lf 794689) (lf 7674728321559367811092) (lf 794689) (lf 794689))) (node (node (lf 855771350710796430) (lf 7822320290746845429784) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 1098963530357309448) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 6125057697579801018376) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 792723697592205344) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1044931877552914464) (lf 1597573)) (node (lf 6509830169) (lf 711654511353249820) (lf 6509830169) (lf 6509830169)) (node (lf 869299194305118384) (lf 936833944040112140) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600452128) (lf 8707655911099364409352) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1006739467) (lf 774708756306296856) (lf 9076734923155465437220) (lf 1006739467)) (node (lf 1417261) (lf 954849990743326750) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 1130538756467507222) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 8560081960708442816524) (lf 1908841) (lf 1908841))) (node (node (lf 82814444134824463330082835) (lf 13087637548) (lf 8560226106682844512324) (lf 82814444134824463330082835)) (node (lf 8929043885775664726162) (lf 7822284277342989189172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513262256791060552) (lf 1107982275759226928) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204310323383) (lf 8707754993589701623822) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31338296188949) (lf 116559172304980) (lf 31338296188949) (lf 31338296188949)) (node (lf 516147) (lf 117661435084876) (lf 516147) (lf 516147)) (node (lf 15101239449) (lf 6789041405042750504968) (lf 15101239449) (lf 15101239449)) (node (lf 3358995) (lf 828744798566613014) (lf 3358995) (lf 3358995)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 1062957271447273504) (lf 2483134469)) (node (lf 11611185285) (lf 7896026204447548293148) (lf 11611185285) (lf 11611185285)) (node (lf 97926681079912863791333380) (lf 792718756098211854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 8707754990291166740488) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 1143997876692082712) (lf 8707908129171172032550) (lf 95118293049477)) (node (lf 130304007577741) (lf 98967589650476) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 138005084799008) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 9003083041655174840332) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 99516339626131) (lf 13087703092) (lf 9003056051943247773766) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 1130531062973005892) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852597305) (lf 9076473705580984451092) (lf 7852597305) (lf 7852597305))) (node (node (lf 828746454143238280) (lf 5829873772398985314328) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056371) (lf 698136016694919176) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 7674512142180183867400) (lf 2056413) (lf 2056413)) (node (lf 3408159) (lf 7305658333195195957270) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3178857) (lf 1108013059601661984) (lf 1105927)) (node (lf 12416508069) (lf 117658213859356) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821732469624815622) (lf 85222083526676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 9076870015751124008968) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222795) (lf 10940022812) (lf 8707755012281399296048) (lf 11745222795)) (node (lf 91276186993368266130636814) (lf 123156845821996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 1062939682415673380) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 1044913185855111182) (lf 17114718383) (lf 17114718383))) (node (node (lf 47830433718291) (lf 1144021519950659638) (lf 9003083094431732973676) (lf 47830433718291)) (node (lf 105015777091735) (lf 139650191573046) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443416725) (lf 1044949473161969744) (lf 16443416725) (lf 16443416725)) (node (lf 1148555360443547838) (lf 7231916391796985692180) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 846763051944411276) (lf 95667712540696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 882790748243132424) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 738665108095631368) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 7674737329858134196246) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 9002803831672416895012) (lf 13355835527)) (node (lf 15637881009) (lf 7084369466302363254814) (lf 15637881009) (lf 15637881009)) (node (lf 57729259970569) (lf 1071941933398343700) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 792710503452639244) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288440841) (lf 10940039198) (lf 8707755016679445807160) (lf 3288440841)) (node (lf 35737416622125) (lf 105564793733166) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730767) (lf 1130538757541249062) (lf 16040730767) (lf 16040730767)) (node (lf 112434676543674628493180980) (lf 7231916388498450808846) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 118208171532423) (lf 954873077803057219) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655833) (lf 7822338331533634011208) (lf 3825655833) (lf 3825655833)) (node (lf 14967038103) (lf 1130538762775740532) (lf 14967038103) (lf 14967038103)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 900803496679899160) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 698136016963354636) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 7305649318299359805448) (lf 8523604055) (lf 8523604055)) (node (lf 3277113) (lf 936838887815544864) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1107982273275625504) (lf 1597575)) (node (lf 1351843) (lf 7084324429206577840156) (lf 1351843) (lf 1351843)) (node (lf 106115490054320) (lf 1071941932861472780) (lf 106115490054320) (lf 106115490054320)) (node (lf 876647) (lf 7674674271766769500168) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 864774695835664408) (lf 9076861023945032040484) (lf 11476787339)) (node (lf 59926672416781) (lf 1008893186271871006) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399305) (lf 96767425511456) (lf 14027399305) (lf 14027399305)) (node (lf 15638241481) (lf 7674674273965792755724) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 1144021519279570988) (lf 9076734940747651481668) (lf 12013723795)) (node (lf 31339638464533) (lf 109963242962996) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 936849887965347896) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144050111280234678) (lf 8707800029585975410702) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10330428900450345598984) (lf 117656066375747) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558540946620442) (lf 1144026463994871884) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 117661972889752) (lf 8707502788712033533960) (lf 117661972889752) (lf 117661972889752)) (node (lf 3277079) (lf 1044917583901622294) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 1044943972181000224) (lf 4630814725)) (node (lf 99517413499013) (lf 7822284264148849655836) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 1130512367651176462) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 8560226073697495678984) (lf 1990819) (lf 1990819))) (node (node (lf 774704907278172292) (lf 878296495806578716) (lf 7231952435987167510576) (lf 774704907278172292)) (node (lf 8707709976289488486564) (lf 7527136367765052981292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 138005219033120) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833233580) (lf 6051207674188580175886) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117108525703317) (lf 1144013269854871604) (lf 9076897071433748742214) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 864791192335286326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308434414017740820) (lf 1130537660042870852) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007731) (lf 828743699054985236) (lf 1007731) (lf 1007731))) (node (node (lf 1286299) (lf 8264843990133075312664) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 698140414741495816) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 9002677715489687502856) (lf 2056415) (lf 2056415)) (node (lf 3522847) (lf 8560081966206000955414) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 1108019656671526944) (lf 4764803079)) (node (lf 11879637129) (lf 139648446742556) (lf 11879637129) (lf 11879637129)) (node (lf 15503909063) (lf 1130494775867523092) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 6493893502061884063756) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 85770229014556) (lf 9076843016143592292400) (lf 783713206178758790)) (node (lf 91277957943850287122137102) (lf 139649520484396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 1130504672680280102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111830139851395719213236274) (lf 1107963581577822222) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 47832447049751) (lf 954868679756505152) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 112163071557696) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 1071971070926241872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523849825) (lf 8707655917696434176020) (lf 8523849825) (lf 8523849825))) (node (node (lf 8117414155484147122316) (lf 98966247473176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 936833943771676680) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 882780298318970888) (lf 8389369933) (lf 8389369933)) (node (lf 3457327) (lf 8707800033984021921814) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7674674287159932289060) (lf 7305658333200028598407)) (node (lf 1044936280432230564) (lf 100066161770526) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13490512069) (lf 738675561106538518) (lf 13490512069) (lf 13490512069)) (node (lf 6912794663) (lf 936825693675978764) (lf 6912794663) (lf 6912794663))) (node (node (lf 5436219405) (lf 86869740642334) (lf 8707800052675719594040) (lf 5436219405)) (node (lf 1369129474381430828) (lf 112161863598126) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14966907023) (lf 1130511270421233712) (lf 14966907023) (lf 14966907023)) (node (lf 134706416615604) (lf 8707655914397899292686) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7896026205551489900690) (lf 109959484866627) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11511056563710617616408) (lf 116561655005256) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135804116164807) (lf 6493884492663606050824) (lf 135804116164807) (lf 135804116164807)) (node (lf 3449251) (lf 8560226080294565445652) (lf 3449251) (lf 3449251))) (node (node (lf 53328528793629) (lf 117657945423896) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325175) (lf 85221546655756) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 9002749773083725561864) (lf 1843423) (lf 1843423)) (node (lf 3473723) (lf 1107975676205760544) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335443) (lf 3391821) (lf 1044936275599491104) (lf 1335443)) (node (lf 1351717) (lf 8264916049926136627228) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 698139315632504846) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 7305793433487435923464) (lf 1925349) (lf 1925349))) (node (node (lf 1946263563) (lf 954852741401444376) (lf 8707691956389057855526) (lf 1946263563)) (node (lf 90673421238059478307651596) (lf 1144001175227432990) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 138001863180320) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 9076689873965052117004) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944596496403) (lf 13087653934) (lf 9076861041537218084932) (lf 15944596496403)) (node (lf 93089501971846011145191444) (lf 7896161325630509187124) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 1130533261190987832) (lf 14430150867) (lf 14430150867)) (node (lf 974965) (lf 9076861011850404134926) (lf 974965) (lf 974965))) (node (node (lf 10268893333) (lf 123156242071648) (lf 10268893333) (lf 10268893333)) (node (lf 1548443) (lf 14362312790) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 5534689829625983565832) (lf 761939) (lf 761939)) (node (lf 3490073) (lf 6125057705276382412822) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 1107994367903711264) (lf 13221568645)) (node (lf 56628540203047) (lf 7527172387765978988572) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 1062934733740933134) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 9076734907762302648328) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 864776894858919964) (lf 7305793455477668479024) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 109962706092076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 828752501791981604) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307430383788) (lf 9076473702282449567758) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 117110136283269) (lf 900827140072210486) (lf 8781713142954398154832) (lf 117110136283269)) (node (lf 31339772698647) (lf 9371846809433940754486) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916693) (lf 1044943975603830854) (lf 14295916693) (lf 14295916693)) (node (lf 2056427) (lf 1062930883167911956) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 8264852997332330070040) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 738675560167014408) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 6493929528659879837704) (lf 1728667) (lf 1728667)) (node (lf 3260709) (lf 7305739397988488773654) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3162479) (lf 7305658340891777351716) (lf 4764917767)) (node (lf 15637733513) (lf 94568603549726) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453701) (lf 882790749048438804) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 666609712812425228) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435940877) (lf 878296495940796446) (lf 7305793459875714990136) (lf 5435940877)) (node (lf 131403519221927) (lf 7084369475098456277038) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 1130512369261789222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880275) (lf 7231862345302922264590) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301523) (lf 12885450816) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 117660629778496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617996332616565440534) (lf 1130534363923857512) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8523620417) (lf 7674674278363839266836) (lf 8523620417) (lf 8523620417))) (node (node (lf 86441664234464075638292494) (lf 9371765728147973521432) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4362592287) (lf 1062934733338279944) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 1062924286098145288) (lf 15101305037) (lf 15101305037)) (node (lf 3375413) (lf 9076843001849941131286) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205143286557491204) (lf 3539325) (lf 7674728330355460833316) (lf 9740205143286557491204)) (node (lf 1044936280432214152) (lf 105563719991326) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107132035271) (lf 1130504671606538262) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1107962482066194444) (lf 15638257831) (lf 15638257831))) (node (node (lf 5436219425) (lf 810742501865848876) (lf 9076843020541638803512) (lf 5436219425)) (node (lf 12953460909) (lf 123156980039726) (lf 12953460909) (lf 12953460909)) (node (lf 1071971074081079438) (lf 1130517867491098672) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023543) (lf 7305739393590442262542) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 963882476215304259) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 963880279742267464) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 9002641686692668473352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 8707908119275567382548) (lf 3383707) (lf 3383707))) (node (node (lf 4362346527) (lf 139648178307096) (lf 4362346527) (lf 4362346527)) (node (lf 9371810785588483047582) (lf 1130494775330652172) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587351) (lf 7674593206973476683784) (lf 17114587351) (lf 17114587351)) (node (lf 3375425) (lf 891803990382395424) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p31917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xce6119813f066b0ce41cd8334a51b17dc30a51b787f646da0bdc48b0ca61a620bbc17b002605da37ec4a109f91be608881408d7f1bf431086f88d771afc30f86baa517125c30a487b90f61f4e43487d2a5131ba43758b5aa50f07440889174a50b213c439880d24914a0e14182d4a503198411d527f86ae0d5413b527d8a86171293dc091016d07b61cf83990bf607b293cc0cd0045092e1fa83f9049549de1f98358a4eb18dc0115273822205d2938c61d0c3e1b42937c3ef082149b63b6884ea4bf19a433590a6844f084c017829b044d495e92b925f1cb603cc779526b8122035a934c5fd0b891c6e04880ba8e2f1c5c314871aa4cf0fbc209518d837246342e25265a4ca27e410089c0a4cb07e41078a94a4c70864930c689049547ee8fd8203137207cc4e049b78b5216b427d41eb8c0a07aa3acc759136d282e1ce83a513bf0bfc20947fb872e200c3fd47e990e21fa24dfc7050e02277a4dbca0b136e07cc4df4a0b83f2080c50551b98bca4552143c2b7057e0a1c05c4a0587f246e20eac1b703a926ce108820f041626ca4ddc9bb041a07fc10489ae937728144d981f3137528160fc82031409497e07380db1d19497604880b8a4b706f40db80b88dc71484371525989ea171292bc0e901ea03fc72b525584360a1c0115253a2c20e240a052518682091a927c7810edb1db4926c80d0899492e00a8638a49319dc226c41b0899491e07d8ea690db106c030844e8ddf01540308e328457192c11586ef0f7e218c4365245860e0eda6cac0e91b29490e0248142a48308643428638a47f45ac3c0523d823215ac295523b8bee13f23ddc7bb10ea1e0a3eec86f0fb948e63498245246f45ac42747db90e61f6a91ac0f31d4948ce07b8e7ca463018c27e482b90e220aa917c6cf01ae13f2916c421092248ae01f8440a45318e439e86df0b89489e2478698a44b294c0f98a94a4470dd41b78b34a443084c8d4822a885f10642174e61805e00dc730444b8836112a90fc7b9243b21cc406521b8b62170c26b52198426089a90bc2090406278290ac0ed01f603e47464f27831a061c0c98f26a427018c03484fc9897312c5db81811765312e0c681871895484633c86988db71cf436d520f88321904235842e8db71b6c2e2520d862e190c01982288fdb1f1443987eca4170a1404b80d6a413482407b80dd1d99482672980eb1ced030630383fd0ea102f605e8009018104162858201020905961fa8164a40f178c21a84d68e231cec2ff87110e9d48160d983e302a20782901c1b903d548062fc91ff8e760fc43a851fd8ac21dde3bb87b0a3f726e40fc8a0ca3f31d545d251f794a6080c4fc4759841e082c10089ae882f2d940a5cba50eb22e8a0a2c1450016052a20ac417073210523b8c04908791dbe00287710edd47d604a84bd01751e76438879ca3e70fec3a951f18ca610ea7cac05300aa015c028804f01da03bc7ca8ecb1f26402c7ff82dd04b240dc8f88689207e1ca412a901aa3e3096481b821904aa092c80d83570e5240fa8f0c643044d3e5607680f100a601448f08f9509d63ad28f0c0ef01da03c402a8051009e47848068ecd20020b7412c91b504aa41041ab901d0e5241228f0c0ed00aa014402791e10d16473e21191cea3df15c422d51ed8a8215442e251eb86ae47428f4c5e309b5479e0248146a3cb0c6c84651e3822205e23a9c73b0ea51fbe43187eea3c313ac76151df898a17128eec421042e012c01151db8a3e17128ecc5e30b89310e43a879090bf21cc42f457989c2139c2bc85c49883310c62085c4a3af474c42851d58cc2012c21f4809908620228e9c8750f75474636c8718a39f15cc23e845aa39b0444023832d028d1f0e2b887188eeb1dd43e1409b837a026a8e5c0a3014a28828e4c5df0942144c26b51c78eae2b528e2c22f00451eb627584e905d504ee09d87aca3871cec12586850d121d4a8e0c219049546fe0888172a2b717848ad413b91062112098c13b0262008a8deccfd09d633e20e9c5e503a546ee1c483cf05fe10328dcc605037203540f651b78e76180c3678750a36b0864345824aa3670f4420951b18bbe145c26b51ab836e46aa3c9c8630f25216e437885a8fcb1b6437a477d8efa1f928d7c875100d20c64418830a35b1e8c4234837909220da3bbc777106946ae1e881d4a353202442187c0a34f0f3c8c9515d8bce45728d2c7e110e21e928d1c80710ea21428d0c69f0d6d21e63f0887110f1467e14282e8a33b19ec34c519b8ef621f28ccc6810e29465e1c4840ca32b086c10e83b6a3270a1415d47798ef21e34082519190021e8e43b87a2a31f08b41e982b4a31b04640f5518b884a109c2e25189860a0c828c3c51d0a69461628e8560a30702cc11b82bca3030c1c14283d3076d45fe0d885db038d45f629585c4a2f70f548bcc13522a945de0ff8a848eff1dfc4188560a2eb07540e883d5028d45ce16a8395069545c6182834a82cb06e40b281eaa2df1974220516d8f7245ae43987c490971db4425861a8faf21a43eb47d591061f528b4c1110045459e0dc81eca2cb220c3d647b590921ed2440c8831101458e1cd835aa2c30e0c1e6840ca2bf0f4c15b515d836e02d48adc3d703a91dee3bd87a8a2b306c405081c922af04143c5c7a310ee1e2a0e9c1b7026e074a8aac1b703a51a9e35383b10b89) (ReplayFast.packedGroup 6 0x205c91f867b262d48fe83b9089247e150c22e86992111489e08590830a861174844846320fe4b5c3c8908d1e92489c33f867b20c2423c391907725ca41ac95892df1f5116d6846872d20ed140e25085c489ff13fc2da85028217042c970d08904de4b82972c26f211121864378860a5c3422413992e0a5c70a5c32284b5263d4b8683592bba61a37c2958c057030604344e65293834a4c9a4e6c3470ab64a4c973410ba10642244e6810b04e237c2085d0830a864224231907f0f22042c99051e58a96165a433c6c50f9e1ff443347918ca64b82085d08325764184844854308c641fc329907725c6018422e8f490322489c316867b211e49443e388750f224ac4210804501221104011852d0a96042c8f2812aa44f420c84492270a85276e22e8698939b4aec9728df10a86117499c92bb25ca37c44e681a320ee150c22e908913b64bcc0d1867b0aea165c2cc85dd265e1b6436f8556a65f1c4c977c5f90c29276e01f808a939b4aec9728df120c241dc030854308ba42247d48e850f8e21d43c892ef139a4ce47a449cd8ca24234329907f030a276c01a89cca5df4aec830806120ee3ea474287cf0ffa205c33b841b25de4c5e847855b08a14bbe2a1845d233a4222972c07904e94b862a692e08fe3220c3f88396a577422412f90890cfe150c6f8922788c641fc771c653244d273608692ba8a8742242a189cd25ca01bc77180691be2038c97752fd8cfa4bf2972d0770cfa120c34c923f8ca24b924e6c54321122734139923ea61f0fc4209523fa11248fc2a152df80d6038c77152dd842a4b7291fcdf1247e273295bc6d90e2548fe137930e93b7194c328931720fd273691f808100ce018c0328fa920ee126c95b906120ee3ea419f8ee313b609c483582c3265e273291fd0831be241dc027923f00e2418497192df25a148fe9719077009e3ea491f933f20c148fe0c5923ea67f01b4990533d8c9e4bfa99dc31b0a5e04aa990d3211dc548fe03f923f1d0b0cfc9734543a112150c6f88e8504e64c947d490770cfa108c243845b0ab247bc84793391e92097c830805d0cea4a5299cc1a91fdf00ec0454e858a8637c48448273267209c48358e850936022a742c0391d0a03cc7f75339a1064ce40d18fa8a50b018494292e6a67341dc02f825f20c2085433b833f048e4a1694287cea66f0f3c15a53358bf61852999c42108814cc62f281d0a65f49dc1f983ab05cd4c0e403887500c24c0a3edd26b1dc51f163ed87c4a65b0fb4206839d05cd4cae1f58359073610323cac8730f29150e2a19088a6530cfc123531d8842011498e53278aea0d540bb432b8656153c37d52d1a5a201fa928c21524a14c7e34e86aea633156438b41eb83d649aa988c10d02b9150e2a18055262241822a1c54325633a140768fee8a874c648418543263e423c988906125624c947d452b18cea08541a382470f8a21cc3c092b0a64b19f421193248a8719f42118cc9198e0094016802920fe3d243298479087e110426784c108b6150c934532589064a72991c62b0c5a008a955c41b068e4aac97392c7a58e2052990c0e11fdd4c7e98c91ef21054c76268843ea637133c26085c4a5fb194c97e5319a622418402a930d20d64b44137907725c64b7c03f52c5a58a203298bc52f211947be211867b090647ba98ac66f0d894c4e337844ca6230964987d06b261b03e47f742a585b60a9404b828ca617015c22653098b6a1852983c55506561bea982cf49031a3fba981c80f24914c0610a805524a319d492852ff8d3e1ae297ec4790d314bee20c802d08614be633e848325ef193c34c51e3833a478a97ac28f0d714b8621092e0a5e71c9c84752f1a57a1ad2977c26f20d54bb63d187aea5d7085433a8347048d4ba62018376a5c3012497052e7842a19dc12352e58e5a4232971c025005a00a47a4907f0a9a108432992e1891e110296fc1931fdd4b761618244a5b720549638244a5a31e1c942c7fd102e492292fd2851fde497c96880e108d23b8c0379082a4bf3fbc942925f25a337c40318ee301ce41ac95a908d0e5e4b4292fcfef009e0384771806d00de497c841924da49a21cc4278692a5b30ff43039202a5af001c00b865d0a961102962c8730f0201fa942c04f20fe4a146f8802d08de3fbc0708ee300da01bc035925f21063ea4962818725514b5615682a3076d4b4e8d7880ea5a309b483b52cf8e564232948c54f0656051a0acc21503120cfc0ac9291048d4a1683f80692106019c830925f009e4a12966c725211d4b2e2a3854f22a94b2638b87190d024802963c8430f994a162309285258b118434952c38c5e1b42845c007002218f4845456f855e15ba845d08b0c820abc83f856f89a202ea2b5c56f0ad61712960d21d109d4afe1628244a57b18bc37a52bb863604aa915c42308f648aa95cc6d90cba18e295bc1891fdd4ad632e854b245945be210916ea567014c0ae800300fd4ac603f92af830e3fba956c347252d204e01580271d09056e20d844f02b64a3c40952ab8ce6156c22752a990aa4a9e03f92a590861e121b0c68700d2116a1afc35f07460d82951c0390e354836109920ca52f085494b52a182f2002c045529f8c6a18a494ec57308b54a6e005800702e54a660038174a52f19ac02e8246a52b08540868185067e091c949c15d25231f2c947c8630f2d)) (q (ReplayFast.packedGroup 6 0x1f3c12251cf80ca068c04551c38e5241c28dac5970b32177494651918bee1bf28bac60507fa459a8acc17502f20fd4742c60522cd2736345845a910703a407f8eda90ef19f422d46dba3161b6a2a0c47b0a810566335815890e701ac9504871836e4a1a115c213045521be0db917490d70f1c8ac48638cd6218a434c63d0d251f6e34087da909b19bc96d484980c22732421c21923851a9e39f86a68aa310842a8484183564a4241fc05525b920f621092b890770184955480380c23a123fec21323c1071e0d881c683bb06cc0ee41e38366078a3a1c7330e85089610982248453084c11441c9836207220e5c1b10395070e0d881c2838b06c40e24433883210ca0f2c1b303c907860d981e083bf06cc0ef4241842a0902227c41b089d091610a82448487085412147498e6a1d22228c41b08a11ede40187b68f57200c3d5479f90921e7a3c3c7fd0f0d1dce4218772902b210c40a482390d2208a40dc86910351e36434878c8fc321c43f047f590ee1fd23b5c8770ed5207e43b881e8fef220c3fb410f9106043a3f3c8830fcd20964378824800b21cc00246d790d61b5a30dc84d0c35169e42085a68ff320fc2d347f79076169a3fac83d0b4d0e5e3fc83968fe71fd41cb478f8fee0e5a3b5c7f3072d043e3c7810e800b1dac00247738ee600128c0c1b7266145f6039929ea2b70184973436188460d82125c2190495423e10b92808dc71cf437142278c8e089a213c4272479423603092489cc300cc730477188421dc2845c42123e1420e03991cea0ff06dc8ad411b8376046a146c21b05191d3639d874c8e9f1cec3a747518e761d420e7c1b7039d07460db81d083af06dc0eb423b842e08ea21ec4210879110e210844288b7108c22d430f843a0c3a295c4270a5507a60dc81e883df06e40f741e78372079a21fc421087d10ee210843aa0ef180c8f945b58d0e16d20adc21b02b51c461fb871081831cec060506180ea46d2406c42123a91e5e02d80611db11546264843e857f0eac1d2835a8217042c841880d00c21e5c830424782be008a085c24720ee042a15cc2b9073a0afa2a0c03f08461974915843f0aa215042815077a59a41ae24284230ae20d827d4c69f0d693d262d485ad09f937c632c931c99930fcc8c047a98f520e5c42487f8998f0c440a347cf8ffa1f3a406d083048e042c406846120fe4ad496748758942136a406d08302164b3c12392b5101a41fa431c21510c5203608586410cd220343494863858a48e242bd2370d2520363c2810a8f2f4b9412d82468f0b19a493646918b7615fa220c4a109f5091e6f8810b00061174237846920fe420c2108247009e015402990611f521a2c94e42479be2042c001846f20fe1084234908308ba3324663880d048e06ac2a680490ee21104310861d0cba42343488571260d1a468be8594848f20346f8810b000611bc83f842108d2420c22e8247034a15cc039845b0d0e423c8f292e0848f37c47a4880d0216000c2349083257641ac7d4810d03061a442ac8571211e091c0ae879710c61f2c94b87848d2337c4001810b08de41fc234908308ba1a4494a842102161a1c92f845a901b000c22e8df1021611bc83f84692106203483b482990ee20a2406c42102161cbc394908d211e4b5c2b8868708b5201e8c884088db71b6c2e281190a551f6e96187128aa7154c93e4247868e1e12001c10b048e4c7c0014247a57641ac6f892e5048e01543c2c25520c10cae10a82cd0489091e08592cd048e000c1958fa900e64b946f8868706aa4c143ed424780060cac7d4807325ca37c408587830f0a203443a884320c2201c3e682150cd6091c19d91e31e9200a494a807323c63d2408586870b6a474423b908d20fe18fc2978431883210c2195d08b211e37c4972885702161c8484692af00fe1f6c01486290c3a0cac7a4508b9be2215c0018687255e1f6a42bc00302161e1c3c287fd1086215c3e6880d20c219ac9569297211e0cec34391d1211a204e31f8692901b4bcc97247db8006108c95d906b1be2042c03f802d102641fc23b908b08b51a8610a8246854b085433593288007042c96f80030aea4b32001cfa91be2420c02b92e5021619a420d92df0ab2113c40a88430f9a4bcc8308215048a4abc001415b8d420a92001c2c1021619a420d8df100ae113c40688730f0201fc001881302b64cbc0ec80c90fb54bce95d825520d54b7e94a92e525e60d5496f9312a4c30b7c9305313a5ca4a4c1aa87170c0e0ff46648750a60b478c98252db842a4c4c16692daa5e7420c7d48df1255e4c9c9728df100ae042c03f802d005241fc7a492f3259d4b7e085868125bd493e334924ea4c301c410c835724c14b969729076a65f4aec835810b2117422c92f53279be2015c3c387fd102e042c992c66908994afe10a92bea2fb177c22d8013094217dc8be53218aba20d62d3883510e220fa98fc57125994c5e33592dca61b19043328692a60f1c8484752f38db2197498352e58e62042a970c721211947ce36791f2a5bf47449675295a11e1c94085d2e1021548fe0399324a11314fc2e244f789ee17122dac42300e615f422d454380ba4a52085c10b211219442da410b8216422433e89db0a85489e3288698821742249138df104e6420c08592271be2019c830867700ca3ea4027841b211241dc74287cf0ffa) (ReplayFast.packedGroup 6 0x21449a084f9226a4bcc8e1c4650d2541e67568377220648dc86d826704e6096c84b914b216a190c335934b0f7245ac9508f1f20f203dc8a15079892e4d1c83c47ed87d645821bbd31322860ddc78f923701d6436a1bbd1eb0936470c91b90db00c64c5c01c825f01164ce4829826b216a05fc0d18f850806425c7f08317067e4d0c3f68376a62f4c4c8a1923721b603dc7565313a46e436c98b806326263c7a98bd23721b64d3485a91eb0936470c98b85131e8e4ce488f8f850e5a09ac8a990970ca2193434c93490cfa19e43dc913522a245ac03092bea62f4d3c98b8f1ea69f48dc86d934d216a47ac24d91c309d613bc99c913522a23e1403082c5048a1f2c3e687ef102a11442ac859902fe068c8298fe108060cfc1bb831704d6425a9a6c25f23d54b4e255844d25a610ba98fd31f085d4aee74190b49dcf11ac4418ead253a213c90e844d00b63b9c78f51c3a3d6470c9a69142a3874aec33b8671238644d29a6d2bb246e436c33b8671226a454427c80eb1e3d4d2e017829324314d2601a831704514d1e0308065034648dc86d808b004a00f401c90971d5a0a4c90c87b922d648748ad833b10e64d162ac8450a687017419f86a0a683190431f911f256a454a773cee704a2425a99fc53510561fe298ed1d3263949a628f9268a663202c3ba8228a65f09cc8a5532980c219dc95f53279d061ee298fd1af263b21443495317a46e436c989c0e720a54c1e8a1911f0ca61542982c6430d254bce2779142a5bf13ac8a152bb84be42d294ac03d05714a461e7840d074a0aea91bc26d220609c48f5c7312295470e2749150a347474c1b48228a127474c11447bf8c0a480a3c9c7930f7d421609a83d50bce455283cc4eb22693b9e01b86430d2621448d791d3085e4864255828f2545331e01b8431045214b466344df8cd63b9a26cc4d90b5a137a831c67700c20b1492f505f85ca1a148e04883a3464a1a294c5290dc2046a3cbc549211105660ac87970216095c441505b8d1247aa7d3c307065d1a6e34d86c485170a2c31c41598f2e096c0ac8fa709363fa43988ff09f57470c8324fa781d2042a7d2c73120c93e7e2dc85c309f93d2631386b481271a94049828c9dcb0f441e686f89dc30fbc7424edf895e483a76cc3f7076d0d361a68178854b01741524ccd87da10423cbc1590936042c66687971dca03ac836479782b211742428f491db23b84335879709224b3476f4f498216056466684851e9203ac82c4f498216117433580eb20d24234248921d2576419a773d237254133360ac845d04da3334773906320f23ba424290849dcf0564773826d0e62416a773c26d08ba19ac248873120e6121496d9074999b056422e8ccd1db23b9433584851dc21e5c9368ee69d6f213c741d21d211933360ac845d199a3eac7cf866b090a3e9c846921d109e124494e8fa4999b09b40ac80830112021c22e8e8325224a5482f8ccd19964214831907900b642344268eb7250a205c849833b06821f3c0bc8177212a091400c811702321a047a4505fa5be417c82e805b25cb19a4966d2cd08994b7e75b873120ea41cc96dd08d259b487495dc84f25394abe3039166a52b12440ac4f4985823d2430286fd0b8a02ec35192d507fa1b42948c48502b13a1e2ef84d49d0709b40858e870e62037c7414e8781be3a1a773c693253a18fc76f92b51dcd4a1e0189286a50319242185249a0ca06247f351f38d424b1c227488391063b02840c155089d3eb62a693329e8f00fc76ec653087d05660ac91b49d6f19ac33b908494e300fc034808a82b33d1c7608a71255e05640858eb704ae220a75bceb71db23b840d68ee91db93d1e5388159255e3d1c085825701d203ac7f34f47821606b47a3810b1f5a03a47f48ee91fc93eb608580e91f113e8e1e891549e8f03a47f64ee9867e4a12538c159255e042c034836110ee27340d692cf1dd20d7c7a38a7101d23e247f4833f1fc93d1e96692db01d2492272ac501094229d604a80b88b270c2408d4159821629d495781a9035a0564085928109fe48e47a48e550aae4a342c94e558cf2489a0acc06910ee27349488fad02b211ac0748ff094eb042c53a8e55252a3b0413888829cab01a443b92de94eb39543298a7525c9395653a810b01d247ca53ace5500724abc085806906c221dc4e6929708b64b3c30e843f098214042fb81ad256a0d7c7d18f470a1a03a453a8fe925763f927a3d2cd25b6076c9794159a0ba01647a390811fd641cc08681db02b13eb67d5846b1f493e8e7d58fa30e523eb2979c72f1fe945be32c88748aab15548b752e780d221da972d21109fd4b8630381eea5bf3b940d692b51dba1cbc77344a5894a026a662ccc3198a171296dcfab03b63fc2967c60503d13ba67748ee50e523b72966cfa303b63fa295dc33f06823eb295cc06522b1395672a810aa55f042c8e780391cab395476080df1cd5468e8d1929ca46f48dc94e5281a5024214235907ca5574a74320803510a246bc21852a180b24c5a94fc66b04894a763208692a52f1a0c22d52959dca119477052919dca11ac76f52878962483a940c46508be420293ec05b23a9497e8e8908ca4931ca47fb523d8222456291cc5b30b7613f28f9cff108ca3fb28f8c5fb22cd478e2f081d09cab03a407a8e54a3c3177c30a51d5a11a19dc16191d1902e))) (q (q (ReplayFast.packedGroup 6 0x2eac608802d08de015c334869310a221548d792a5086201fc296817f0322050c5f848fb837606f447e88fb00454fce14a8bfaa7e306f40dd91dd180e009401e804717562fc4237869310aa4a949f88191049e300a9f8c07f01c6015c5f793ef89d6302a0efc15303bd4fb605381c8a7d709241c0827c8d471cfc35185c4a7d3173c9bf53bb865a4eea9f3c421084a13520b8c3f50c0205c490153e58c52187437d53e38b9e082c9ee53e18c02059c0f453df8c02059c90146918bfa1a4428253dd878e02840e453db841622f29ecd10f1c6e118c89153d788be11b470a53d58ada13f29e9c5690b894f46301874ea777197c11d44598bfa1164282517787aa4eea1e0c3c122ee2d529e7c5e10c290afe12482bf05d14ebe1fd8750a70b17848bd51798ec62e125c1c6e90dd62de21e0d385150a0f049d747df87e24f0a3c7c75b0ec22e221e0cabf07822e0c58b83cd03e645e452143c197060f041c481b3082a0bb417e8af303e603241f2828314860f440e985e1278e4d4c5bb9155170e2cf408e87350be60c143f883970f1e1f7c3da87d703ca0b3c5c2833f0dda0c829e6c3f108194f2e293811aa7930f449a953c78bc20f448aa83f1278b06ac20853c3879a0e1420853c18b6a27341ad53bf87e210429dec5ff23fd4eee09a81cea6cf0f1c9b386ed0f5621fc9d352c38c524b0a9dcc115276f1b7c29553b586a201c48df53b3879a10429d8c75513dd4ebe4f681f915091f663ec82d4a337180c8ff47d98f6a1f620e5d3a72336072a8dcc3d123714eb61e88410a7571f5416a53a985fa104a9d3c6ad0bae1d0a9d2c4a109a94e8e2fa8614a70b4e1454253a186fa10329cfc2ff08294e169c281ff16a94e76116832ea73719fc34c53998cb24cca3bec77d105d45e62f09178a72f178483f9155008202a40968022a72b1fa43d853938f5620ba9c8c38908294e169c28b8384022e0a9c7c13506654e361168330a6df0f3c17d936ea717115c31c5385a70a07cc5214b3b8e062cea9c2d38505fe17841e79155035610529c4c75517094e1e37386e916294e160fc89eca7070fac20953818bf605929bfc123038d21e643c8320a6fb0cdc9bdc3ab056d4de62069377874a0ada9bac13d22a94dce3568a54a6e320ac298536f87da104a9b6c53d0b894dae2f08fa2a6d30c143f853678782174405393658252072a9b1c58f17154d8641187a6a6bf1e8c3cd535d8cb24d6e15a935985121ad29abc24905cd46ae2f091aaa6ab17840ea535387d60dfc2084105814a032417881e3020a4d463c687b29f5f3ebc9a8806100be36f29a8cfaf1bfa01746e24faf80a6015402b8faea60f19349a552e7833649ca91bc48725cd45a63288653223907360208149036e07342e2505f80d645a2725c67704892106036905e86ef0ddc7259237108213bc983534f8c02480a7cacf9500fd4a7e3358055253e1a849a3c30507c20b543eb878ea62f19ac98252df8bf21d3a940c52f250147ce2ac833b23e54aee27484daa46f0ddc98b8e4a9d5b19847564cc78c9a331a8a9c60122cd1b7636e830ea29720cc2ae5143808a10f27d6c4771f5944d6321934aa23f198402584428b4f14742d346a58d4a0a3284bc6031fc141e6016807e9fc30fdc3a74f858c86199498e934a9e3f15cc23b89cc9d5b012c9994841908248dc7564ee789c215b62b685670b892106773914b06ee392c420845d08e211a42379143226a447c02284c922a2203421e863b0c3a197484b852d0a9a420c8a9802b1f0a3f8418e8183021a04ae09582289083210489a90791e3e4aec96f507986ee41e472552cd859a4a7a95dc3772576392a8a8c4750aa121061bb8e4b00ae4544773914b0cca210402292cd223d414e0c1807e908345441bb8e4b00ae3b9c8a5866520a6210422651038a9a1dc2420d34722860ddc725805722a23b9c8a58665102e20543c38855269e01fc0c98187031a440c7f08f85022221044099152a69f0ddc725802b005a425c88f934d8cc212242a8534786ee03ec72553418a8a14ec27284ed0b89436e332924c9dcf0ddc7258ee721b603e4829532f8c9a10bc90c84ab051e1c6a989c653091615422aac0490aa915460228550a57f192c9a544f789e613da8f5c671257d1e4e18c87929dcf0ddc7258ee723d63ab2979c64d085d1e4e325822882571e4c09550b58ce20912773c26f22064bcc8a88259216a19c41bb8e4b00aa099484b802b26264cbc12282cd1e3e13ac89a8ee725a14cbe1bb8e4b00561f34952807f1dce4cbc89a4ee786ee392c7738463008a447a997c3771c9613ac98bd0791e3d4c4e1bb8e4b260f4aec8a152f386ee392c0c99052a57703ec829523786ee392c8f5c0ed20a541e607090529dcf0ddc725845d08ce118c9834377a0f23b9c89a806900720ddc88181ad090a022a773c37722063b9c334932e9dcf0ddc881932f20f200e41bb9103246e436c9a08ee70022019c03190b51e3e4a843e3916b23a6213c8e19143092e099c84b91eb08c2447c264843d017615341478f8500661ff28f5d23721b64d047738067216a018c78f885725413b9e83c803906ee440c0d6808b2682117424b84912286447c8e18ee72576213a83cc3772206096c85a923721b641e47f0805d04e6452c3358267212e3ab401782930ffa1ee48b592dd1e3e0914162915123a6) (ReplayFast.packedGroup 6 0x216c42c8be3007e34d242cc6a70c8e0a5416083b1074e1a7436286af0cde216401f93ff0f5a349a42cc3b1074e2eac5e980f70f5a2f5a3b6c39f07620aec16083a705d6170c2d8842909ba1db4432869d11be2eac07b92e317ae21643d6885f262a2f4a46fc03d17f603cc648486597c600f4668476d8c8a00940db829524321ee43de87c110be216c4048865182e2f8c25a803b14361db421948658c8a10a434e86c525c61abc33793ef27fd1a9e353804b007e2efa353cbcf007a3302336c2c700620094353890b0cda191c90c87b910be0ec41d382c101fa03bc6078c170f5a1a74362866f18151a9e1d883a7058e0bac16081bb037a477407e80ef181e305c35387ad0d3a302c33780570d8a113440a88648d4f301c23186a690bb13ac6ab46a7980e302c23684eb181d19b60778bfa88f306ec0dc817f0322060c65f8c7706a205ca163c479058e19b435380ef177d1a9e33682c7073e0ec415d803108f2217448581b7044e1ef442d92e311be2f3c0248bb30d4e2eea46fc0ef0cd91a9e0e08a208cdb0b1c1cf83b1057600c423c885d121616c42dc85c30b7e1a9c0128bfb1756191c90c87b922d619b45fe886780aa47aa336c69d17f6191c01292190f7a216c35791d310a21ee43ca8213001a003c1cf83ad10ce304433f825d2382300c3368c0727fe106446f884b0da618e43288c1906620c6455748df8cde22de60584eb0d87038c5f7466d98062fec109800d001e0e7c1d680490ca62fc41978639062e1b4c4808aa1109619b43618c1b0e162ac2433c6650d2611742378469180e302c0248f1f139a41845f88bf50ab20cec029818326210b1e1cf83b1057600c423c885d1216219c0db81b911ba2fbc1638a1314b607cc5fb48678b62170c018803f09ba0e7c1d882bb08f2217448581bd0372219c11387bd10b64b8c06e80d71865219e01f81bd0372330425a8aa3058e035c614485d921633443238c17044e1f04404885d007e03bc5f1485d982e00942e181b70b62137469a84b5143610cc0778be300761db60428c6f024a271223cc031073e0ec415d85c3037606dc2d881bd23ba011c26e84791a6a305c63784b5052e286c0e08cac88f316c42e181bd0376477426e8031073e0ec415d8047007a06f40dd91dd004a08cc23c876d01de2f3a3b6c297036e12d432292e31546286c554885d058a20242178433025231545d9825308de31a223cc69d007a06f40dd91dd004a301c5d5864508f22ff41298c1108de19949f88869181e21448d78ede88f30b14338805510ce0912018c39f07620aec0dd83a7037a00c423c8217043e47743b68023116e237c14b88fd182e2ff417482c5123d237e2d885c309ba0ec40db83a7182a35949fe82e919d20b1448d80a7117122de1cf83b1057611e40de81bb042e008c311823b036e0e9c0dc88df116e244c655916103ea2412489c39f07620aec0de81bb08f2085c011876d043e00c41d388fd05d233aa23cc031073e0ec415d81bb0b720e9c0de847912164754174821900461d4448b8755122547564858ceb91f623742e181bb0b7206f448482190046108c282490b92164fcc60a490b85260a5c667490992120b1c1618cea9213170c2dc85b10b7e30ac1628c4091bb06f40dc80d688f300c41cf83b10576170c0dd83a70b6206f40dc8d051802342465d890905361374210802304320ba466988fb059a035c6174031873e0ec415d85c3037616c40de80311a0a30043b68cbb0536242426d84dd0842008c10c862519a611e41138cf90f7219dc030916b048a06e446e84ef019230ba484ccbb053606ec0de8909096612d467e8cf50842008c10c8625087e123424582788edb3004682839f07620aec2e181bb036e16c40de821723ba008c26e8cf5096a242c05088c680630e7c1d882bb0b8606ec1d385b1037a4fd4018876d05ce500410b91dd00461374211940317fa2fbc6038c0b00b247542308463182209ac5d55403852e501447d5401874e0e7c1d882bb27ea1db417380310b8606ec2d881bd28060a5ca0088fb0046108426e9405921212d466c82c31865500e5fe8bef17f60b0c14a88faa8030e7c1d882bb00620a5c486476d80620e7c1d882bb27ea170c2d884ef09b613e427781bb037a500414b890927fe12cc21091dd19c234ec011810b0cee01843128227087e1ee422e876ca80313bc0dd81bd28022fec14a890927fe10844868022a80313bc0dd81bd042e477401193ff130524260dd81bd1212242c01153ffa7fe12cc2578c06a7ff303c25a8d2a80630e7c1d882bb037606f40188023182a085c6678293036e22d49ff80a312114ffe60a85c30b62136c27792bb81ba30fa23cc5c30b6211e495d843e88f311ec23c8278a7f34fe42748d42a7f319dc03093fe80630e7c1d882bb27ea33a460a85c30b62108421184dd1a62350c018867700c24fe466782930c9a242c90c84b10f72354c8b593ffa5ba13bc61f53f9a7f2356c13593faa7f333a42118d4300c219dc2108d3108c24fe440a844ca7f3018433b81bd03721f349508245187e0b0406b53f58b8606ec2d881bd0432008c21084dd27ea30549fc8ccf27fb09449fdc0ef17bd4fe60db82931216028c45b53f5a7ea23f29fbd31d0ff94fd614a890e91fb108c21088fd052e243a47ec1bb036e301c6058bfb0c8a093c12882531806)) (q (ReplayFast.packedGroup 6 0xad435c4c6f888a279260dc64f24212af61e08c9c95630f045fb46a78d4e2af2361c4eb18751a9e36186a718dd2a8e2448c1a8d4f33ac1d88aa3073e1a9c15a8ab1042e06ec0de8423238934d648b869899d70e7c1d886a7056a2a8c1d388dd04a60ba265cc027005a301a558c5c30b721412353c6a71562027a353c09f15462eac5f183b1074e1a9c12982e904d2094c5e182c517960e7c1d3840f080a2bba353ccb9177e0a4c12e8bcb073e0e9c20786a699732efc1498be307620e9c5e182e9058a2a9263bd16d048931be04f8c1101de2f6a634c047277530661e08ca69547306404f84ef15453066361803118322f6a62ac1b9147d306633c87ac938b2f4c2308bce916f22dc23784711a5522de5eb846b179d1b0e55e86c3013e271423480ef116d2716361845d013e00c45d580dd175e13ac5e98461179e1964263843b0a961cac5f346c3813e271455e8c1901de1b0a610c05100a6420c6104aab89564bd2361c09f0d8606f40dd91dd180e19949868aab109e302c90e930a8d871b0c60b4c19957a027c4e280ef1831306e2a5843a98332fec3218aab181619a402b924c957b027c55e89c497eb0b9465c435186a209fa571c62f0d792af607e80ef181d2ac607c80ef17ed2aae275809f1547038c0778bee947f0f045dd49c5813e27145d549e58b8616e427d49af80c2218a42cc057089d137667a8cfd023f19644b6409f823e340426e8c01013e26bc5e3847108d221624d7c03f007633d462c846108d633e464b81c1237a30bc04281b70372242c63d818103b626ba485c1bb037215cc0ba409f823e340426e88df004a30042e181b70b62242c01f803d0076027c67a8cbb18b233f426b92870962202c3ba8229241a33c40d689e50246021c51f49e5810e2792485c90b1801237e320864319ea012c65d44dd91be047c6808031143633d40de81bb09ba008c600842319f2118404f890a89bb00c446f8a1b19ea047c6808c011546118467c84eb09b92a8e10b821904f2027e0dc8497013d2a860dd81bd0c6a49d250dc659091225b6263843e91bf33f460080f5192d047e60085c3037616c40de811f11be008c210842319ea33e45508cfd09ae12c422f896d0936286a550c11f122e1eb401848df823e245c01887ad073e0ec410b82b50c66047c018864f1802170c2d888df09ae1ae246fc21719760e7c0db83ad0f22123c62c93330a96342c19b831d11be22ea50dc0f1178d286619d915a922f06ec0de932291fb189c35e411f98020ec41d3811f0cf219fc17488dd09bb325c06d8c2e823f00c460084dd0076047a26ec0311802137401e811f978e047c3d6c64f092a1a6226ec4dd0062193c026849b0d311376018864f009600fc024848f0d3231645e381b90cc619fc33e867b19a633e46878055256231ec163855904ea069494d833b22b61f3440a8450858f06ec1d383ad037205d40be81a506b505ee0dc809f8782325a018c39f07620aec01882c71a0a300426e8cf50096012462c803f178e00940bd809f023f03c467e409f9a0232ec11387c10536084c5e381b709121eb467c841b00ae11a43228a19023e027c3b9417b809632ec6828c01044e1ee48b5804918b200fc5e381b911fa1eb40bd8cf90cfe19ec02b8cd31a1e456c9589251067631ec67881a5253523f62478c011a0a32ec14d8c59073e0ec415d85c30b620eb426d8cfd211612cc2a58d0b066e0c74554485999f233f43d6c4eb01b230ba322c859044d13761638c011a0a00c42e185b10852191425a84dd11fa0a6c65d803d178e00943d6842f100a202c8b58787008e316401e8bc7004a06ec0dc8f9502fe060c0c88c7b19e24a6c0ba824f067615cc669915b19f11eb61d883a7075a11bc231846d1a0233e467e84e923de48fc275826904a61eb46848d0f06c630bc6788cd3059a0d0457148fd8b62170c21484dd058e300468284b500620e7c1d882bb11fa242e5e380ed192d23f60db8a1b0076316446fc1c1192d0b1e018839f07620aec2e185b1058e305446f84dd1a62245c5ef803d121623f455080f7092e354a550cd4301ba30fc5508d530962117c55e4aa1876206dc1d388dd09de0ba45508a1901462af2550c46104be356a52dc1b9142523f61638c1511fa13e495d48fd858e00c448b8bdf007a333c46f8d31182a359452d88fd1ab611ac55048fd858e00c448b8bdf007a0e7c1d882bb11be34c460a890b007631b447e8aa19aa613ac95d48fd8b62170c26e84b111f9296e0dc8f851ab6121c509c3c11955245e16380ef1829237e60a803f27f519b627780dd18650b1e1cf83b1057600c416388df122e19b44e2c0f31775245e336803f122e03cc64e49178b62170c01f84dd052e12d45634913994211846534901836e286c0e080f7194923f60db8a1b007600f41cf83ad010a09cc4e2832f02462aa2336c0250b860e7c2d883ad175600fc01e803b09ba301c4858bfb11fa3044336890127fe021413989c518060cbc1b98aa8920319e424c92268cdb2fc45fd8c07073e16c41d685bf18320cdc2ab866c91fb19143fe87c123a620244288edf181e13a460584610cd21a4a46fc0ef058e1b0e36180fd09de303a432c4b508de10ba42cc7c1254a3e523b6c67902f51a9e2028ab88cdb14bc18e8aaa858f0b1c01880250cda1db435382950c8e48643dc87bd10be) (q (ReplayFast.packedGroup 6 0x2f7a483c5851aa6241c9898d31121234144898c6d1232333c326897519d2097468e93490f7248740718c3f09d613bc6a18d6500ae19bc48d49758762241c484839f122631b448c82b7199e34142c28d5300aa25d4402916b23d64fe46b249758b0a354c9898d31005a06dc4ba8d4308c64bcc25580bc92eb16146a984eb01c630fa48dc463089924662c28d53262634c401681bb037a085c021825304d2008c6748d1d084601540c88918922724242c28d53262634c401683b103760e7c0db81bd0082244c15b821704a608b40118ce90282108c02a817f1233350c23192d0922706dc0de80b6921316146a993131a6200b40dc825904ca09bc6748ccf1a3a015448487b90f8245ac40492511ad6244c17c926b187e038465549138b0a354c9898d31005a06dc05e84ab25e6118c8f78d42921319340db81bd24324d241478c6d008202da483cc150cda2f7c45cc0ed1955220e98192f28cdb0ec41cf81b7037a09ac138809f056e00e405b45858b8616e4283888309fa22e43368c15008a241c23d81bd0376108403480230c4a4ccc48b845b0b0a022a463c1bb037a086403a80229173141c2d885c309aa220c61f866d182a496c01c88c6910722e4441490598ee4862441c507110634144828063120f2f7c07d8caa920b170c2dc81bd0372035c17084fa917319b460a85071106341445c81bd037201bc17c80d69107220c3368c150a0e0ec41cf82ed056e22e62e181b70b6206f405e80b7008a1352441c66d182a141c2e181bb0b6206f402188b91105231e0728bde917322e428385c30b7213f43368c15008606dc0de88c71a0a0aa405b48c780c603f45ef48b980d201bc5ef80e5187d220e8ee84d524b519b633680f117bd19b606f8c3f0a0e170c2d8809d09b616e4031866d00620b8416e8d6519d213ec45c8d31118e19c42358882920306ec0de91d4918f09c46ad48b980d200fc5fe847b0c4a10fa353c5f303c519b60de81b900c6035a175c801081107d60fa809f05d6300407680db178e018c61742eb81f203cc0738bab00c62fba0fac09f192e2fdc06e80ef184a018c5dd409f83ea1a9c24b80310d4e07d44b6839f07620bac15a822f122e08c410b8aa10cda1ac431c842304d6027c45c897485d700c435381f512da027c0dd83a7037a0bac10b865b007a09ac11d80230846458446388b9917203cc50a48c792a20bd448342eb813e0bac07980310d4e07d44b68c9d013e1a9c0fa803112da19b4175890107620e9c06e88c6920312ac6488c9d11f700dc3268d59260d231e61288dd09de13ac174825f12250bae5fb809f03720f0417588dd118d0bae01886a703ea25b41d883a712020bac17484eb11f5240601886a703ea25b41d883a709de13a417388fb84be22e2463c0e717dd22e66038c1108c2302a336c031073e0ec4353866d007a0ad435d466d837606f4336889d8c461894011466d80621a9c1d881bb073e06f45fd80230c6219b41358cea8cdb2ac40de81bb17f6008c21180310d4e07d44b6809f073e0e9c33692ff1172096c128840f118e22746318293199632fc230840512a1231e463890491730ec40db83a705d2237448488b911f6029c48d466d956206f40dd8bfb0046108c01886a703ea027c2e183b1073e16e41d382b504a2303c48c890112da19b2607cc0f09de037461d4c0f8846170c1d885b9074e240248cc42307620e9c60b82e911ba24246078918982f108c2778975181f118406e8c34956306f40dd8bfb004618c421180310d4e07d44b683b1073e06e46038c0b0d720ad41358c1108c22ac25fdc03107620e7c10b863319d525b632c803f091a25b250ac9131939240617488dd0a0907d635381f504322ff45fd8c0f0062305c34f85c30b62135c04f83b103760e7c0de825b04a20ad484189010046188c35c49018216345c1cf81b7075a00ec633832f12020c5c0518a1497f7027c07b8bfa9ab346a42174c0388ca11ac6934bfb8d4e07d410c8bfd180e06e412f825b04a230446018bfb08d635640438ab09ab300dc320846b037606dc0de80230846302c33491c310a246bc8e9843104524834296831102922fc260bc6a703ea08645fe809f037606dc908825b04a235647c28bfb1822305c6038c03006e190c235930d10a246bc8e9843104524834296831117e200ec0a44f85813e1a9c0fa821917fa484412d825101ee35666078d2b1aae353c68b810b1f0a118469d906b0e523562908c6a704be07d2841cc0f0526042a44ec89d180d231e2038405193107d646381f52106027c8de80f71815318e2e185b90b6216fc60582931989231e841809f01ee231a5fec1bb037a108401f8022918f420c04f80eb17dd07d61cf83b103ea0ad484186a7013e00c407b88c692a7117c69648c7888a170c2dc8bfd17f6231c90d89531822124c60d84fa92a71194475ceb7262d231e4638c070cb200fc248843e918f19dc22f9063182e4cf496d8c10913b0a4c66041f58d4e170c0dd85b9037a085c01e8023084613f484181bd037647742e185b109ae085c353803d004607d404f80f7180e2ff422f867700c206f40dc80d70582497a0fac4230d4e0e7c0db83a70372302c69384b1118e23ac65081c103e207d4631889d12a6069c20651d5842e00f401151bd87620e9c0de81b901ae13e41745083981e027c0798ca499d7) (ReplayFast.packedGroup 6 0x2fbe1d3875097bf001c3ca809e975703f469d4a5b8cee497a484c0310d86014411e88df01fa03e465248df800e170c2dc87ad0cf22306282885d87620e9c17488dc8f2b193c34f86b501661ada361c05125f200c223fc64d269111e633e864f08fe1a62193c67d25ed05763dc879502b9014603c803103ea014422e8df111820c9c234846f116e2174693432780a207d4018845d1be22304696846308f234fa028c051064e340223cc0fd01c61b0c6a7432781f2329a028c1f500f200c40db81bd11be108c4848051004a00b40158029118e25d419380bf14b60acc00140519212237c5d581f511be2424028842308f2231c0228d2b19ea217607184eb186511e60fa88df1212014442e8031037606f45ef91dd14b6042c6ab8cfd19c2190c23c4bdfa37a33d40718c3294b719648a8485d806225d4003925a80a3242446f81f500620144003806f1172296a028c90911be2eac02886411212237c0fa807910ba33f44a9804304f1254e45c803090bb46f40718c2b10ba11e602a886280a3242446f842303ea231c020847901c6014463384eb183d11e667e84eb185e038464b40519756108c46380430d1601d43208031036e038c42e89530cca214442a92ab235e474c952847917be01fc05e8051051e13ac3fe810a975713e42748a5b99fa286e0718c3892a74c3442e405180a2308461c485d8b8616e42d885bf10ba3102484c8df03ea242450d804512a511e623c81270451254e01881b701fa039467a8c2f09f23424332929d10a246bc8e98a5b12a602f255ec0e5237a30ba50dc90903ea286c01881b7037a03f405b89532352296a50dc8df0846231c0fa8079006206dc0de8a13817e0acc13c490991be108c0fa807900620094016802b0052231c19384771be10c9e6608c5f0cb60acc11d832704f9237e0fa8079006206e448488df14260094016802b0052286c2838bab09a22af25d5c1b7037a02fc1598cc118a619642a68442943701e401881b7037a25d405f82b30006286c6604a1380f200c40db81bd175603f405c88b9016e2f7c14782b31016284c0014bdf8956239c4ba4abd893a2af25d5c031000e2fbc5d584ab17be46bc47380fd12e92fbe0218007051e2f7c8e987fd01f232425efcbdf101e03e49928ca097bf06f40dc805700aa014466e8c3505ca035a5d5c1b70179237e46f8cf894b712ac26584d119fa483c67a495380620a3c15987fd1975237e02b8031036e06f44a98031036e06f446f80b9117202dc25584d119fa0a3c1598cf5241e32ec4058a138eea1ff246fc669036e010c65d8a13008a33d446f866925a524260fa8031121233e4684805714b62ac62e185b9117213ea52dc8df21b5284e05e828f1429242601881b701fa242402b86691426355c26588b9017a0094021828f19a228563fe921f0899284e3348031036e284c4ba925b017a00940228043051e330432193f6942719a402b926d2619242601881b71a8e34ec26588b9121202f401280431a4e0a3c661930d23ae1ff24bac4cb09a234aa4a9c025005a00ac67a8cbb09a2241615980be91cf1904217483f8cee20fa23ac475023d2306680846f19e9227644e8d4e916723044738209116523060f981ff118122e6265925a913b254c69f47c38eb62e52336c1bb037a22722c2c0631f3d0b762e185b92426027a018c66d0b0a354c48288b91a86015c3e18d310062333c01b866d08ba0b7403f817f036e06e48fd8caa85bb19b42c28d53092a356c45c8d430cd2015c3e182dd1a6122e6336858508fa354a16ec9750f0100c633685851aa612546ad88b9007a2f7c0038043006230543e18d3101b20b7461f48b98cda16146a988b9120b125c5ef48b9917224124bad21d1235241633685851aa606dc0de8c150a2202e23e1c5851aa61224336c5851aa619b400387c31a62296c4828c3f00de018c0358d4317be32242348d5b2626194c3c892d7182a4ccc6368d6712ea009c296810d0306333c095c64b063a04aa4bac79126260ec41cf83ad04ca09a415d8333211d24163e18d310b0a354c4848a1518291f0e0dc8a130cda001c00b83a7075a24145ef846f08c6356c6a1867d118e01cc4ba826f244e34741ac8d670e461a646b586210f8525d6336806f187e038c68249058cda001c0318069187e350c2308d5b04d60ec41cf81b7037a285460a80b704e20ada336c66d1ab6241460a803112ea34c416e8c3f142b036c65542dd8b0a354c0de81b909d6035c6a182dd0cd211846748061142925d64ba8bdf120a00c41368d1d0cda356c95a872f1acd25d63368d5b037a06ec210897500460864674866b120a00c42c28d5300aa2ac461f84eb1a8611a450a4ab1920a036460a47bb8f76483250ac1bd037228524bac1bd0cda356c01f8bdf120a00c460a81b912ea350c334846900ae036461f8a1581ae0b0416e844d23a233a24bac03f17be241460a85851aa613ac06c8c3e9227197455149058cda356c2c28d5303722424698890500722f7c2378a12920b19b46ad85851aa6244c6a184e91aca199421189091a6219040dd81b7037a02dc463802309d60a3c6748217187e333c02c82cd006e241248cd16d2431244e3368d5b0372244c5094909808a2422489c5851aa611a42308bdf1a6200e4484c4c924b5241e1d8839f036e06f405c80bd00860ada336c9070cda))))) (q (q (q (ReplayFast.packedGroup 6 0x47f40f0410783c64d4408348b78be2054c0f0489d87e64d5a441c60707fa1d3a42ec3ab073608b415b485787a64dec198484d8bb6072226dc4a10a26136a3d6c5130c291b7636e85008f2b028c0e446dda4d601bc27d46c387fa4b8219ec33d059d19ce02182b30475199e25085c5098a1402266c4bf099a1712089c1130db9170e8d791d3198d121e91b85fd090e194c9158f470bc6147c28145b9806e1934218458580ca04440cd817889bb15c438b44558cae4bc21b1c31d04510c9e03090da85cb131c32c8aa285bb215c12241bd8a221bf20ddc06b02f9047e1c4827480a319343d6400380a2108c001836300d21214463866d122e240434c80bf811606b413b400380a2108c0018031036e07d405f845d08fa120c23b8bd717b62f3c320811f118e0094020804317662efc22a8be70cae06ec428930d0d262f8c333869f24821b645f541bba35e474c907847909560a3c05e411f88ee2f3c2418bdb0c822f1c22e8bc30cd6137c94e8baf109e45ac27c806f178619ac22e8bc7037606e45f18863058a01741218453176e0cec0be40bf817e000c0fa80311be22f1c028832717b622dc5dd84eb01ce2eba05fc00318a901460018031037202fc028811f03ea37c44e28a3e823f014405f803103720d8c08f81bd013e37c416e83c1192e0b7404f803111060b9216ecc031a76118469541bd8b0a047e1b1811e80a30144001803117b60d8c3ca805100062f6c05f80310b8616e491881b9013e37c444e8c18817f01442e185b908ba02fc248849706c60b746808d3f037a339427e85c30b7219cc27d41bd89ba06f40dc806124fa30ec5ef80d689bb019c0318ce524fa30ea1b1c0070072027a16ec363006206dc0de885d05b90d8e16e845d0b8616e41b1923105cb06dc0de80b9095602dc14785c30b7216c42df81b905ca19043d68cc5021619a48e1884f09ba49ac7418bf509f50b962e185b90372349c66086690c861a4c42786c31d0649ac66c82e509f51f3e0308a5a8f5b00dc3e74363997633d401b8362839b018442640bf80a2000c01881b7037a07d45e98bdb039a127405f804509a2284a0e6c669000607d422e8489039a2f3a22ad281063a4cc20e6c6410062132c0db88b9017a010c1478bbf263a11e205fcbdb17a619a410c845d006206ec0db81bd093a108432c804509a2008c22180bf009e153414782b317662efc0198a1480a3000c22a849b091e2f3c5e98bc7092a1174018864f039a2f0c028869f0f5a09a45df80371d061ee4402847915564bca3d6c0310d3e126c0fa864f04ea0acc35b41cd8006115424d848f179e12540fa845d0062193c2e185b904a609743d681cd09f61b6434f924117962f1c1cf83a7081e10144b041cd97962efc01b864d076a170c0dd839f0b720eb42df833117ce1e4c3e0880908624a0429681cd17651eb612e849b00062fac3938bca88ab00c4327939b0062306c0fa803108aa001c55846c39a5603ac61944dd821603ac6144479806e193490c4455800600c422a809f1be211e401c88df00a111e6018864f1a6911562e185b9178e23042e185b900c61412028cbd317ae2f8c5e78bc308be418a001c03100a2000c22e8c1b0d861eb44f2417b990a061c652400388f2000c08fc95303e9000e0bd8003175611e421188c7023e46f426e817a823f0144018867d0c9e115434c400380a2000c0138029023e32e43c88bf0823f00c402884790006047c015817b120a03f40854905806211e4441c1b7037a217615980b6823f00ac01681b7037a047c65c8cc109962412001c479006207d445c8c6f03ea11140bd803100a2193c2dc869f0d6a1adc25584cb0566000c37e867301fa338444189748ce706f40dc82e500da035a26ec0fd1435000e03c80fd00050b1e00b924a82f700c4163817a86c700c40db81bd017202dc255828f056632ec32687ce858f1eb467e803108f20d8c67c84dd00a20b1c33d885d122d0b1e0fa8051091e33d401687ad006211e41b18cf909ba170c2dc82c70ce613ec00a80170062193c34f86390db21ad435b8d0b09560a3c159864919761f3e21791a9243119ce0fa87ad006211e41b18cf909ba33f467c80570b8616e40dc80e5185e49ac27d82c105ca296c66942c78f5a0d8c2e185b909f60d8c67c8057006211e426e87ad19fa217416381f50372039461782e524d50b1e6878673037606e4669883b18f60b1c2ac858b089e05cc40b833b0f9e456a42ecd0f01ca30bc036806b19a620ec63d47ad806211e43cac8b903e905ee23c836319f213740bd411f8916047a26ec45d08c6119c26e436386c601bc61784790062036460080e5117233f21b1c42308f2231c028867d006206ec0de80230f2a334c1d383ad23de48fc2418d0f06c631ec1a3893c8f2b193c4ed447980a200c4003809f008a1eb467a879508c611b467c847919f91e56003809f00821eb462c80431976011467a802500a21e5467c885d04ba33c44848053247e31ea42ec7ad0f2a33e40038051006211e455e8cfc8f2b001c04f80410f5a31640218cbb008a33d4012803100a2015c4848cf104ba1e5442e4bdf8582296a42eccd31a1221744268c2e921311fc0c892a70f811eb601880510d8624245ef85c30b7213ec33f87ac97bf0144003809f0f2a00c2484c909006201445ef800710ba038c6154bfb8b72) (ReplayFast.packedGroup 6 0xfa40f046a787d21a9a909c3cd23b70de42084ccd826a0f3466651d58caa194419a46278c5e189c38c51bf8c4e1ada0b6c16d02d2008a620c73d188104d609a8d6a9d1b178c8ed4d5987e24582352c0970d4904d61c181349aaf355c6ac80d901ca3a328bbcc2f011533e628f85570b0637c2167d1650faa0774167814d047a0d62608c7b117bf1e740ca46e58dca04748c345018a0213fc253938a826b336409a4b4b865e197c1994135826a2d92568c3f506b521ee25480ba8b170f2414f887b0e850cf61838c10826b47541ea93bf174647541ea926f152a47541ea813517be2bfc4fc8cf915a20cf42084135a3aa0f549df91d507aa49bc54a813519f247541ea8ad115fe10445d1833da4de2a641f58b4b01920a0c17881b302fe1ccc1e48b4702a20cf47638f8f00d649ac8df81ce826b10544fc8cf923aa0f54937813526a6074c8429177278632e41d1832f0cbe08cc13180bb035e004400c817d0ae6162c37a8519258613fa5efcbdf07464f0a60bc27704fe019c8e04b4b987e305c5a547d98d821f62908c2ed0829330e661829ea4170dac204520980d605ca903c04524f51fc63f88a94a3ab47546b551fd895e2eca8ebc4a10bc61352600c3c9154621ec60051d5a3ae47528eec6870e29475e1f793b2a3ab0f349df8aff19f22b4c5d151d187c20f9c5a54d1d8c0a05922f4c3e522ca1f540f182d50bd234728e1c7050a3a055c2b04ba5980e1e848b28c1f17391fc61e4873307ca03241418c070f421fc45a34ad395a22a6454a8a53180e1e848b28c3f17490cf63d787b30ed61f5c19e4ad195a21d545694d278f56349a54cc3e507ce2a628dec0f11b1d46a6303918aa2ff20a429a47538cf21d4a8b9c70522df147445cc5f1117145a614282f9056d45463c58108a1b74d7c0cc505b8baa416a847d26b000e49720b1c163259d420e2ea83bf20b704940e3501387064e7a7f0c125230d0086007802102853eb634286d09f3f0e8c2084f9581460712725c3cb0f29342672587b099f3342467c83f11ad53e161e5917e99f347e467c4f478bfe4eba78fc4611c55395e18383589c971e740cb4d099a1235ae66c8b64985f01946174d2790fe1d0a684cd271a11359e3028d65a40601ac8b3413987a604e405781ce9ab73fe476282cd202535666c68e5701e23bca2d4c5a90b5a141211cc3d30471355e6c68d7701be382a3a9c67b0ea5354e905926b0575351e2fe84fa9a8700e40454239847219441984d3f8cf61c5269dc00901ad34d629585c49a631b048cd430986120eda696cd9b0e82365a66ec605240633748b34d2799b20bfc5b24d1d8d821d42687c06502f1342e34092c30e2933e666c8b67070633e2684c3d30825341637f87489a0301ac90548578472215a67ec2ff22c133e666c939f16cd33d60a8834a985317946144ceb8be64812674cce902f1210e30383fd108533a61848111065d33962fe807499c31bfc360874899bb057c1a44cd98ec62e8a669c0a322ad0af61d282bc99a30efc3ca4ccf834a480a665c45309fd31b610e8c6c98cf12d487047f1836645943ea8c670fe130fe2f98c3e848f058c1234c7798ee2bfa631c0b518c533161fe80c3255d1de63bc87b28693034c93c42c9872a0b241a440d187ca078a065c0d10195307e06483e5183d330e3e987a69983030c3614cb9a4d6001c38d4cab8c0e059264ec6030ea1325e37a833299131f543d04c85825e04e401144358bc610d263dc69f056d31de0648a949087210c03692ae85170eac1ce83b10515032e065802298df480c8c6817898db0c240114c67859e0d140ee4c638bce075a610c70f1841317e8aa8c5f03a90a2e8ca828b076d317e02080ba98b307548aa80410e3531569048e6f201a037c7624c5381e239ba620c30b076d30fe06481e29877188430e87189807300c19b4c39808a110a61ac6df0c7130ce301874c985f018c3614435886a1352146c097051930ae30383fd0ea530a609e81d68d9b1b3431c4c218e1618e24e2c5e5138930063568c00983f17c40f14c1b8a22481a60cc0c322cd305e0648c1582a20772608c3f5076d296e1ea8a5a981f055c2f881e0981716ec26a4c078bb64f72601c3ab05793006052829e97fb0f548aa4bf5845a09fa082c3e50209284e4f28a12864f119419346458cd621a2017c02f0c892fc623290da91bf19a48e144df88d6137a325c4a111bd0d8e32583629237015c48d4be7840e4fa20efc5f103bd2f7e1ea938e97a70f0c9bf4bcf804e3e525e3c3d327192f0e02a92cc869b045c1a6456f808a15ba0dac05925b9043e0da810e8daf1cdc36b49db878e276a48bc5f7122d21361e5884c89b7177c26d4bb3806e4bca5d5c0611c95242e039890a957b193c8b44ab1806a4a020cec19d27692aae03292e695470f249d34a5b8bca4dd251fc57520b5286e0248fac939b01cc78f467387de47c20e9c3d103a50c8e32d867282270c8c089407580ea273250ac04b211d284e30380c111060594340871893cb0fbc9ef49db8bb24fb2403c5d9100e4fb24e2d15503aa024409849758ba604941e581c692a7092493b493d8bf23f8248bc4a10a261402482c3bd05ea1022480c5d527b91e562ec879481ab0fe406a81ee8aef1a1c2bb845a91bf45bc26b48c787ae4e5a460c3e306de05440ee87b30f621f5c3f491729173)) (q (ReplayFast.packedGroup 6 0x4540a1537d842e4df2614c5b70b8213ea55dc3cb15751b8e1ea8c2886170c2c371433d83720cf29bfcc8522a94df610d82b6a663011405c52bd901a10ec3b8865d06691af632b92bd0d794bd63299332980704940ca404b8096300a517c703145d48566bc8e0501ee385a6bbcd7b1c7212d47104c5398a64bd490a80f501fe35da629d33118a52b8e3108ae2a6f7203419a4a01814628029bac30707ee0d6247ec61d11f94db601f843ea6d3496c07180eb1bb51bc637983308dc71bc437140098012001c06b45478a8e4db29b2c60318560ff42da92028b9317342e785c91499319e63390f6a6bf0f4c9be46598cb210ea61cc65918714d5e07180dd1ae54d46483809ea69304ec0f0525b9d8a496c8065347814a02845034ed98e760c1c76c533d8336480a601c3d3008a01246015331a66239dc0778ddaa66303dc07e8d72a6470eac1ce833698a740346298dd2a63b116c314852a942f028c50b53178c52187437a531588b613ea988c6710a852e362e685cb0b922e32985c5bb0a09325e19986d916972d2c64b41e58be2055c0f2530787ca22da981c6eb17bd4be60a98c11116d045e08b92668c0f054c68442e187a24e8209acd6b0c0e04d41e8930f05c14bde1b78196a5970fc463146079ad6181c1708c7787e24f42303c607236e0b82484c65f0ded181e3038909071235aa484c13505c248246b546e1805a2422303cd6b0dc2181c09a83d125ee09bc1c1926518ee04d4767872b1daa4b2c35f52f785c204d4904c3d1277d1b866b582e10c0e180c8fb8135036e1cec1e883f105fe47fc17183b70dc210445d3c37d07060c3a163cba7058e18e269dc0631a76022a0ddd1f703752b3e8fb92088c0f04d430392671ad5294e0578133039d181e6b582e1026a0f449378383022f220c1e8926f07fa181c901835522ea03040db873b022e0edc17f82e2826b04d45678a52a5eb48546bd80f31c154bce97980f501f635e2979ce9701da385a567cacf152e0b82978c6ed025236da912ce6f1ba6036476251f78032004c06b4c35a31630d42e242c7858e007406b4ba38c0613a48ff4aff84ee09d40448698822f045c57f4acf959e35aa5b2c3870466021413a4a5396ca08245294aff8dc20c3a567d1f705c20fc49e18b2917462b3c8fb81350712105417e82ed078a1ccc1708a53244a2bfc0d880c10c0e45d414186c102ca030c9a38b46a4db0f8c93651f7a3ee04d2973c38908214b4e1e185d526c91a961c4939e8163179c09980b082c305843524c6387064eca61fc3d718c51efe1f787be83a30f9c61f40b18162074243cc87925a54b8e2f29268a5c3487c6a141638692058c01152298d0e48a296ecceb0f621fa43818cf4a4cf0f449334cf5860a0d9c67a52db892e4ce2969c3c50e85305e30e865b182d4b461b38320a59b002400c8146a5770fac1be8410a343468434f9188a5631b3c3da40b3845e02ca925c4ef0ea147e62779174a34b01b49354cd9856a1a7c32d86b497bf0f0c9259280974f006c00a80d6826b04d46b54b49879e277a16bc367069504d609a8a9705ad2cae1f88bde95330f849b44a97879e0bfc9874885a34a2f4a20bc041028102ce05982b4826b04d420b47b585f209241f9919e8e93120404542c98032002c05c414b803202e209ac13526de0b5a09accd905ae04d48fc8ba6826b2bfc09a814b059104d609a875516550b265298a9903620f0c3aa8b67152e0f3c17f85f3187e1ebc3d887b50fd22214164938316910b2639a830506d21c0c3b582c90e91336666c8416a55f085c10c8276a4f313bc0f3524b8252492a8e8c3cf05fe4e0a8cbc0390171462630e86d099c30fbc8cb42d3847a0b4a66cc2d719830bfc1f78bdf879e104a170d1f91745048606082e122e9043e090810e974b0fb49d44ad382521bac1904aad8cfa18e250fc37108110b5e16b8ba28fe30fa42f982fd07da09241be87f10f6a2214207839b073a0d6c67082e885af0b5c52947f186fa0bf41f485f30d4e0784061814d155a227216bcacf19b20b5c50f91f9236e2bfc17887f0952b02f47454a1f85ae2a5450f4ab385d20e04556c3ab12a52a565b2837d0e222a544e38afe952b2e9454a4a1f85ae2b4c57f841706fa271a482cbdf0f491a96186895285af0b5c6b5439187b62412171c2e30d490b5e5d18a1f14a62b3c16b89c7180e1e943f0879d0f421f541e48aff05e20a0c1c886e923f2181c06081650d8227e41b98123064206541c7814d19820b5250fcacf026a2ca450282d7082a0bb45a38305143e03048ba86c10186294c6038aff0f420a0c1f093aa943f2bfc8e8828314a60f2439981b10f52301a4e3c2fd08290b5e1c88a0506ca0e241be8a5305ae0f240508c070f4e1e943e987e115fe27e4178828302460a7c5a3874123110e4609a8b2885af04d450f8ab3155a271c1e1927902460c14374924a85a70b5c1c882d2a54f195415c42cf87ca0b3a93cc5db24f14a061e185d50252071a93ccbd3180e271a93bc03b0281303e1f18c0ea4eb187437b526d82ae17c41a5939503c1497e32886f6a4974694190487d90fa1dec5e94d278bb60f2c693884c999b006c00680b8826b04d4666924aa4b703946e9524ba36e105a666c383199949063988e78a4633a5c70b80d91e011b3636486cca457001c0a1521f8022001c05d521b8be6) (ReplayFast.packedGroup 6 0x339c68d8c87067e0ebc1d4835907660b9a3f2c26b04a2339c1338d1b05ee117413183b307520ebc2da8d6306b60d043f2895105cf0b9c429cd031a360e841d4885292a31f94135825119ce099c68d82f708ba16d46b18341075e0ea41ad82631a060ecc1d084f905d2214e2068ca908062b7a3f2c26304d6340c1288ce70fbb0b143ee42f784ce098c128826b07520ebc3f2916b05ee346c6738d0310a6321c4a88d4120d612146b1835b15c24da24a8c2f704d61f941288e8319cd214e02e8803067e47ac6a082410fbb500c6af42f78fca48748b5826704c6094450c82f70fba4a84335885318fe308c4a88c8f0682456c1218c83058a13e46454951a0d6423464148538cd64d0c9568d2520d6423468a47dd84a20bdc3f2921d18f21f74a088cdf00be11323eec2f704a216dc1d4848527de3252225c71519dd0bde128826304ce1f9450c8d6910a246bc17b86630cd6112ca0842f784a2098c13387e5143245ac39e873b05ee1f7495086a10676214c4a886870afa1c724a8d21d22d647ac350833b0e7a1cec2ba871d0d0242346a448538fca45ac8f5826710a630c469084f91d063452429c7e522d647ac90e9251189235b427c908d1a991f7617b82510fca48743ee844d19bd1f76128826719ae41aca05444b875e0ea4128826720d60d6c211873f0e7a085ca09863919b6197c6768ab118ae15cc2c242f798b641ac62d800104a2098c13387e5143235a442891af22d60bdc0308c3708961f741628d490d02504c69484ef11ce338c2558edf250e351460682b325451f760308cf707420ea4121833b081a34f420189cb031e31942ba858488970ecc39e83a90e760b0417482430d020cec2ba871c85ef09441338cf718b6000413187e5143235a442987dd10a246bc90e803d07660ea410b8cdf00b630b422582c105d21a04a098cdb11ce12ac69e840305ee03cc14792a317fd112e5768cdf19ee0e841d4840d1a7a100c4a8805b185a0194a0391f7089605d2a03c05b185a1cf439d817102d20d24315871295db337c67b83a10752103469e8403281a27844a8c3a901120f044a88cdc93972bb404489ca98b709441338c5b280d30de9508061186d501e67b9407281550360c78c570b0a112e2ac844aa80f01843948d4c9a7b328c0308c9499ef34540308cd699c7338c0308d3c98b7094413382630fca28648b58c5b281a4a8462487291861316e1d783a904a2099c1ad8872943345ac50c8cd490e712142b981a310e5286667982a518fa1cec3948d1120d615d467d8a190e2d1f96133826304d62014a038d0319e61cbc686865f0e52344495a8cf70fca190429684310a9e00d462d5407909e099c131825104d60ea41d78d691a36339ca038d4100c2505437f883b068249441ad8c870f9a068c40a886d0ab216146358d1b07420ea42068ca90806063c4ec541584d60944133884f1ad2501c6a094150f9e339aa0ac26b1ac6501c6a0825119ce1cf439d82c51abe4a1419d9198a8271cfc39e82170842198431c540784d6501c8358d62a80f09ac128826304ce108c68d873f0e7a0ea41d782170dfe0d6c57086390cbe1c8c6b05403858613e461e4ae199ce0d041d983a90d060ba46af82c5090a2b826b4c73f0b820ed42db85af042e500c2118d690cc248a4a034d699ad2335c689866b253935a6211873f0b821cf41da85b70b5e085c6b492290c721a0ca0987291a71504e98687291ad935a632d865f1ad219aca07c72f19d935a6434872f1ad1500ea01940f0e62345466b8d130c82237c68c84ef24fa30c2a08c6690cd6337aa07c73f0e7a085c21086610c721a04a03540d99ae502e3948ceea80f501c69292b528131c8469154078e5e4ad43948d6ea807500c68a8d49261a1cbc69492b51a95500ea0187311a41500e334930d0d2618fca01906319b5500e8319402a80b347c4b68d18a8074ad46764d2f9a8234bc2318bdca80319dc0da916d08f14ffe14a9218a7fb1eac72553fb8c2615b29fcc3d1039d4fde33c868504f14fd602f855b08a10b7633582dca7e70494482905aa7e308243ca53efa4060f029f6c5fb27d30fbc90153d582a248141b38c10a3b312848ec52218c9a4882974c18925d14aa6016866925524a729e0c3ad074e0d629ddc061058a47ac3e2c7c505ed4ed6031808a90db19dc436466f8cde212a9d9c399073616d403a8358a75f1d046fb4ac995921ab45c553ab8a1a142c5b85221a44210ca915c01324554e9e1e79378a7430e942075257879a4e3c20850bf97a64bb445b45658e021592704ce0908de11a485f51c38be2470a7cac5d91f29315692b8c5495770efc55d527383f649ca0f2c3e303c905861c0816086c700cc1b14be787862f9a1d8c3b100061aa41cf82baa73f00ac085532f806e4cba9cbc5fd27a9201e1e38806990b01cc9e04c6d87aa3214636833690af194442b53698ae64892198c3310aaa0cba55dc3c715754d5e2a58332a4e70f7c45b407180e249ca068c0c901a14c2e6ab80e301ba03ac6bd4d7181fa03dc6b8525b8b664c2a912c07308b53b360088007016d1a2e34586389ca748949ab8d8701de394a61cc4d11871383692d93691b0e03f47664e09a186118c866404b809610f2703ce0d1c0e1184704537ba6f6155a9cac61d08b54e3e1d183990661006600c800b01754e3625a8e76a717))) (q (q (ReplayFast.packedGroup 6 0x1c9c2018d3885d30aac152802705ce085c5ee82650caa1a345ea8785178a19dc0308bc907660ea439d83af0cf619e41ad8bed05d22f949288341058a1f3449d881526891e1639e873b0e4e100c5f6471f8cee018439e873b0e2647cc38a468d8e7e1cf42118aac8cc7010c154871a8cc304440cf81788a87108c914444b8cc21cf422542ab8e620a9601382e7179a335c1558d132826198c68a82a50cfa349413e94130d06348433e8d1b0a86213c8b58bc318620e841d789cb08ee3ab4275854b1a320ccc50a80f105523012227c721089d150ea09867d1a361a342a146638556344ca0986631a3619ec34a8d251d5a152c38f8d228cc70aac68982e7179a335c02a84690f0a150ea0986630d2618fc227cd23076b152c98b42ab99ae0aac68a83b51a3619041738bcd08c619dc02a924c876b0b9c5e682ab1a2a118c66b826519e6113c33c83b4889f33cc66b82f7076b418c69042f78e7e1cec36882c10f9d0aae39f873d042e108c1558d1b0caa2ab2155ccd7004e0b9c5e682a51a4a19d4211846f05561a0c690929d109e45ac5e18c31193603ec2758d1885571cfc39e82170c7208d415542a58e7a1cec2be86870e25009e173873d07521cec1d7835905ee09941528bcd19ae346c63f866b004e34942a183b51a264a7422791dd1a29113e3358055109e21548b5921d254a456c22781550e390ed61738bcd04ca346c2a180550e7e17041da85b70b5e085c2108661245234543c282e7179a099468d85430e7a1f9469187cb045a24223f2c66b10251f2e50a83a1075e31a42a58c968a8711bc2348d131a2a1a1ca09402785ce0a945e68cd700aa31fc17b82651a360e841d792ad0f9a4a94013854308ba11bc2348d131a2a272c50a93571d59150e3908d2318d23174014905285571cf439089091a45009e17b8265054a346c66b8c7f255a1f1c8d782e7179a0aac1548d1f180a009c68985430d1b1174756854b2811150e31e8cd718fe4ab48b5884f0cd61a4a013c0270c7a2192152c7270549112e2a586f4854b0bdc13283af07520d64173873d0e76112c15291dd17d90a9639e873b054a477467742a580aa150c3438d63191e0a940c587cd254a1c7469c868d08ba3ab42a58ab08e3b11bc83c454388461cfc39e873b042e18e432f871d0a862ac238ec73d0e76358c2a1c5710e39112e17b8265075e0ea41ac82e70e7a1cec2a19413089624fc41d8d2f0e3a50442ac87cb08d211bc69447cb85ce1f945ea444b9f5e1cf439d844b0e2a2fb2225c7ef0f96112a3f7c73d0e761c5464747cb867e062c3e58803054a35023e5c73d0e761f2c3e6928f254a4acc03f8559005a1c7469c444b8e7a1cec225454385ce3ebc17b8265075e0ea41ac873b0cc6150c6738bc518f2337c67784690fde1e0490e9319089d1fbe0c58469179e01fc5ff80290552315c634940e8a870b9c7d782f704ca150c3408d6317da323c6a68469054a062c3e692a50d1b2f3c03f872f183a00a46b782a918d231ca2a1c2e71f5e0bdc13283af07520d6439d868d0a860cfc5dc8c870e2e320c234861d0cc61cf42ac844f101e46bc3978c8d0dea152c2968c810c824bea2a1c66304ca0b9c35087cb0f9a4a3c952881510a615643f78d4119062f542a1818b18ca4acc22e846f068634a23f7c2e7089e11743f28469190e34bc2a18ead0a9a31aa3f2c45d05ce2f745dc84610a862f445da83438a9a3ab217bc3af07520d6417383b30b6e1cec2de827d05ee1f9433186790cfa0ba42bf83431a4a33bc6888c8f1ada0cfc1628ae90eaa2baa1a1cfaf07520ebc1ac87ef06860ecc1d482e90e7633ec66f8d4906820b1449d434387660ea4174894318f20d0c2ad8b4492871cec92883410f9a20549fa8c8b12760b1463e493b95ca1c0457547ef87660ea417483af06b233cc66b8c7f1a2a34841a3855b14311f9610b83af07520d64173827d0caa0bdc39f873d282618e42db85bd084615fc1d783a906b21fbc3f2883b127624fe5f68d4d08c634e249dc73b127e0d041a38c7e90772f1466f846319b51fbe21183af07520d641d0845d0fde103c41d8cd518f233bc2028343127520ee2db85bd084615fc39d883b068224fe4a78701128520ee647833f128d1fbe66b8c7f1a2a20ec69247e58b6e16f4211857f075e0ea41ac873b127e25c44bd87071a4a33bc19f8c8e85ef1cf439d8d3e85cf0944131826705ee0b9c3f2895108ba00f41d083af20d62b7c3308ead256a1534199823b0fde286c68a47efa0d62b7c2a692b528220ebc1d4835908ba0ecc1d0873b08ca1c5c2ac8ae1280a346435487ee95c31cbc6768c710a86323256fd411075e0ea41ac8adf08c2320466d8d130e7a1cec39787150e2e34dc30e85590dea150c2a78c6095bf50441d783a906b21cf439d8d1519be320c42985590a86319439787151a9618742a786f495631cbc6b74a1b8e5e352a50cc2c515c9272e3308a1a92a3099c17387310e4a34923f2c7e505ed214e39d87168fdf154415d42e785ee0b9c3f2c03d08ba473a3eec73d0e76100e2ba871285cf09ac1288ce705ce350413182671a360ea41d78359190e200c19f87cb0fde340c68d873d07420ea42068ca908064ba459b83110dd224246b042e784c609ac681825119ce099c3f287dd19ce346c643833f075e0ea41ac83b305ce13e4174885285cf) (ReplayFast.packedGroup 6 0x4043c581c8977307cc7254b838bda4d243074b378e323b64389400f801e417a576c00f18d905b6007816c82c7003c0b14247801e091a366c00f0d991406007850095d3003c66e4349801e0d22065c00f01950a2e007828a95bf003c61049c5801e2712463c00f118d04c600781309353003c92a4639801e18e2011c00f0045269623691fc8cdf106c337498d8cd60154015898d0d4226941b7807e934b190c8d18782931b0154321802b0f8e1f348e992a504520dcc03f42af855e1c6a4c1c1a50912244c8f284c5097215aa4b0c1cd0f0124be2a691e6921f00fc21e48fb8056014c03f419b8222066c01d85c291e72cb455786ad1639075e045803b03ad234e33493049167009c5e0829517c116c62d88d54915300ec032819b0115219630e871290a72e0c9c38b188f0b04548c6839922a9071609281c48397003c15d82b701224712053c3cb014e072a1cec3ab073a0cba2dbc5b71f1e37540c18f368b6f3c9c6d481811b81108e0059298804320ac410400f8042219400784230bee1e14429800f17de16da41dc5f90e991e1630989b68e3f0fdc3a846358ab6402a318c3ed05f6467a315d00520aa0b3476b4021804204d4007919b0f09071e08e81c68c470f1c82d460d87d222da2d8c02702160a5467f44d587662ba2210c46508e2387a010c00f2402214a00ec3a10825005e25884af1cf5003e210800f10a62b7c00b400f90a617e447d84d5001e00744d485dd0bbe02e4469862b0042260c4c688a90146049472f44d5802e214c30688fb0bf2135431588d3040622a226ac8fb09aa234c47981f11151135628385b10b6e177426a871f0bf223ec31a88b307e21f7c3a7883b079e234c4d2890f130626349b3892e8b6316c497744d58c62188c35486b50bbe135400185b68c1b04d4306801790a6005c47d842090cb258409a483b8b124d4c964442585fe2fd200bc017084304d43b089a4802f214c367801709de184c4d485b710ca20ec61240178bf2234c31886230846003c212842109fa005c4d485df24ba260c35a8aeb040618ac4544aeba0564e348214ae9804e0ada572c1251f291de63bc81e2881b0f4420649618ece2582570c5cf147d2b7e28380178c06108c00b8425003a48bc27d4ab188d23882556d05b024a436a315c88302ca18aa4d4c1b9135128fe1038a3e90d7173c105886a947f183c8d68be6827704ec3074a1b8bc6155a50cc3e5217d285609181949397459406849a98e7646a24bdc5d50dd6461a4b8d281272614d24a8c38308290cce1e683328c5718ac31a87190e2a253e1fe93de928f40a42ad903292870c141b4870524d9217642e8bc686670c1c1bc833289af0c1c1bc83eb06b113563188623084a108426a84d7055e1ada49fc20b0c1d247e06d80e11af924266cb80ed1cb923ee0db85e10b6d21a617d91a690a7214c4d2486591e6032448f48538eaa26a241dc8f303e6234a409c3ef22a51fbe138827308291f9614a84788fbb0a54a0047cb806e48823c2c9a90eae2692394cee9204d1c7e2ef93e68d3f17dc2e2469588de3c7a345c30707a64e72344c7a5105614ca32fc4b3205d16de39d85f9231516be29784328afb014c2be4585a2d6487484086a08afb00ac0c5807e889f3824703444b896223ea201c64727fd0cb634f91890d690bde2db85af0c290b762c1911e854b015416e405b80b64c92127c33b0ab2161211dd21d0cd2246a014c0570052064403f4233900a073690e891a804f07341198027049a33ec17b823a839b08ec013824f049a094c10b82a50cbe073419680f9195e1cbc64d432d99e61cbc68642f781f2328a173c02d1dbd0a9639f873d08461a2a119c23304770b9c013825317ba093c3988bcc846708cc013824d04a60732119c0270466504c344823b0e5e1ca42258d6e8477009c11994130d12093c2278d24846711a43348027049e0934395823b19e6344c69182f7046608b494e802d10a246bc47384ab01de038c602871b186108ee3958027054a0cb4201818b191a1ca46b785750475100e234805725510cb602b80270e7a197c17b832d08061c743c191af0dea14b417444038322062c6268a3f0e5231ca17bc73d12110a963958d37054a05fc0c8818b18c232042a791cc854b1cac69b84690cd2015c2268817102a1e1c42a807f179e21a40148c091a663184196832284771cf439d86890e25009e17382a50476009c155c72b17d1009e155802685d3190423792fa854b009c39e82a5004e098411d82e905ee03e465742f78e5608ea174c2ab0e563432155c73d054b0ca4484423b804e09a41738bdd04c2073668180f91951009e17b82ab054a009c39f873d0e76085c0e6823b084618e432f8d6105d215f438942e98e46358a11dc2f705560734a098ce705ce3504697871f0805073617482ab05ee339c173827d004e18ac30e84030d0e1a040e68c1301da32a20e6cd5f1a820b9c02182a904761a5461e81cd08ba119c69785511aa11a561548043074216bc10b806b01224dfc93d440385560bdc15287271ac50bde15282e707520ebc13282f70cf61a541ad840307420ea42078b3d06da2d52201c2170caa1a342018ead0a961c9c3968d6e88071c9c49f42f7842e1954346826505d20a94013941305ee1f743938d4c85ef100c23187dd0e4e344467782f720c635b2201c73d0e76)) (q (ReplayFast.packedGroup 6 0x13bc76b42258896194c0cd845d007e4ccc29691cf04e64ad43c88f9d204e415c7a18033021a0614095419b88960bb410f88eb1bca08948248499033640cc4b6931306ee0ae445d8abe8337112c4758de5044a412424c84450e52066c139902691d703f482488eb178303bc73f48eb8056112c98990330c9a3a0c3dc8805080648645d98377051e12ac35d444ba09e23ac827867705da087c11e845d08d211942308de5209240cc225803f017e44d403187b91dae45ac0da444ba09e0bb410f823d1cfe23ac22e846908c237948198039099202fc60e921f228617941eb854d22a9089611288eb209d093e75b88de844b49f476b824f1cfe00e474187b9100a4cbc81984931be20ddc139864708060a548138033044a3d0c18c855520ad093e8319055089640cc24993270cf24afc91390568337066c7a1847f0f721f0490e880910da16e42ac852d0346165a0cdc67700c2066c3e3880f0d42093c4364729a07e09cc3948f9c95ff03ac76b4a318e5e409a4cfc0f10dc239fc5e88f42887f10fc999898f898a12e44bdc53b0b8916562e2856d0c2216524aec00b000e05e22b2c5ef0ac90a9e01382a6916b0f8c45a41c58baa0712053c5d9014d2546094897a8b5f00d42d7469588d61a52082c5ed0209252e102908280b7119402d4949877e4fc2145c3a5051524d60898a3089ab0e8426a4931804e2f02496c027197924a66b28c6e8a0317f4280404b8cb2012a492c64f182d0416100810490af193c42b42e187d60b82491c3e319e90a2e1d9828a8e1b17fc386874e924331741a088e2843b086c10e873b07e20eda48ec755134d24561a0895c9223324c61282cd195923be48e88ee92070f0c3ca48ff99a6334247ac53b084d23561e9832e91931d743b189aa917730f473582951cdd0bbe1778408916b055c8b948ab829a157a44fc15127e5224e05081c2911f18b43128219001a005410b808b0d3209e2444c88f1112227a447c8bb119224a21a0c7631341027e4a8809f07d60d041f8888f12950d061a0888f8eaa223a1a0c341013e0fb41f8891505e2248a1a0c891013e0fac1f883ef0c5a189431b87150dee437410c909b002a007c1a383411f7242f41c48172911f027c1f788f5111e027c1f889a6911f027c1f689211156007c04f83eb002a0fbc0b983ed0036035c1f883d90c5a18dc38a888f1206224c17880c903f23b12447c219019222d417888ff111e07e496e48b59dd63bec1a38eb8915718b43128219042e0e2457f42978bda080406842938a764c6a0d3c6e9126a1c0c492411f8e06252204fc01d0c4a18dc149811f082a243404f83cd07a24e4437b800d042e006c0d380b7052d069e0d388ab0e82085c49888d50246080c618409f8436087404f83b6834f003400f81a702810a5e45a829b052e41ba45ace89052a3a4208fc293082610541e883cd0c4a003400f8637023e0df492986f7042e244449688b5131e405414a8ff4931f085c4cf898f1bed267e14a8e11131f0634452492d9e823d6407c8db69223005400f8217122222ac3a0893111aa1bac091898f186224b40f8899f11ea16040bc93ec98633cd414a8f30984730c43748c22925b22ac103892c98af11ac98f42938006465462b8292823f086410b811e85270f44006801b016e0f346368c73255e18dc10b8e7b20423fcc149925f11fe0c648284c7387a20f34006801f042e0e249298e7b1e7e0a4c45a4c57800646541e683d1001a006c05b86250c6e1bdc6368c5701e622447554c6d8c66189435b4c578c4a18dc37b889121b124b637488d4813f003400a801b036e02dc04f489198ae24b2444c88911211eb62ef87ac911304a44444ad1831e367a464c123119105d610c8015003e08740ba8ad102f131866328c61112931961068203117931861048888923f23bc0f988ce9213247c484491d8192247245dc125024e22ea62ec1ff03e622f262dc3011cdd315e37489a0922323fc3748910989b09b46b948ab91221ba445548b591fe223c09188b49893249c3b18930852730f47f98293202130f614d82971fcd30de648829b006130c649886eb131d30b61cc835898471b9c49442d7860a0b5a610cd57261635c46c980ef1cb530760088007017106f62fe845303792d1e0ab83690e0a0f8c8b84ab58e66174c3fa49458ec62cd2089c113166a1d8c5a6429f87da0bf48b04113969a30846168b41168e30741e885e122aa4d542098411128a29dc0db873b24024f1c9778c2313ba09bc2778ae703f2032414f8ecf156a1cac96a81131da930b62f387ad168f1d845a34c2387a24ea23d6c5f70f5930861f88c1d8eaa2d3a14fc6ad053d25164a28c11168e304e3b08b4c98230f442f09355182645523e8c60522ce35944e2470d8e1a1c2431c43c99a1e002c8e7429f879217841788283128a46ac1e89155013a0a7c3e88c1314ee30440fc89dd03a645ec5a18b090dda174c2c54c13a7da2f443394c11a2ca07440648b4f07e217a2606c0a119864f8a48cd187123222da604d17509de0302602c37527e52ffe2fc83f10e9d2fbe0fc81d097d330440f044fd88a613f24b8c5d5025225c25eac15322dd246641587b0856300ac02a89190d410a9e15382b1076d2f460488041001d2f3e8b3839903a92f3601986932556214409390929793060c47d4bc5a0923b5c0728de48f17) (q (ReplayFast.packedGroup 6 0x474c42d88510d5e185c349402fa04e03dc80b826d1bca0154335823d00a601246598cb7035615343b8939906ee057402d84c90972131408a81111cfe16547ce8227005e40fc2c287b8847b014c6598cb7047a401407b901704da37942348471207e41240d5854d00b61dc408a84b9098a165211ec053196632dc12d8de508d211c481f90490a9a339403a856709d613a4333877082bb412414c8bc480b701242a6892f0ee2050c19284c9098a0752029c245204e0b5c827819b00b6014c81f8245204e0b5c8278f43256a152c6f28ead08d200a43dd8ff680b7014c81f8245204e0b5c8278f4308ba12446f28057090d014e122902705ae413c23b80531fee3ab42a5819a80a7091481382d7209e014c2408de480a7014c122902705ae413c02d9005047a263202dc245204e3d0c03c82d7209e48343e092a508ee32cc65b89cd19ca01d47ce85670afa133c5e284e909c24fec333851880a70914813805b202e0b5c8278f430cd219ac332903f200a415423b824d139a01d412b82df1fee3e742ac8de520c248340298183021a0cec0ae424580b6405c16b904f0a82016c80b848d1e861a847fb824505ca379415280451cfe0c9c82b83630f7203c406c90491dae3a0c34d4327854a011473f86a11fee09141728de51e8632cc65b832701e22f2482489831f390c9e16b904f0c864a9442a8692854b1a847fb824505ca37941528e7f064e415c32e854b2666110e24480f120910c9e02a8f4306c61ee40789049091211d419342a58d423fdc16b904f05ca379415282d7209e19742a584430992412414c84c085cb016c1369016848b1a847fb805b202e08f41368de4847b117416b904f047a01542348471207e412423a804509d239fc17287b922d61ae412242e59e860d8c113905705ca0dda23accb3196e11d41bb86d3051e0a6c73f8551099218748a1921f23ea15142b6845a8da70b5c8278f43006608f43fe87b922d6091427486b989d618aa350c05b04c2405a322c72b209d1506335848d84aa4012243d24f0051016e246805b090e3fda261d08d200912662258de4891b3794225805b1fee03bc9a68e7e86a31cc4813405b80b63b5c16b904f1e8600cc246835106ee126442891d3226a1ff473f828f008a134438d44999bca413c24c84c3207d12666f2904f099e13e424c43519bca03dc802904f0066087c17684030f82474c9528851098640fc2679305179219947ce905506a22102267c47109d64122261c46911a5123607b9005209e120412d9026854b1cac82b405b85ae413c2618ff70c860a940718de508f6123481f904900b64b0446f4499a0aa199498242a589863fdc16b904f1e8600cc24c80f7200a32cc65b80dd1cfe0a9481f8ce50a82415c12d8a30854b03dc8028df106ee100c3dc921d00b641242a8825b0cba0a92261c0e31bca121e16b904f04ce121a24cc0e31bc90b5e24c901705ae3b5c26190492626037473f44c38932405c16b8afe8983039476b4499893209c46f2449985ae01e45e28ed72626036473f42d785ae018c0368de5200a13047fb843901fa126482442d785ae3fdc2478ead0a96415c134872d204d10e6132901685af0b5c8028259202e10e482493131cfe097c0778de488730b5c8028259202e03f412f8de485af10e481f84eb05ae412221cc0f7202e09c46f280550426194c6598cb7083619dc16b90492626122c73f84ef20aa09bc81384c306ee191c14d82270d3a0ac43dc884b06760cfc90e86d31f3a13b42728451087e15644ae84390876109c8ef44398872163c28c44c38916131c9a0908a898303dc80b82711bca00ac329800700d63e74247879125ae4ccc7a190570a5a060c204c10d02550b5e07b90170532413c1388de504de409c16b845d08ce40fc43b84f90f2215cc2ac90551e864c447ce42d78532413c07b901704de409c1388de50056015416b807f0f024bf4193ce83207d0b5e0c887911e850a6607b90170532130c6f242a58336409a14cc6b91cfe03dc80b80910ade0ddc022866b0c86030c6588cb3196e32d402a802b08e2263432282a5204e214442788550582474c8b592a50ffa08a4350807f051e0a64148830507c21c6c3f9876b253e130426787e910020c9c16b8409207e05340aa806f03d6102c23b856d16a51ae635c80f11bc91ae607b9017098709b4243d02709034ad40cdc72f20ad03de07b90330e5237940cd903f196e32cc243803f08f601a4176821f047a02fa07bc4811dae193401b87291bca066c81f8cb3196e1ae482480f71cfe00e44b6840308f20ddc147871b0956134c2618abf20aa19c462b904f0ada48da55fc4811dae066c27c903e92db120476b819b207e1ee48b5896d09f241524b6c4811dae1ca46f2819b207e19c416291eb0486017419d88731f391ae62408ed703361a6e275903e890300dc0cd903f0e52379403482ed043e08f4161805901ba39fc01c80eb2092120427490550ce247ac3e387c923a62184201847906ee0a3c26580bf0c9e1a6c35c48eba09213ac45dc0e31dad1ca60cd903f01c63b5c275844b81fa4122112c4e920a9066e225819b044a37942338463209240cc24cd313178108960cd845d089619dc0308225206600dc326845f209209cc81384990f8e474c9a5840308f21e4c73f8377051e415c26588fd244d12668f581b520aa) (ReplayFast.packedGroup 6 0xc441b4812902923d9202dd3db12b6319444a892112c622f400d8625001a007c31b8387124e1bdc374805b04e6163c4aa814925e204a407c8f5880b7006c10c821704f2068496c805a833731749ed88e312b64e0463041758036086c10b9337013d016e02d88c912c5059600b8e7282bb2bac00b865e80b7232402d411fa2ca0a5a07bc9ab0c5a18dc38a811f0051016e3aa89668037245400d89a10c6e016c4cd80b7119e247c10185fb27da22940b2816725922ffc48e40b7934203dc48e405b84160574467401b922a189400686370036016c1e683d1079e224437b88cf016e24340508e7c80b718cc31686250c6e05d40dc83a703360bec16388ef00b5066e0db86330c4a003410b801b0d6e02dc4868c3717ed05d64d0821d1239057607b8757134d03de0db83d10439016e6128c27232900be1189168805300a482783510052413c017903300b611bc6f2846b2092118481f806908ba06b41368d43202e39fc06e824480b700a48278351005200bc02d80f72092057480b90331bca00b482781eb0336214442a91af254a239c173928709560ddc73f81751789066e014802f02ba405c0f59033253a413a07bc0f708fa00bc819805b1bca00a4827903f00ae4b920aec02f2066016c6f28029209e0574427921d01c63b5c0cd84ef09d6415481f86651235066e02d849882eb00bc8198029209e19041128663055e1c747fb8041179a3d0a07bc029209e0d4401790330052413c02d8de502ea46bc1218377005a239c8e980f71fee11e43568b8481ef08f481f80f700b63794130819a848b13ac76b42438486415c014904f005e40cc02d8de5005a05d48d788e709560ba42968454848700a4322419b89d6066a07bc029209e00bc819805b1bca00b40ba91af11ce41242588edf1cfe0ddc398872b204e415c12180f71fed090e1948322847b00a48278669005e40cc02d8de502ea46bc174852d253a19a402b884f10aa487495288590e3a15640bf8596844b0154246417582ea405c428802f206600a48278731204e4a740f5c0290a82413a0bac85102bb00bc819805b1bca00a4827930d01c6415476b84f9207e19a494e40f7a35e474c5d985b908f212ac296828f0d79016e02d90050052413c12d835080b7016c7fb8263202e03dc81f815d24fa3b5a0aec029209e00bc819864100b63fdc131901701ee40fc4d7905502ba13bc824415d8052413c01790330c82093a07bc05b1fee098c80b815d01ee3b5a0aec02f206600a4827864109be01648248863044903de02d8ff704c6405c014904f0cd600bc819864109f24154431930d058a01744278f9d22d6090c19d887280b700a482780f7202e09b41a8405383460f22014c0291bca014c0ae9004805300a4813805b04d23fda02dc053200a00a481380f704de405a014c053200a01540179033005a016c01487cd254a205403f818b1f3a48fc125405b82ea3fdc017903308c611b481f904909d6016a0cdc8bb202d00a6029900500aa066c03c8029207e08f42748bc4833700a481f81751fee014c80284f920aa219c21c402982ea3fdc10b8053200a01540179033005a200c5d5915b1f3a0b0419d819b102e1e1c014807f1e8605fc023811103d60d2456741eb82ea3fdc02dc05b1dad066e02984c282eb014c8028055005e40cc016864d03361b847a181750f061e048d791d3243a11e4114879306260c540f59049048a13ac125d08d207d091682b8651051e00bc8198bb3095616e490e916b00a640143268215083232c465a8ed7047a4bfc1bb82910d5613a481f8677175621b442582cb0a3a1fec36b423da00a415431590b483d700bc8198bb30956014c80280f7202e03c44d28e7f06ee010415784c082eb014c8028055005e40cc0cd86e11e860d9401680790afa01fc7ce817f022248fc81f81eb20922f144cf800d02ea170c2ac880f10d907ae0299005005e40cc3268495264e08a43c9831120ae489c2a793e48337014c8028055005e40cc016845d08c611b481f90490cfa48fc2758f9d244e0cfc82b87930f7245ac12084e90c55014e017903304be09646f2901700a6118c23688eb207d014e0cd8f4304a63fdc12f8de504ba409c12c9017043203bc73f823d0f06474c0f58052847b038c2be823c83d700bc81982531fee096480b825f1bca03bc73f802d080611e41bb828f09961aea0cdc02f2066097c6f2825d204e096480b82531fee11fc3e092a501c63b5c014903f09d6014a014c4630051014e8248de501fa096480b402f80a63794017904f0336097c802419b805e413c0298de502bb09c4135901701ee3fda017c02f00a612446f2405b81c610e2029c05300b61e44827405b83d641240ae900501ca3b5c036805b033507ae244802e833703f480b415d805e01e40cd8ff7091205720cdc19b04c2405c0778e7f03d6132422541eb80a6153488f419b805e1174029902703d6263480b8ff7088639fc1548c69033508f67ce8bd11dad07ae01784890895016e10c802f00a632cc02d90550d0a0b7c244904901ca3b5c0788e7f17a207ac125926a80b7016c81f8057005e014c2a6848920922fc4078863d1cfe30e41bb405b88ee00be029855520ae1cbc029802f06863fda017d02700a6155482b863f009208f4017900504aa096c80b8de5005615343b8939909560ddc20182950f7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4601f91ce8683133c26f83510a72236c4d685dd0886163c457831513321ccc2ed83410895110e221858f115d110e28384431032207c24c85418f5a261a221c2e512f2141c22145398bba0c542fc8bff0dfe18542c785390a8206cc451888b115a17c42ed8733055d15062ee85f90c2a14e4900873b1746138c0fc8419083640a4650897a8a73480429b88f0855f107c20d82ae86a3133c4c98bff0dfe137c465835107e206c429c87df1256264439983151312107c20d86bf0dd2150447685f1055d150617284cf132617e420d847327022504667836921e114e617283150b2d14de277867289bf133c18a82e509be264c280d3c70b2d137e2f0928d0bc23e8c2a6854f14b606dc20c841b0c22134c49b89ad0dd234dc88584e10f2d134e30885e11f4606dc39d920109a3138c3cb44cf8eaa268a265c5e12519130e18a899489830fac90944778e6a107c20d841d0bde1c04990432787d6476a010c5d1096e008429943158b1216043d684a308ee0c9c4be889b08862064414831513090c9e23b84a3091a16242c08419083a0c9c45084431032207c24c88cb2356027425b85d71321126620c841d0146176425b4327891a106420f85d1098220b4299811d26d6130c193849889870c5446b44c188ee128c24685890832107440d8823088612dc04e80a32356222a23bc4a30f5a12342c4858105ca106420e896b113225bc2e8897705d20c54461882d08ee46aa251c7ad05ca25cc2848980893317542c48419083e14cc09288ac862b106420f8314891b10e44af4487a5b215d444144818946016a23bc823013a12da192c41f08360c9216bc6eb05ad11d63a9869888e745d427c936488974cd447c42af855e452a221c419083601f423943c98e8a0cec1e44441887a10ec003939488731d8c4d14393825a058a172c51505c90c4e2f083d720fe090c8aa42e5872616342c8831305ca22b2204c6eb12e10b96172898b0832107c2ea81250d12252a189c393062623dc00a88d687931c5c383802887271d8c17243518bb617544c84325855e20cc2af42e98bb6106420f832485cb145417282e906a222fc20c841f0b1a16444ab88970baa080c0928533105e1eac4ba896486a30b94189851505d2005447242e98626106420f841b17fe1bfc17492ef0b1a171c2f088cb0b0e22c446693ed029a158c41888d70dce209c2984349a726416a174c2e917fe1bfc18992ef0b1a177c2c385910692053496c88ed11d22234193820327fa20ba1a4c41f08360d24193897d131222842b1820310661e8c7254349883e106c413882f10621eac2b1897f1146080c72543278bb6106420f86e70a610ba65ff86ff0626106420f841b11ee4fb4977858d029a171c4c885870b22265c4568563024a20cc414853285cb0c4c20f841b083a0b9417488f7135a08f49f6873511ae05342c681b1132217542c389970bde20d42b242e985d20c9c2ed8419083e16443aa88af064b1b9c101832512e90c9e2c6832685d30c4c3aa88f9047a236a172c96912ca0b942c3895885cb145418988e5002a22fc0d882e50bde174c17443439062209a173c5f10366107c20e8ab505cd0d060d9841f083a17c43fa82e790660b9a194c4a900450c969b887a48627164445385870b1a0c4c4ca85f105ce20e43db81530646171c19289910bae25f428b92ef064f1d544c943258b8e06cc20f841d156a17444c2851725de07e490d89ac864717c417388390f6e49cc41481b30832107c1578733072626444b288b70a6607c408e936b11ad0c5637385d30a610c4e2c38833062616741738994862716342c383130be22652189c83303660b9c4c4899705d3106420f841d0e661b9c9b887f885cf107c20d81530abd0b962c6895685bf0f3492242d78a6e167c29c42cb868e0ac2163c7610eb62db215fc5e501ee155a157c41d083e1fd2154c51323210a961f982be85330db41b7836913a50a46037887682cb4e3c72b415d82ba05920a1c0410296050a130c2f9113905b62fd816d2405095633b896111f5094e2638658801f181425085e70336094c1d483a12406003c8aa4253836e1e142e2424f8bee144c220424d849a093c4da812913cd093e09181271481093651289d5024a2c52125c03900c6497405b8d42848f0b0c02c8240801b00343e84245801a1c32121c00d17a108f60068c10839700340e5400f801a003a112c00d0d1908760068aec8437003461a4219801a150a0b6c00d02d9058e0068162842f003412341eb801a1b320d3c00d0a0106860068ae8833700341a440cb801a032a0bac00d15bd04c600689c481ef003409840b7801a231a04fc00d1079016e006863880470034011405180ba4baa00fc0330811006e3cb8596802b17ec9e7400d801a02dc48a400d801a245400d809f079e4df43548003043a05d404e862d0c6e4e0c20a838301ee1c540148015034e349a00ac75511b100361a0801b0c4a003410d8015003e18dc10b805b013e05d41e7828f056e333426984ab09a2066c1c4837d0706223c0a086f708ba01442ab8cf90b1a16cc0bc93e90eb1014631286370dee003400f8141042e22246118f4b00a23daa0cdc34100b6006c20a405b98ca066c9ed8921112a24e44ad805b0432085c00d82750bf6258c45e86250c6e163c4aa86f50dce0684624938f267a0cd20d0c00d003e) (ReplayFast.packedGroup 6 0x9f42f48274833b038c764414b829606747d14665a01a40d480093bb2089198e13c93f72381197e76a901501c6378a30bc2670c2e0ae2143c267050d052e94d8c1d0295197611882788cb7009c2e246459da6038c6f046439ab63fe43e7900a8b271d6c2c9463f8e822e620b9cb95165e2a745818a57052e4bb4481414b829605ca288ce9301b23bf221ac5110b6610d2187c18b1b41084630e8f4883cf0f3c1f781e702d60c3c108463da6b60ae2316cc1d1a85069e2fe939708ae069c2dd8fad0c5a15fa09dc5ed02760a5a31cc6d124b518de35186d0801347dc00481468c670aec32d82b48c5b473c13e462b860a048c96842c7858e1d7c3b28ba88c4b1d9c3b08b688c370f4c8c145ab8b56302a30bc039050d012e21d865d009517be1798a228bd3195434c45e785e62be22e8c4f10ad9129606083fd24f102b625280ad0045171e1eb91548b870bcc4e742998b860a641ba837113a1170e14c89d906e62c1a2dcd28916261b9c58745b38d661ac402d44a5894a008a29ac6e70a6916569ec8695156244122c9c50d0a162dd2252c9a90949026e2d6809a8afb02bc11782b8844702a4111456580d21d220b3c3a51aca26a2097c12f02ce182493241678d4a059a2b1c761153515763ad8761153d08464d483b682cf04bc108820114fd04e615a82b90c9e4d62097c13913ca1574107812f022e058e4ff875713f904be09788128273058c108820f13c104be097813882c7157420693df07464f840b380cd02c60e4c9e5455d998215722afc3ef13bd157610889b3129e082c3ad8a3c8a83004c0038146871f481c9d242eb86e2240498187a3071e0baa269c01308b5088e05780228443088411184d2896f049c0ca42198dbe046429540a79876189c10c409f973e027c0538541096e155617693908a872d8c3818b32896f12dc5664541813e1a942a0453997421c0c5a244df860a0da498144b785ea2d7a053c0a7173d07261e181c8814f029c26f87ad0a86137c04f84b7171e028c57d8a91019207cc26785090b222df225bc543037e150426f809f0a7212da2a8c3cf05fe338229cd3ed0ce60fbc2fd920117fe1f7c509858f0db214e42778ccf034649bc1e780bd0a023a9473e80fb1afd150e26f8541096e106452745418ec62d7a29cc6e90dce2c7a299c399193910361eb8a52842f0e2417f840c823702a42d58163042e046a26bd3b70b89134e26984d6816328bc52840ab8c0a02c42f3800f259e02ac5e7452795fa1c0c49d441b88362a4a280c501014a028c50e4501958a028452344df8ec22e7200ac0150bf60ff48fc8750813f027c5cf435d8146133a04fc763013d001600287b880430d7499940058042001226bc0210c35134e0108772898700843b7409f93ee130c04f8b5e872b14ec8ec42d396762e02083c07d020d027e21c87ad013d057626d93992391027e04f80a7a36e12da04fca4f04060f2c21c84b724021b045c783f11c96027c3d087a522ca1f543f08a9115f60f9406481dd029a05445a2815d164e048c3748373014e0c845668395079e17a4176938282bb1fb426b82ed05a5027e0518bff24021a0433986c709de2a5c35d80bd1cf605743a0809f1cf905760ae8aea899f455c42644c396be10e420c84b78eaa2e82251c2ff05c112668a1877123c505b61ea816c891b176c5e9400d87ae003223bc0b505d110961c184248897310459b444385fe4e9a21cc41d0269107e08e91b8883b1d845cf441b8e0629ca20cd36b0bc206dc39d85f924022ffc97784e309a64ee42e2416d8bc24d548aa804107ea05b404891f086bb002c29540ab8156085a1a0cc2b09f21b0a192c65d08750c8e3638244862b1bfc9e842e98942306a173c453094214446a34161810a0584040802285cb144421a400f819a003a07bc4a901ed008601089a2827304e40cd412f8a4e05ac097859285af0fbc0d042af81ee4602010c761004226720abc3fd18c504a609382d6804304a417384a3091a0d040ab88db0bc246ac7d1809d023a150420c841f083a00820abc48d068214b418a82e50a022344094c4c305ce0ba42f88129055e055c0a988ae82af123417382e9025217c41578157129a0fac0a683410baa06c41bf9353073626b4221835c855f0d042ea81b1064a1ccc4d641298be20d042ea81b1091a14b420c841f08362ffc37f855d055e20cc3998829064622b429987df025224ca174c8f105ce128c246834107de10e417487ad2786261c49b80a309324d849694439891a19cc1a0841b27da05342fd85d505ca106420f920117fe11cc37f8563106620a429984ef09460d0429682e50832106c30a9035220a177c0e091431d390ba61a088af05d226b2173c2e709860d042ea81b108ed0b9e3d684cf098617bc251848d0682137c21c88c50bc208f422588e905ce226a21cc4cf098617bc24683410832107c21c81b3096e20744108831105614e42f08fa3023a14ca29cc48d083e106c45888ab27d912de251848d0832107425b4439899e130c251848d0832107421c881d096f12dc04e91ab11a1137e2468419083a261446b91ab047a027447b84b7036610e440e44cf868217442e987ad1309112e24683410832107c20d8fa307a204749a98533104e20c421c855d03661c1c47044438e661bfc1574439883e107439a85ef0fed0d0621c834112bd)) (q (ReplayFast.packedGroup 6 0x14c40ad801683bb27f44dc8e4b0f421f548b2877b07961ccc2c289b903620f3c39d920107e22ffc9b786c1139e0f940648c1f03ba27dc38882cb0e12277416c828105fe000c2078633076e0b245d345858eaa27fa20ccbff0bf2480439d81b70bc2106497784e327a5142e4fe876313c102be31e83ab015d112e0a9841e83fb07f40f3443986ce107e2d48bd285df0bbc5e943bd8b3e1dfa107c20f0f410bbe091837312090b8e1de83dd05dd07f60fe8624841f20c48c241fd83fa0414107841f00860f441f781b90182220c8ba81170d020b8c225441f85fe499a107c20f020a107c04f85eb0b960e4c2f285cc883f142c3048105087217ac2e5860f108e404c2c243b387ca46dc57841fd80860ecc31281fd0ac6041420e81530bda0f441f88603236e1d3c35884110dfe0f941b28bd517d2107c35045e593b61e8c423850b0c1d16be8db8ad88767010c30483b3046216bc082841d0726158c8db86b107ca22dc3d787a313b617363b08a548b5f18243ac8105083a142c2d745858f461d842c245c9a36e1ac22d7c56302a6172c5c183e526de1ac22d4c12312090f260aa815314dd0d161e487570689168e1bd8e568b270de47d3439d95922e62150c2a1073916165968be714a9160e340844a8aff0c1c1bd822d065e1b945e3400d87ea00322aec70514f113f60aa81530e0229e225bd3dd158d12961b384b6820b041423dd1b70085114e8e38ad6886b297c3568a9a87931d6c52c41fd83fa158a1d9c1fd040e1d8450741058d62079c312804300120e4c082856307660f249658116879304142b180090d76029428585ff07e21d3c05e93731d4615d425243b3820a158c178850b07e217fc60c886a87630dbc9f943978d5a2ea2191c15106de2fa216cc32305b10e4e3b08ad4868b1d8452c433f814a2802196c37314290c8e1a2839685bf128421a424b84964a8a16ec1330725052e01a933a8257017c095412f825e052a09dc2f302750b2e191919a85770f0c31542b387d60b7a13ec64f233909862ac83c8846318946b541ef8012027a0f1c47b14e107561428260837b19242d7412b8cee1612019c0330255069e1e38c0c82e7173c49f416f83e228620b5c3e908a617f48b2888103c60784061814d199648e43608d050afd052e577813b85e22ae204dd167074a026c5e7412f85e60bd455240b584ee09f401e808a8007000c34883b0816719d416540098c4a4dbc00440ada58e2eaa021c75b0ec22ea2004c6250d4a02b431283cf05fe4e0c021812f016633042c1800920262cac3ad82dc80130bfc1e78c3f016a00241c193a1231d02ce0568043094217f40978609056604ec69d8bbb177a02ca09dccc10c4902b60218625152e02b40de84a10bfa0f3c17f812f02960e248ae840f074e0ea474685c90aba1e3c286813a829718243128043037a12842fe83cf05fe104c1d383a901673a342cd40ad8c4a010c54b81bd094217f41e782ff270606e41f789e522ba07bc0b1901302d605bc05680b305020ecc746878f0b92143411840438c4a1abc1e7841307de010c9de812f034e052c31286af082a0e241e7841307de010c9de8401025e0a3c2c98d3b03aa314c8d2817283ab182428c417398a649ac037866482971894357841507060f3c20983ef00864ef409781730c4a1abc20a83cf08260fac1f78043277a04bc0a585930575052e22e8453199616a40ea8fa3092e052c321832d0c8a3b2c8318ec28297114c1c1838902960cfc2c18540865b190c07186451ba2418c6ec42bb8c4a1abc1e7841307de010c9de812f0aba0aec09dc75b0ec204ec58241738eb605ca16eca5717362d3c26f8b2e815f195c19b40438d5e010c31280af165610541968063079e354c933861684631d6c3b08b3116a229645828a3f17ce0c141f081b10786168c3d440af8c4a1abc20a80430c4a0f3c3579383108213e42778231015e127416e8278846308c433c86250d5e1a64595927085671d845c2807d13f90a2633b84508463010c31283cf0d5e4e0c420812f04f208c419184ef27564b0c8cc90410e4a00a2143c76113f9079e3b08b928087010c3528624808718243578625079e105427e8519008602be33c82690d2e0c8c368828918f5010e2e684fd0c1214640578c1d0c4a0f3c357938300860acc24b8662808713f43048519015e173460e8625079e404c3579383082a1a6c09784d5050e198c021823106464b0c0f381a78b06069a191c3f1064513f62e680af0d5e04bc7068c1d0bfa465c01c84a909fa022a143c039050d173631286af082a04bc72983cf04ce129e50582b4857717342e5875b172d02be31286af24ce1a6c09786b3015e19e4368873f094e4b8c0d3c66b0ac502be35992c324e2189435792670bfa1a6c1e7812f2706466415d80af065a13542b186bd0cd6147c2f292e30d9a1a8c31b84e304ce160c0d3466b8cd61ada366d2e309c6383235ec6af0d660cb431286b9879e282c15b42bba4ce0aec610850709c60cb42b184d525c61ade5c6813b0d610aee93883cf065a18f415d826727411ace3578b2b0c491ac63b08b008d5f0bfc31246ab8eaa2e52350c76117311a6e00181f50d231aa4483468d8dd62a3a344c64f254d1a1678090b901c6385a19fd26323821a1434842c385860cfc3e282468cd7142c3e14667a0c217a433e827c8bd3) (ReplayFast.packedGroup 6 0xad20f2c0ff2469073e07f80f91c79069e8238de301fa40520d0c0f901ce366a074ceed217203a4803416f825a055e00a81338b12027a012c591025900560968015004a0f441f693c526d5009601280b7816e1d8c0b740b797521d745b440ab8eba2a7204dc249156500968db8015802a04b49c28043004a106456e875515b5010e0968015004a026c20c81d3047a4e149e487550085026e00a812d004a4f240e9823d270a29ac58581571645010e5368b2502ae2c32012c0250ec604b400a9385162100960969385165a005600a8763008600540968025013608f42c781a68137010c0969381047a156400a80250a061c5c05b83110a5a1afc376823d013604bc86e409b847a0c02012c23d27020c440bf917507fa210c04d8301025e02ac2c881a108e6009409991e3254601142c786bf0dd20726708909b21a2431c33b846305cd005600a81c90eba2ea20e4c043025a08f45b440158086005409640b78136010e0218763016d069e3aa8b5c816f02dc0968043034e10640d8c7551605069e57780b7825a010c05b81a708321d5454e41a794fe02de09680b70832074c02181a70eaa2e6a0d3c0c907a207949a98112816f010c05b816f8eaa2daa05bc12d0b1e03240968043062216e435f80b7025e0c0480a8ef902de03d407d8e911c22018c935416f8b721afc77c85e102de435462c84ef0a6502de0648b590bc20f5c8aa811d016e004c2fc873b0be206cc2ac81b70a3a174c0f284b7128a127c26b893c80872c0454d81a707760bcc02181ff183e45943ff8a1e834f2c0454d8b6903a60f440649353173207945a641738f5a04b20b7c5b90d7e144c86a41578192079209ac4ef193904b60048134818f0bd44e4404387be0f72004c625008600242b180c702ad00261f8812d04024f0c004412d818e172a08dc67f06bd031e06380428137046c09682dd01360044111411b881a06841d183d7039e046c8aa409b8c0a04cc09682dd0336026a08bca17156d02c61a280b0821f3b346a140c78c1208c4188816f022e031c10585cc818f46dc188816f022e173406086c10d6205cc60980c7072607bc2a88206818f0f8418283c303624f8c050828305e21e843d38a990faa1f4c2d287370e72058c168829d018603140638215047e1b0c110814d021d05ce188816f022e173444180c10d0232ac388870b050e027c0fe85eb15c21434172817305aa0b7c35481a7072505ce26785cc82df0fc42b182010aba07bc0b9828703fa0724305850d05ca180c8db874f0d621bfc1f2816f17aa173423b86a0839308040fe85ed15c2173461f811d27aa128c60941738ac608042ae85ed07e246dc358829702e6085c2e641738f5e1e8c2e7928102e6072448186a10a1a027417282e903cd05ce8b2884502e515762b183930b920a5c06483e50f661f5c69881628a4f067c8ea44cf85b21a82103c2871826173410385cf099d140e38087051671133e0aa8438896f1ccc376933e848b3d1c364824488f71d1429341dd8ba60772229c5d51fc107f60bf81fc84ab118c12a42eb877e0baa21fc489087d10763568b6887bb0f745314005806a084c002847e881343dc14a90b8868b1c043828a32867f0c141b48408864f1c042ae4315860e254a187c33f268e2972185c53b09990b9e02b92c512350026188847b00110b963b08b8485ab128417241f7830a0c3a08fc30b00b500261438625079a0c9c00486b102ae189402181fd0ab2158c0a9811f0bc60fc439d81fd02ee31d430184a123361b2c36384cf0e9d047e1f883e50d420c545ea410782aa29da082c73b0c06140a004c41d001212ac08240098c4a183c083800903ee4f0c1f887c3210a0d12004c1070c1e189435882d50f860b54004838524120b9c08f87a085cf29242e784b685ab00242f690850c2e034422987af0f464f8c1a241078c1e189408386b082c70bc49414107840218ac004810507ca17b40b180d10192114c3d9828305e21f5c16a86c105ce1e3c28681068c57080430bc00907ca17b41c993bd01a2032414182f10fb1183e0ab85628bff4c5c91345fd8c5249d22f2cc3b1855175e05180a11551055e0ab85cb8ec22cb22d4c6e714510b1e138841482af0b1c0ab86248a8708d437845278e02150a163c2c709b30fbc63141a785e2069a199c3331251120638b802912761c1429341a78506069a21bc4d923d210dc240417d8016001c0be459f9c3640840c68f628b17044492145858d02016a0b5c5f302d5050600381408a6b0e6c61643bd8246065420f83bd0f310ec60a883b0881325443be840881ef03dc3cb41e5a3861ddc0f244cf9876086a204c3c315a50b6628e8408802f005c09a850b05b2133c1a693ed13fe14c62ba8bfe899f47ec1a6841913fd0b664f982d913fa161420c91fb0ce61774900840f89de4bba16cc40f23f627f42c289fd1372028c5028a9705b1103e2f0928d0a2a165a1a6c75513f90b664fa85d70dce26e44e489cf0d5a0a0c9b3858b13ae0a061768d5883bb147429a415ba51a13942b5401793f227cc28580170d7627f44e486ad02b602f473d80a5014626c200bc9f313fa005c0adc4190b09005e4fe85d7079e26e472580a30f4a20ac0ee89c103720fbc2fd867327da3594061841308220bb426785070a120bdc30a89ed0bba161c4fa89f7069a1b9c28e83b725aa))) (q (q (ReplayFast.packedGroup 6 0xaf61cc82bc847708ec2ca8695084110e67cc8ddf03063cfa1c2cf9703063cf20fdc1fb040a07c453f4343a1ca43dc2588e9885bb15b498e40218c52008211dc595047611b422f8e2c8477388c2339106844708ec3c041d38b5a4c2200bcb930d56128c5ab81d300120b7420c8a4904460344101801685030d0c8c2422389464b2c5ab401789462d5c16e801727da053420c8a491726176c0e98009044610e45a0422389462d5c16e801727da053420c8a4917fe1bfc0e980090e222e3c1b983bc802f0b742518b57083229245ff86ff1726074c0048a8b03e2005c068848d0f421f9c4918b410e222e3c2f881530445005e2638a8b050203240e9800905ba128c5ab8419149207c45ff86ff0bf247fc360801711822d02140c4a305022d5a00bc2dd09462d5c20c8a491726176c2fc91ff0d82005c563826185fe1fb20e9c4b703a603441e6826126a62d02130c38505ba074c06887df172a09842c48b8e870b0b740e980d1270a0e1452444b789462d5a0e9c4a305ba162416e8b571726074c52484190d55074e16e8b5726c60b740e98b4127022a2c5c781f305b1074e5c781d3151608f425b8a4883a7250c5a387eb106e470c5c581d303e62922263d1b715ed12de25b833f171512de2c782dc89471d8c5c94385870a0f340f9926f1515127e3b18a9a892703440938a4a883f0f4c2bf43bd877a167420f448b8982034223dc3d526aa08848ba824325b111de23d850316c510d610283bf18090fa6272892883c317cc1f48d0903c10c561bd831488630f945ea440f95aa1d5456b430995922b2a065c1b905b60c2406541b1836204b21c7c5130bbe0e3c26d440d9d9a4a5c15443e19212377c73d80d91da10eee30e91be83630bf41dd81b087bb177c9d241b1960248040d843bb85fa0bfc1f0840d16062c041f892df154a288c050840f0bbe177405e83bb0d762be43738eab1a4e1b641ee440f85fa0bfc1f0840d16060fc45808aa5144602842fb87ad0c2a1aec277840f22ce07cc53043e188320f84581440f8f5a02f41dd8e7a881b0bf41f0c75516010f7610181f3139e284c53043bb954a1ab457b43b99faa43d40c28f76876b16dc1da8ad11b750ed60c88f271e490e5e56b839717290ebe21a8a8a872728849b98a48820f054c083436d9896313c5dd818318e90d161d78027065d0be61b383050dda21e2173cf572022063470742d5807600e49fc423d847a04b2168c59f05a2377c0c78db285a306440c98f3e847f1c9c014416389c21712090c493007e4cca068cb2d05ce0344534812102c628aa090c2e701a229a43b1875516222cbc3399201024217742074121837e04844eb8b210d7e05143738125042b080c7a04163847a08fa090c2e701a229a40b18b210bf61d8c58883ef199e105420882ed079e1d543738aaf165e048456c82830f5a300458e41638b1e0b9a068c215145607cc17380d1164e058c2c08b2082c70b9c0688b27042a28ac1688b11077e058c597871116120db444f82d4847f1d8c58840d185a2034459781638eba2c42068c5f105a22c4410a8a2b05ce17e406887af0f46252458e91e1042a28ac3d787a312922c7428982e681a303442d7401781920f9411f8c8902c50026004801685d300243b442e780122ca2172c00913f50b7e00489ea85bb00245c842d180122ca41688b2f24021b0459682dd152e2aba16ec2151456176c11f87a10faa46dc56c83e50192058a16ac58913ad0b463aa8b2c842f0f1c449421580122ca416882d513ae085459785f307d2085c588936b07a2047419192bb1611085e10b821580122ca420c821516210b5616a8015164d0b56004858916510b460048b2903f2275c1688589164d0b460fc801513ad08fe0f993dc83ab07543da82f9047e0f3c16841fb947207ec50642d18d9e02da14eca1104122a0a0ead2b103aa128c05b42318bf208c20eac1d5079e0a5e8db80b6850f1d8c52a42558122465a0eac2f90f6a0754124828501223074164925d232e072c1178fa90c9e09e211fc28519b2464a119c00916ce07e40f989e302ae28ea118c5970bba1852111c3730779071e379830706f608d42a183350772071a103c5f102a62f5448c872317d104c606980cd033604c415783d70031073628a928c838b07c40e2405b8e7a1cfc02d41a187f64b7a095ceed01c23812078c1a1040d0296279856c80ff37547f48ffb04ea09ec03f901901e2029476340f19fd2375464c8c9b01e24074245822309ca13b426382530a3217744bd40f1801200ac233908d101e204407891d3104a39c402280910ade40843239219051e1c6c255850e814b039406c901d262639c203fc67708c601fc1198bb280ff08c47638677039a118c326805700561e043dc880500fe11e41148431014a0a3c0938e7102563cda118c4630c9a015c0158231086210bc255823f0f021ee403f80d908f208a40bf8e71051e049c00c8f370082331a11fc4631d0508c633b823282570104231871b048612ac7c78bb304aa04ac40242239fd240843238213262639c411387b90446409432986990eda19ec81180290d3a1b543374223876a489a110c5e117f9085e3ae8b2e842b1d8c596420b8416299c3738a6a84171ba434642079c223be4070865e840313248a141fd9c0a42e40788e8a83df1a1407580fd1b1d079e1eb89a90446) (ReplayFast.packedGroup 6 0xc3c1d78e7a818f031c4f040e983de03a2077c1fd01de4852052c67d014a116a17dc5d70679037e91880df237a396216fc1b7037226ea107c20f03290b4e27b80a526390b2e53f815316bd0afe2598c668577148c2ab42a780d21384189845a84c3113c0ca424d832a11847d8423b924a3ea210fc523057d03f65e9812321b503be07e80ef1d2d037e07280df1af1083e26793d71c26119c86f41f586863a4c2578e9683bb127411d8194838b10ac0ca41c3841e416a0cad17916aa070c0ca83b514860cfc10182de83870ed45218195040616820cac12d038a160409681c50bba070c2fd8195067e0ed452181dd03ea3e1408e821f04c2128412642618e760dfa126c3ef0372151c199421f83ea087c0ca83b51486301c55383cf0abe070a10fc3b5148606540fa8f85067e048c4f641f5825a070c04f93ed029a0cfc1da8a4313de07d458c8373077a1bfc3808bff171107d626c81c283bb070c1f78195067e0ed4521800903ba2dcc2ec89db17a62b0467e8b1883bb06541da8a431c962dc20e2c1c5032a0ed452185eb12ea05cc7258b6e838b07140e183ef032a0cfc1da8a4313de2de43118cfd15810716096833f076a1afc1268145082d070e2f58195025a0ed452181c507861234940812306e62de40e1809d042e2b041e781dd15ea0fb417d828510d207d415a821f054e0c0c18f87e30f3e160426f41dd8bd606541da8a43038a12349408b7906e6048c15d812d07ca16da0e2cb1705a60aec1da8a43032a07147c2811d079a04b419f81dd167a0c1c1bc8755192e2ffc4f8897516f507760e28755076a290c0ca81c5109a0274096833f04c200244f889e717fe480448088b50d02270c0ee89e884c30f8c1da8a43032a0714426809d1f0a04741e6812d12ea05441b78b7b17fe392c37f8b6f04c248143d887e906960c0c1c18c9684c3177c2f8809f0596144c32541c5832a04b419f83b5148627bc5bc905b024a188c0e2838d1f2a2b0404e8b7304c22e245ff92010dfe1a045ea8b7f03bb1c240ee4261832a0ed4521833f13de416c3118ac1024a098459e838d0be60c8a169c4c125961544169432d9f361cac7cb42bb867e26f40ca83b514862a1c2468a650bda4b2c54441dd8b66136a0cac195150a1e848b285eb03ba0aec09691b715e64c1c1f942bb865a2e1a0eec1950bd60aec3d2879d08960fc40ee8b19079a13042088b3d06ca14c20eec44b032a2a145bb83b514860f2c2f587a5105604941d881dd167a1c4404f4531876a290c5438b7902a2300a225c1950bd60aec1da8a43065a2a245c48b1b16f60f2c26083b116790cb60ca85eb05761e848b2875516322a1c26085e2832b04b415d85eb065a1e943ce81950b022e1c16984c10eaa2c620cac12d27da053419f83b51486165c0b88575167a00a41b78703032a04945bd432da7da14c4900833f0a6e08c215dc2bb0f4a1e7426f82bb0f4a1e74096833f076a290c2ed89ed16fa0dcc196844b029a4fb454244df825a0cfc1da8a4313de2dfc196814d02a64fb454342bb876a290c3d287e1067e17f459e84df057627b226fc12d076a290c26f86e90b022de22fec171150a0cfc38887a122ca2e1c4f68bef0fe22bca2f5c12d0b430cfc2e7441790a63d021e0c2c9082d0cfe0968589067e0dfe9c48b86867f04b419f938107820dfc20a935306761684188858f17fe1afc42993b3204a40f4398904d04b24a14801433f8b422cf409683b51486163c04f833f16ed16862f583c10b422c5a2f5c3ef27862c5a2d0c4c10fbe0b4a1dac5a1076a17aa2d0c5eb025a106411e85a1151217b63aa8a868b4317ac096823d0782106416985810b122cf49b5811d07c617b45c489f116f61b9c2e9836f02a20c8c0ca85a122fe1e6a2f6cb3d07c617ac096823d07821064169858926d604742f98323276117ae8bc8b54881b144c1c78875081a245a2f1cceb1679173e3d680088b6f4be42c08b7e87e716045be424d823a4dac126436b82aa0dac9f943b587a24aea19ed1cb144d0b6e8e58a4501422b0a0fbc5b7076a06240fb40cb81960b6c19e895c86633ab419842d38e2e00a416987010e0a2cfa04dc3f30135164e1e6859283db17848f191551a86018c0f6455d8aba03422e6d2d900d645d22e5c7251d9d172602c916b0655170644282ba8b5f02643cb45a586e603420b3c3f5067a480c0b4816689fb13f44df427f84fe4e6c13a459f8b3e061c0c18f3a8b3f3e4c0c68f288b2b1bac526458b830e36ca2bfc797028915be31088648ac717f495b455d8dd21bac5cc450f8bbe128434f432b8ce20caa281c203041a28e2066c0cd07fa0fbc05b4117a396045c0508a34819b04b428781b9025a03341d085028aa31604096449381a2048c249432f87060cba281d34f23e2139428143138bba49a20adcd4325290336096824f0c02056c2e08c290a0a04b428a80cd0e76131c0048601240602dc2c083130826104413682ff017a1aec20783830aa201f44988bad05362f822a8c145049a2ed462880ed17e5056e0968601240606e40ad85ad0a0626da0adc12d23e21804901812d0372056a189c5e10626317a299c07f2035143e4db928c8a1b3dd40c68e348a07184c2b544cfa1c243ac2318e16898f162409640af87a60ae405782b4896f0dec34544b18e7602da251c54d0b1510862c085872665)) (q (ReplayFast.packedGroup 6 0x23204dce3306d638f204bc00505da025c1c380bf013604bc1168bf510ae09fa05fc12d0b1202fc0628097070e052c96f81a110760e8c0978679244e2f1a062cc3b233902fe04b8387025a162400282ed17ea07940974097825a162404f81570b1e0014176809703ca026e1c0824927d617a433d86790549025e06881fd05b2179c5ac40959d960ef4767408d9bae37741bf8dd880bb40c481e837f209900160968085010206b40d181a905da163c2c48157013e025c04d86130c22069c0b081cb0d36031400280dd1d9641ac91b85cb0051001604a825f246e09ac7ff8f3b1f26406c73a8fed00ba043405c808d0009025604a92411ce1025617680b9059202541118029047601d498e865b017d08ee393901a84470d849db8ca30b890316176869b06fe088c06e80c51cf23e5c65480b90592156c04a84d70051031606e825f04d603147328f8b1f1202f41479400818b0d2c2ad802904fa03148108ffb0fba3fa2062c0dd0476031479f87dd1e65031608680c4847739ac7f28405017a0a3c16140c5800a11fc04680c50f72465c8b58bab1cd9088e1bf8eb51d663b1c767825f04d63b0c760880322da11fa0e5c5130135058604080970136069c30886130b12027c0ab858f010a068c28982ed0d36243c64f8ec91f22037473980b9059202542e282dd276e251a067c4490899026e04b858902ae021404082ed18aa17dc04d92971ca9026e2fb86fd14ea48ea04bc5890b1e021404081ad0346056404b809b0396033c0b081e5a36e052a0e5c157019e05848db80ff01e61c5c02b8ea70f5a095204dc159034606b404080850b1e162404b91b70136069e0ab815901af101c191409b85da052c277809a812f49ac06b815d012e072c176812f231e088c35f855d03ca069a111c461016d072e06b84a9012e17dc46e91f724d60bb41cc83a9025e0ad431981cb04a2088c30985c50a5618bc35a42238bee088c1fb823b04224c52111c3ff06be1f6c1b084fa839f41ac23841a7a466411a0afc717090200a4179847682b304b42aa82ed140a04bc263815925b2057c9c0884322ea066c042822f16ca09e40b1858f0aba1afc0e781a682c717ec1fe87530a2a13bc2f2869882b3155405b414b813e1c5c01481218e0a1c045a740fb81f640b41d8903681f70ef40ca902880bf39d41de8e7880af11dc10480b0805b08245064001824241b40a58001092e11f42448de920d2419c02b802d02fe088c38e402d8296000424b8de908fa41a402b848920ce0484836805f005a190438e80090f0612ac217405f9fce03b4070818d030e3a042378eda800303ec0a5812d0b0e1644085812120da1244242815920ce41a43208669088e214442791af243a10b49438e810002017c030920f1f424164255824304b600247a2848f20c903ee6f480fb0215052e090906d0906052c08583b5040a058a0a5c48d20ce052c241812120da13247408fe701da37a40d68fa4891b120c090906d032a0dfc0b1cde920d206b4246414b8906058c6f481ad024241b40a5906706fe41a4246d06b1f5511c603a835e8297120c0b18de9035a4194090814b20d9058e090906d077a0654102906920ce042c489906f02c611042b8847082c724b465d85450a76139c0b14483891a048413c812120da12346f482050216065483383bd20d224b465d89cd00ea3e847738545098a00243b88482891b0484836848d20ce4ad4395906e891b0484836837f20d241ac83881210e4a41b2238c72120e1052e95a872f20dd04862389069091a37a424d812d0296042c1b59067024200fc2c78581276a05620a5c12d029612742898008893b12346f4827320ca3f9c24d8189031e3e844548f44829712346f4812d0b1e048483381a91e8a068c7d0810d035a41940bf849b08e241a412f9059100621243e39071188619ec0a5922720dd123e0c78fe6891b03ec085847120d212541d8906726263a040768fe6885f46bc21740fb81f63f9a241c1831e8911c62388de90cfa120c7719067082e042c2758edb01c23f9a238c12d246e162465d892d0ace143c004923f1f4209cc924446f9e8a090c7d0446d9c8644ec1db912e88d72cd40a88a7e88d3468443a4133840607e45034043808604ca233c0c902021e2c3c4859d139511963419224851b18bc146411f82ea047a231c6d90b0911862fc924a88bf0f3c9a94219a5b2030444191750432496222ec5830ea107be05e81ee889307cc224431f84120c7a227c31f03fe281a226ca3703fe2822225c5b903fe082a224c20914f9111e22e8692885f1174217442d88ba11320cac46f032910ae2848194882f11b40ca43f388d606521e1c42d032901ee03d8194877b11a40ca43b788ce06521dac46503290ec6231819486ff11840ca436b88be06521a5c44903290cbe2238194840b11c40ca4131840a0daa007c00f0261086e104821a8607123c181432b879a0cba16fc17f05bd016602c832a868b067c25140438582010a10cc57b04310bae1d083448243194c090421b85ea0baa02dc05b043505060098140867f108c37c42ef83e2048c0a882ef0b3a4f5219ec0d110ba2ae2199c3331bba41040728ece86670ccc78a80e11c6d0cce07d8d94864728e40f98a7e863f29ec0f98a34860700242c7908a850b0a141e783ed076d07f62f78a3880fb01f40ca41ef8d76) (q (ReplayFast.packedGroup 6 0x1ec296865508e2042c00d82730ca60d0c34b864f01ee100c3dc916b04de02a412e800d1a563884850910510ce20fc03b8f050bee13d43cb400d8caa11c4085801b04e6194c1a186970c9e03dc20187c1101218ec006843280f71954238810b003609cc32983430d2e193c07b84030f724874004859b00f6165a07bc48f222101ee2ac825d04e611c4329869700f638ac6ff806108a101ee2ac869708e209cc329825d00f61144882800d002d0376329864f23ae193c32981ab0d2e02961ee859a80ef093c889402f835609bc13984710ca6193c3288697247e00bc2d6854900ee3a1c2cd402f8ca6193c9d281ab247e193c238826f01520024052802e81531cec26a85b1081d0296238827302f62f5a03bc1ab001201dc71e8fd9030e411a03bc1ab001215242cd84810bc205141c1874116d22e6400b81c508c100be0d5800908e209cc1378697014a037200dc26f04e611c432a86530ca21a5c000801b21824354705849b247e3ed400f8f53035607940c3900c803f14bc0c1801e803b162461d401b825a1a5c329865504e609bc01784eb09de1394276864f0a26184c00d80b701822fec41d92930151006e309838906fa006c1f780cd003a24a2017c65504de09cc329864f0d2e00bc1c4812d0ce6006e28980090bee184c35c8077218a383c17383b10062341c00d90ce80ef0ebc03e81f91ba500be09680b722ea193c328802f0c26144c2fb869709621954137800104ba09cc329862100ee1d3449e874f09c60e8c1cc83a5074e171415b80f700120e1c0ab858f035602f473081c90896394a07bc4b102fe0e2c19b8797084e01f47078d8d1ba636fc0ed83ae80ef45d4327802f0c26144c2fb825d04de09cc32a929300ee4d4405484e309521d4438f8399074a30ec15b858918be02f407d40a98d2e12c413782730c3a18842e285690e320e0400485970f2e01f46e98dbf0302369a017c4b10c3a188401786130c2213a427080b717f620ec38f856d0e3100be137827308e23bcc70580e12019006e2708ee70035006600684ab0032132c01785f709f201bc8f7874d016d00be137827308e2195432786510d2e308491f826f04e602f460e8877027e16042c4855d028600247bd8e3d03063f6200cc5f7095609bc13984710c9e194434b861f0c3a0e241c1800900321a241e7802f0152106411e86d10dba13cc06ec07d1c1a037470540a98956002460e88770b0201f42ae8e3c803312ac00486530c9e006405e807d1aed00668d5936b0032487c02088770b02051a006c65508e2042c2fb8697038a0f0c255825d04de09cc327848f096a122424d800d08060a5490f80bd0f7245ac1848581002a002403e8e2b17b237fc5d580f726d604ea006c69708e209cc137864f091e12d424486510ca6026c32a84ab001a17842ee8c1d027e1572006c69708e209cc12e865502160a3c23c87b922d609bc24d849d0c9e12ac24784b50912241c0e286530ca2187c30e80a9183a0f5c01782b70da210640ab8009001a11ec9af813d151a07e4241400d82ae002424d849d09aa026c2fb855d0716003419d848d1c56091c27a8d010f2e3f3c0c18f6e81531a5c23882730caa09bc327848f096a1224328865301360a142be81e70152087410f855c850b1a5c238827304ba1954085828f08f21ee48b5826f0936127432784d50956123c25a8489120e1944329809b0c3e187431082c9027e128c5d3828525de1b4209fc2c9070e4d7c8af8143027e26a2251c55d094638ac6ff915b0676163c1c544a38956163c03e8008893b12747158dff265238ea24ec3b1049e219c853449b9c160ec4865448fa24a0ec471c448d8762456c6ff42479e1a432c12390a6891335ec1d88e9c8907376c1d8903489033f5c82181871c7111fe84383b11bed11f62378b9888ef375c1db9028850f0a1c51c4471825a193c28386530d2e0f74215446f8ec62d62215c42b002d11a6234836b076e3892234d109082e38ba228c4510cee37fc1d890a088c340ac20390c081ef06dc07b445d9bae0fcc6ee444d9eee1cac7bd4385889a41041c283b70ae640da226c18d030e3ddc79583b70ae63dc2224c4172059093e1d88417224d05762ef846909b605741dd800708b6093a223cfc91fa20ec46e3409b813644a471e83b1222910e62c885f926ea0fdc2938474885f44e420b8e40885b0fcc0ca8e38883b165451643ff9c6a0654886435f9bbe40bc1d890388687042c9cf80371c41026e04d910b076e389a04dc417013504860908538857f0ef46ed41f586860afc0fa434b86962ae21a6c439069a06340c08dc8869b162c796434b883a005a191c45d0e9d02fe05f8dda85cb04940938a028247293409182c39646049451642b59c4a063481742a5a24a4da47eb422384460a94816836b206d0a961f983b52051047e1838543023d09fe2f0812c84fb406c80c837f203d065e03e819684f343d4870837f21d509461bf8e148477181449440f181e2197a111d03520560dfc82040a580de02920fec0a10ef107962e7812c83970d340ac41a78ad230ea0d0cebd1d760ec46c241618b8627820acc5cf05c9052e0e28dd681f726ec72940dd81ce03fc6c940d7804a035a00ac015013d035e2aa8096805b0c8c0ff802c812f0564096815701ae025a062d11722560ec471f40bfa0820654815408d81f6) (ReplayFast.packedGroup 6 0xbb409780dd193a4b7c27484ef09c6000c04b800880071944327800d003e04b432a80dd0d12144c00185f70ca61a5c0bf802b04be350c0328c1d0bc20f5c2e282b707560d640d3401f801a11c432a86530c9e194434b810b003e0bb409683dd00a243dc87c90e108121d0400b8ad5038a4e9c5cc80b70b02163c11840518ca2193c32a8471001a007c096865307ba1a5c02a80092422042c028840505da0a541b9833c80ab0bb420a8096803f11c4006864f0ca2015400f812c80ab43dc028c72d2281007e327865307ba17dc328865508e2042c00686970c76026c68c8d1721f2438407890b9006e09c412c8e17213a48fc02a8fc1003e3d7c09f87b922d6014487d91ef0ae201bc2b78c3b0d863c0419d871f07ee4ecc1ac824109e20eac3cb83230192082a09fcd171a32089c90c8e97051e010405e921f0e3602ec2f0887709524e5a04dc64f0ca60f742fb86510caa11c4085863b027e09c412c83430136089c3c992191d4a0a3c9e780bc81371ee48b5864f0ca60f7432a84710216194434b814306220c6418b809b1c7a42b47bd923f26023f648a2818b23de002400980070b1e055c0a4414388e2194c32886970e5a1c9c04d9145247e15c461d856f07ee168c068413f8e5a435209dc4c71956058c8ba413783fe0d2a095c2ff26f104361d781f303f20e4c09b800881f712d400b40f9890640aa078d0b921c243ac13883b11c2d03761cc9376816737ac1d89074814b193c3289133157a0ec472440359c3a0ec4873402b805600d407380f10e5a04aa01ac0351ba6402c1d89008806b038c078872d1ba900ae0528035014a105406b802b1b0d02966c68eef07623bc203bc1a3005f108c8e7402b80fa142a00dc037086500363278273003601dc00680e301ce377a006c01b00ee039c03b801b01c600340158077005e006c12e82730caa373c6e887e50f7245ac02c84e91bc101de017800d005613ac00d825d04e6195432780a501f2362c6c48d970fca1ee442f84e900ee366201ac0f91b2e362414a8d2d00690296006802b09d609cc6c3869700fa006c019c0d703c900be00d826f04e61954329864f0ca20294006802b09d6006c32980f9033900ae017801b04de09cc32a86530c9e1944052802b20fa442c88482950e822b540199028814b37b47138e25052a1d0456a80331bad00ae3278653003600bc01580f9205d00ae017801b0caa194c01580f91fd500ae328864f0ca6195400d800d005e0294015829508061ee48b58bab10ce20fc06287410165031678484ef224102ce00d826f0caa193c56a86b905e62da2052c25d04de428c852905d052a1d0456a8ffd00671ae42038b68805f1a5c01783b104ba00cc00d80f91ffd00ce34b802f0762006c3278033014a219c3e4886100ee03e481c40a581f240ea019c00d0d2e00bc1d8801b09de038c07c8eca805f09cc32a802f1bde006c3278e2f052a1944719826f014a3762017c02f0066006c139865504ba379c3278e01052a1944701826f1ba202963a08035880e2b5435c8b68805f00bc006801b04de09cc32a864f0ca21ee444380a5126237cc5df81ab025a144c01a8745016e005c1c186b9096a01846ba40a5801a006c139864f0c7600dc23c87e504524d2c14788b300620c446be81ab00f704b4030c0410a2617dc8fa80bb0f2e4b3201acdcf275e101c17440338d2e09cc00d800d005e194c8b5915b067619dc0da806123d6487405280190ab216642cb85f7006636645f28be309ca1e5a019c4ef09c62ec45d78796805f003400d825d04e6195432786510d2e00cc01a802f08fe38cc7018e4908061f7437787b91b3645ac8f584ef1c9900ce6d68da51b4636cc030803708061f743dc8d8322d647ac2778db4805f003400d825d04e6195432986970a5e01ec017817f070202cc0528de7034a00cc0868dbc81670e1c0068697100a06f425585190153163c2ae40a58cee01848b5921d22b647ac0da80190ab230ec05284ef1c9e06941a38dca814b36740d28347034101ee2978035001a006c12e82730caa193c6f78dfd1c5e0d8c18e82950f7245ac42f80771c6213bc6c881b50c321d0411540778d3a0b1433886c4805f14bc01a800d0036097413986550c7600bc2198805101645ac3ba83631bce018433b81b523d636242778df4805f1a5c00684ab0012146403d8363063a00bc3dc916b243a09741398faf001a006c329864f0d2e0d3414a80772802456c8f5801902aa372c27781a080f7006c13986550c9e19446f98dcf275e101c5b4936b04062952017c4ab001a1a5c28c852f06c60c743dc916b243a003400d825d04e6194c32786510d2e187c30e8613005e165c2ab852300ee2eac8ad82c10676257461d81771106066c31c40779ba23804203874116d20e0c068402f8ab2160400c863f1c0100660308288801b006c12e827308e21954329864f0d2e042c1a1800d01ee100c3dc916b243a006471090a1220a01548ad833b08a2156461d870501890036006865508e2042c00d825d04e6194c32786510d2e18ec91f80192222388485091151ece3f1c14a810d0166060c019911701ae14b42b885968033006400686530036193c328869701ae01f400485ab1436029200cc00d0caa11c4139810b0036193c3288e391c7a36bc14a831d0a5e1f2c00c812c801b04b40d5802f01ba))))) (q (q (q (ReplayFast.packedGroup 6 0x27643b80071db90266379846280ff04b40b785cf235602741768099036204ec0fc80c902021e248b2807f07a24aec089413b847a04b420c8137953a1d5454d412b8b0e04b208dd15d03a90266096809902ae173a04cc5e1251a145403e4091813202448d840fba2a2213207bc43b03b9033642687ab10fe0f2c2ed872d0e8503161798b008167071418f844e81530e0400180a502361a62052c0032339026e43e8742812f000c23a407f87c63052002c065000901b60a892f680c3385470c837f003901567c98f9706fe3e42028cd4303ad010e2ee858d0a9a14ec2a5937a808316442c792bc806b0f341c18cfd045a4e3c22a812a803f11a407b401d9c26437c1de90e2801b0dfc6e24005811616044ae40038c9e195400680030886193c00e8031000a007c3288655001a000c09685130ca61a5c20a925704e206c4015800905a200d40a281410e5a160470d90e510ee0ec48774035a3564eb41d48060805704b402180bd0e5a408470d80ed1d310076002801f0ca219540068003025a144c34b841504e20bfc92b88f3003a0024054812c803b01f400e81f904060ebc11e8392803b373c18c8dd4800b00340018415003a001400f8651000604b428984710ca61a5c30f861d0c420bb413882ff03620bf41cb86d107ce00ac2078035008208f406680bd07261c4c0508eb10e8e3aba020c0c3075e32e42f991ab072607cc0fe40358ce60ebc0648f1100823c22015c61d000a187c00182fd0da2194400f812d0a26007417f83970362188427584e10ce60ebc0648c47188a3c849fd87470e263c8a00ec0050ca2003400f80030c9e1a5c30f861d082a09c412c81b105fa029485986d109d6453c1668f1c800b003400f80030d2e2e8c002801d058e029200ec0050006007c8cd84ef0ca2003409686730d822e8c28986530d2e105413882ff0362014406483ae800b007c001919b09de2e8c0068655025a144c20c872d000a19cc00e8eff082a406c13880e11c29007620a827104b20bfc03f800f872607cc1d740058006007c39d800d0ca6193c34b82c7001d000e00f800d08e2000c05b91b7000a0bb41808651025a02dc2fb8655003a04b43098513016e46dc2fb84b109de138c01a802a80a33c4406280418762366a015c0b722ea00aa01ac6550ca24e3c11c92df075a0c1c020402b825a005c06885a506e200245778b6914fe055c064802d06ba0a1a002c64f0ca2007c05b800d0caa194c34b861d000a17a48db80350cce4704036802a806b04b42fb87110e3e01d4277802a800b1944096801f0a2600d405b85f70006003432a86530d2e097c028833b07ee1c4438f80b3246e13bc00280010e5a426c86390d122b61f1c80a917523a611e41478137075d00162d28005001101463278651016e46dc00f8003001a0144202812f166a0a3c1b4833c80a304b428986510e5a1c9c86e8c3b0b1215d480a800903123ee201ac64f000600d43938376806b007c328864f0caa003400180350d2e04b405b805104e2015412f91b70e96025c07d835907360eac15b809a81f704b4454872d20a23e0c0c781a30b9d02ce19a88a90b45025e32786511876025c42b809b825e1cb486c4097825a162414c4055825a02dc8db85f7193a1c7c3a6938f01ba30ec09785810aba4362028c0c30bee1954328805109d2138464e871f0e9a4e3c14c8c3b08b2050a028c72d014900d63278651025a02dc00f80030d2e12c400686550ca600d4028827100aa13a42778d971e1e0ec478340558bee007664e871f0e9a4e3c00e829880a300c42fb8ef709de139438f874d0c2601060d385c4806b02dc8db82ed025e03743968c9d09de3c72001c6970962007c00686550ca6193c328861d025a144c05b91b7000600c488090e520f6003c138825f2176427c097828f10ba1a242ae824b054e3c0ca0090ee801f439401885f71c360ec401a90ee800704b405b85f70d2e12c400f800d0caa194c001800f000232fc8398271016600d627484e127f61c7c61d874c801f1944096801f0a2602dc8db85f7001a19543298697006a0024028827104b20c04147807d1796384c6fd84790f72487400b84b51af20ab4151800f271e327419184e90ab2006470a400f801202dc70e8741165a0c746d480410782375410681f90b722a04007917480a3007c0968513006a0024001864f0ca202dc2fb86970962003432a8653216e42f4678874100fa381402a885d0d12037459680391a863274028831d0026138c2f08f4d2112051a02ac0fb25c23a2a01ac003003e04b42898651001a194c0ab809b006a42dc85e8741165a215c02a4035825a007c0ab864f0ca202dc8db85130d2e003432a865304e209641808097183a050c2c78533027604fc2258034827f162432a86510c3a18849c784390e324b7a04dc12d003e055c001864f0ca202dc8db85130bee1a5c258800d0caa194c188805104e20c0404b8c1d013604fc0a1c58910ed04fe078831d006903c66d48f5d07623d6a04dc12d02ae0b2460e85f70962010433680b9029212a43cb4097825a02dc28982bd193a13a42778096806b00d48784097812e1444709409781f635e41d88e9480a30c443298651216e42f418e8f4d00a2015607d8a9480a333c432a864f0d1203741648041193a13440a440038c9e04b405b91b7003e144c34b84b10caa) (ReplayFast.packedGroup 6 0x454437938a80b301641628429029203840188be1023237246ef8229013a138427592cf1b2e005c0ed81c5151a1e5c113834d001104660da8073056a0d1c0bf811881c3065482580e109d63c620a4c2c500b210b4217409d835607249d240598062052404e805901cb072415e84a1043a06ac1ca856d063101660a48059013b35746998653044901660a4803101ca13840c1824f00620d0c40684eb09d201d4220809d067a01620c1c149058a4462072c1830292446491f819d054a44440a4911905220394783419d898e06740044183843a0a940a4803103060d14156877121160e141844345806211040fe897a830720340a484f309e2060c03a8441013a152c8818059a1223c648a390af22923dfc02c916d06c5060e152814908ae4da42a891030612422c7bf81831fb905260a482a5854a38921a1c325043a13848f6433d843a13842a942a5854a15cc19e9103069a0c2219ec2a50ace2f8401882aa854b2f84018833d00ea38045f08031101a440c2208df31b6607f42a5853b043a13dc72485c51b2e0d8c27887b90b92391a0a4c031040a05241a1834500ea05cc4069103088207f42a5853b068e3de40c182a4868f08742708302854b081422280311aaa42ac0859141054a13dc1b186831e2e1ee489f916b17850d161a1857302e6440c1a6434382e60c2219ec319066f14ec155431983360aac02293330c421874269852a8613002411384c70881052610280312222052415a81e5040a44440b78fcb205e13ac27492cf1e0e00b40ed919b026d0ad60da822922fa13840e483030012089c2134149836a34cc018817f033a0ad40a48f6885d30ba488c8e25077a4422174c319032a0dfc7174245a1fa43941bf90ee833b3f2c81781871c49056e248890e82234edc685873b0b89036e1bf826d0e623d6a025c1110096036c0bf802902b60dfc0ce90f304da434c0738f13276a00e40798e9e833b06240c7833c82b705fc0ad90e90312063c19b415b84da43240738f0b276a00e40798e9a8223012c0888173121d044601480db022215340ad804b007e06040ce83b5239e3f4a0cec03f239e3f6a0adcf75076a3df2088c04b256a00fc06d81b5239e04440bf803f276a4b3c04580130052080443791fa822300a42a6872b1f0e06047f1404b81b603ac02583ff06fe0ef471440eb833a38d4102912a809700a4025854b0a9a14341de872b1ca1012e025807d1c69012e12983771d5a080401483bd17da2fac6c08df9053603ac0248db9048a06040e08dcd1442044402584928223012411481b5097217142b5849306124c8c30d40eb839210f206dc17f2262036c72283b1076e446c89e81b50052061c0c68fdf1f020d142a680490222080443740db81b644c40bf80eb22360dac174802902b63f7c03288a91a863e04754818f21fe09b407990d682b700a40c081891f0243fc96d826d00c6435c0738f1a81d700fc9cc91cf0a9a3f7c1a18f8081b744c40bf80db227a0dac88d803f02b63f7c9da8f1b0052062487f80eb04da435a1a1c1810051056e06d913d06d60d4488d40db86ee05fc01480db22360d0c7ef88a900ca473c7c08d43007a063c7548245212a43fc0e0829b04da056c5104343805206040c48f8121fe4b6c12d826d04ce018c85890d7212a1f7478d40db805205fc01f91cf276a3f7c78d818103123e0487f854d04da036c07382011d1d0cf67e988a91ee90cde7e688a91ed90cd61d3839f08220b7a18fc1fd045214ec1814319a25a0ec4720430b86163cf218bc67902850c4e765837f1d9d0c2e79d837f1e710c262df85bd0a7a1b6a181c5c502cb0e840b241ff802a015c68e81fe85ef407480f83f320310abe12285af055d0ba6895913d06fe445a08cc11905cf13ac2bc9158829301cc2758148859b08341018701147907fe38081fe853b4aec1f5916283ff0a740ff81f314790b1e61980b6819f05bc01640b38166033a162c67d028508ce1198a80854708d4001827a825b194c1514091812204b215ec3dd02590016002812c808301040964043808604b215bc30302590ab6189812c8557143c09641ed83da04b2154c38f02590a9e9d1812c82db05b409642a3884204b20e9c1d302590886110812c839b07340964295893204b2144c41902590a16154812c84bb4dac096424fa7f604b2125d2ef0259091e8d5812c848b478c0964241a59204b211cd28b025908c68e4812c845717d409642298c2204b2113c58f0259087e2c6812c843b17dc09641fd8bba04b20f3c5f90259075e2fd812c8397145409641c98a2604b20dec615025906d6309812c8357177c09641a789620c2c9cc41a18342069c71f83f31c89069e0ca84172279068688d8e29040a445a0cec3b5077a38fa0aec12d0942144c2ef85f702ba103476691a107764c520cdc4db025905ee101839282cb04b425883a90e7605940cd81cb02f6104c208826d177a080c17f851307261aec5f0419b89620ea4973417b875205ec97384b082f71cec0e5816502f601f40968591092e163424a85170d7e00240a2819b033a31ac3958c70833b0634654872b195d066e35f82ab17b905ee1d48c63096105961d484b100fe104a0b1c2f7025904fe09f80b682af4a3409641498af248f2055c0ab14fd051e1d890ec8287000c34c413f87f60912089c603012d040619a8aab02c9)) (q (ReplayFast.packedGroup 6 0x131c0128389001e105400a804d0066017c138822305ee0d8463b807480bf00940078015009a00cc0d183890579013600a8389082a003c01284c7036a08a402f81a304e2013413e82bd00ea466c63b93bf0d8e1a042718c3b073e016a03ac717047d01361c4805f0346003c01284c709d2073c1b0919b009a00a202fc00f004a005402f808d09d22e8c26384eb00ea0e240bf80e112220ad408c84dd012b0484014405f871210540078025098e029412c8c7700520d34090404d898e048200ac17f002a05cc15b4015804a013400a81b90f7e3b840e48148802b089c012804d04a60e241a880950d7e03dc100800f02de05fc00a839f079e01240d782b500be0aa40a44015844e0094026838906a2025435f80f70402003c00a84c702fe10449a983a7009206bc0dd82b500bd02561e6833080bf045402f80d9012903de113804d012f07240ad404d844e0094007817f02e60132019c033058a02fa026c2b702b60c2407c400f898e089c0128015001e34743df81a3012e0fbc0b791bb02ba003c1f78389237610543df81a3033e05bc0bf80bd01ee099415b804d05ad03de00783ef071246ec2638227004a34743df81a3012e1aec00f816f07264f0c47980bd08561afc0cf81b902fe03dc15a835e81ef113497981c106363a9204bc3ef1dc2075c63b809708e630ec09a817301ed003e1c4816f004a089c1a181e707e21f7c04b93bf0d7e082c1e781bd03921aec00791490e6244020dec1bd035610ac35d800f22810d0e1b4845f06860da41c4816f002a009411384c7082a0d3412b815d0d76003c00f434382de00540128227098e0dac0ae836b098e00941b4838902de0d0c007801f03460af21b5c45f06d305bc00a8025044e131c05887170d4a057435d800f06ed02c605881f3064e106a1aec17308550056263801506b90d8e826903d077a0452070c38901c10d7e38b86bf024215748a68e51077a44da1aec17326de1aec1af84c7013e0fb4012822727860d7400f839311e60b641ce435f804a28149b786bb001e007c1aec1ad138d0d461cd8f9e869f0bfc05e434d87d60d6c1cd935281db03b4014420b869607cc105434b883a1ba42d442af8bb203f2121c27f00d6090c157887083db07b401d88a9276a4b3a0f4c1d7276a022c0f4801325710d1e29285210b2d0c4e1898ec8830f061c0c08db8831b37340c68f2e868b30e410f8df0868723f457187128137176c04d431987b6482a076c0ed248e3602174d009201e0dfc80542bf81ea402c806856f06d648b480440f585d200a2076c0f501da38fa10cc1dd064a422c02c41db8372086207cc1db057d00ce01980f885bb39cc73a837f1cf1016602c87310e5a11b2148c17302b5076e0ed83b7040a40da127c1ab063213349cc82910016001c16e40bf817e093c22e42bfa06a0afc820431f863e167c19181811b590cf677083ef07d10c8e7e88dc5032a3f1218fc55b088e0ef41bf8dc285d318d47c642d18a824ce2161c0690463350c1184107820e2d140a88a90844308847df419383f202aa006c4470586064c0068dc285873efc1de8dc081e303c47ae42219f7a0dfc7e140f19ec20dfc7ad4061811a03c40c6818f00c1062e0c582211fa208147e7414982ca13940a440b580d248dc03a80b480a309fc02842bd882a0ab612b8118854b0fbc0bb41f78392244a028c25d07a2150402841198a6a4aea078c1f7023203c404681931b6236ac1bf8dac82330594485811882470b0c18881270245016602c82a521d6081487642a5877a0edc87a40eb81d644f472283b722610a4625f865884f31c5c0d0426f860e01d46428e5684a30944709424f817e0814224422583fa06dc8c085c70b8a011443d4221876e0ef47ea420d83fa055a0edcddd076a37620cec1b91dc21394181418388220f3c35d817b003d04566f1872b1bb902760f3832280b3385c70a83b51c3100c60188278806711dc1b584171bb100c6018836b07e643b2018d0e3076a437a015c0690ba24a5a010c6bf0aba36da00fc0210056016400f803121164bd4022819a806307f401081568057008402c802b1c5e38e41da8e40805700ac10283b7225900ae89c83bd2249008602c8031006600841748229036a00ac0e48009098e089c100843b087a1884005852b060613941f0404982ca06d411491030092153426484b9087e0c0c310809d022a131c295402b830606d4114803102fe063401591030a9a132425c809d0605060e81c83bd209500ae7bf83bd1ee5008602c8021033a131c04f822706be00cc18b8143014a30cc1bb81ff07121a9420a81b1262e060c0e4802a833b00cc03e81c90011060e88e83b1226500863298031045206d40c1817f098e089c15b84b902860084181418382ca1e441148653006210fc005800703920adc845834d05a20c7c2a8817908460d3c2728e848067060c7208317030639040e480330012377c72381f904060834052837718661d1c5b58a57047a2a720c1c1c9006600245f0805900621a3c1749103101a244c1a68db31be6392418e81490952139406883e104424cc20a4c1b50452171418f88f50c4210ea019c03302923902019c17f0066029413783770e4e386a0a4c227036a131c0e4822917c20164018868f05d2080421e843b07c2002c31084e51a6900ce0198e0e81c306c420a409d8092) (ReplayFast.packedGroup 6 0x296c1c580b7001a07b496c917500c22574121400d800e005414c838b04fa0004203809f079205dc1104007802a000417681e5082a0df400682890e2e001a006c09500020bb420a837d002a059411481b5067a025400082ed082a0df400a8165045206d42cb800d048200ec38b834723364c3c2ab839f09a1003600082ed082a0df400a817703ca027c0258c7709fa02c402a40078242012a000c001012a00542cb800705fe0034046826d04c6007496d854f0072004c92b81b724ed00760068095011a09b413e835104ae098c00a81e506160cac0c2805500a601dc14e8c090ac60172006c095002a0bfc0b28229036a0034136840b07060df400e801f07d23b8200fc25d002a079404a81b50b2e05dc00f85bb0aae00ec9e8805a80771b64120401f802a02540f2801f02ca08a40da85c5013e0d1c18f82410095007e0dc817706d9007600a81e5012a059411481b50b2e00743cb8929036e0cfc0838bb706460ef4223401d802a165c04a8047003e007411e8247097a043200ec095002a011c00f81e5094205ea006c095002a079411481b50b2e00ec030853f001a1cc400e404789761aea00ec01d032a0942006c00d1c32051c00e400d812a07940c4800d009e011c772841125760a92027c27b033a01c201dc095002a079419a82ff0b2e098c01c825d007607240bd86bb048a063c7bf403b85fe098c0278015012a165c0f2833500720974087873101e23a5483a81c114420a6c01d90ee809f025400a859705fe079419a826300720dfc027818f01b5013e04a80150b2e079419a803904ba043c0788e9320e60704510829b048a00ee0e486ba80730594114801525b600ec2a7879724ae47d41238140800f005404a8007011a02dc6048062800f0054003804f03da07a401c82dd02e6025a032c01503c9013e003809f002a01dc0278054800f0054003806383ca00de0fc809c800f00540f68015006d000613080150b2e0ba40008415000e350c7f79181006f140c0f240078002105404f801504c2001c03281e9006e013e0f2801b82a60272000c01503ca0984000801b00ca00de7d98fb106fe3eda00dc00105d2098401b801b1f6d00de00082e904c2006c1268fb2803700542cb8d431fde4604045805308460df41aa8883013e0b34025400185d20054130818100023fbc7a88f5506fe3d3a000c2e9030200542cb800100363d442a7872b21a1006e00a859706fe3d3c2a7872b218d00061308063009e099c000821304b600542cb852d1dea433484c90c30c9a00dc04f8155029e456c3e391af23a6130c00d8479011e12ac14792e11d1d027624f8a7e812f005c0518286812b00548da4089802e0abc0684085807e08c202dc0b100b501ae1e687bf1dc201ac674408187962da203dc4930aba3d6203ac49303c9017e101834a80b3055c13f80590179016e0c3818c80b3055c13f936f211d01269ae82b880830f3c09c402da4563fba012c165070601ea00ac02d034a009400784b1002a089c2638059008206d41148049016e01340ed805b011a3ab421e817d212e1c7c13d926124fd01260e48041805a074c02c81a5002a0094113821d02e613ec18b81dd0082012202cc02d004a131c00784650b6a0b1a024c6bf00b100b6012802d009a017a016c4c7009200b402f806f89d208a403a404980de00b400a8025044e02347568253003e07dc1b1872b0e82329c7f880491e7a06bc18e8387165901be02d92d900bd00b6040806f010a005401284c7001e05bc016809f1a3a4b640ff871701d502060378085002a0094263800f02fe0204184816f005a027c68e847303fe09e2040c06f010a009400784b1002a089c263821d0112093c1558081034205bc016809f068207fa044c00f037206dc0164085804a003c2588015044e131c07c80bf088208741278ca5040a2eea037c06f004a0d72037c0950356131c1138025002a003c2588085011244f48208d4f0666027c0ff806f05a60d0483b91f6812b05fc2638227004a00540078085011244f48208309221e05bc04f81ff068202ca044c68708b601bc199408582e6448c01284c7013e0cbc1138e3703ba3ab48a186590876042c750801f0c760a6c042913d18760cec15890a906a605cc113802503ba10ec2638085227a30ec32c801f1d5a042c8a18ea1053638dc891809f065e18ec19d82b121520d5c88181ae810b089c01281dd02e60c9489d9123098e027c2ad8fd5034a1c8c87a401583460052040c57700264eda03ac71f03ce06d427084e90e9a2fec0534015802a003c14b4015801e005496c80b6802b131c00a805b801e033a026c0a5062e30ca00ac1ad0112005402684e9039e0d846198094809b005404481ad044e013402d8029012e1c9c13e405b80be022400a804d045206d400781ad0352089c040808500ea30ec313922d04fa02a41808263013a035c5fd805b0df60176396805c80b718a4294832900b5035e340871909c614a45508110813b235415083d307460eb404e407580be022400a804d0452089c1fb871f0e1601d404b80a981ae0ba203ac229036a06b4113825727820d64186852b09c60c0a02fc00f016d0136007809f014a0c5c13880a91866057c07a4015844e003c04f8089002a013411180a5062e09c40548c3302be0afa026c227052100560408089001e0d8494b82c6801f))) (q (q (ReplayFast.packedGroup 6 0x240f9812b013e018460f821f15f1010601e8173019e07cc14b801716d22bbc5dc87a122ca307c06b403d82e600f400a8008807b00f4067807d096210ac0f98b69002e01245dc80a30f4e1e9407d878d0f3a0bb4081806d0d36032459a8cc915dd00f617f81f3007a01a4007800900fa0764020842500931694044404180d20104007800900fa06fc1628317028619fc318908f013612a405c822f04ea0d941c1808880830f3c02480cb0286084494882690081032e04684eb1ca501a60078009079e06fc31682ff00d20124065822d045e159400080d980a60342065c00f037e18b417f83cf094d01264068048807b003c00483cf03e606fc01e880d015e18b417f8048815f01f42158dda807b07cc019800f03e606fc31682ff00d2088c8e8803c80d30bfc1358040807b06fc31680692672022c01e8013015e032a069c1210051033e06791b701a610ac06a82f30192026400b40d78256027a069c0cf01a607cc8db812b013e307c06ac7631601034e3d787a31292005a067c401016d032e00a81f303ca034403e82ef01fa176c5a640c782a617c45ea838d038500960e48015036e01fc123825d01661054012803501ba09a404640bf858a0c5c27f40b380fe46ca058c17707ee044c84b85b5003d021604281e30585021614280d3010a4ed2056c41f013d02ae10e819c815308742bf40a7843a059a050c21d0471026e10e8504806b0b4401a92e080af015c0e6804a80031544000407b8d7e01ea01bc165006d00ae242802a8133082447f4097839605aa049c1b51dcd01860f880608007000c32e408f877e04c200dc1650035020e0d58104810305940b1407787f2032a00ec21d0a76153400e407382e602f2029c05314aa01cc188805302461afc00781450dd60852039cb9900a7014c03982030bb601dc56486e90b8247445a1407784060f14374809a80e7292c029c3110d7e003c0a280530dda049c1b9837d1ec9014e37683c500e601dc49a820312ea014c3d28017013e20ac094812b038901de3768127078a003c1b3830523f62f7c19087e3141a1e7c0a884a480e7174c3768127078a0c4435f800f028a0fbc7a08203126a0be45a4817a801b0d84006407185fa0924996406f86fa0ab2025c0150b2d00a6014810700b500a60b9804b0e2e003c0bb80291fb610ac10f807f00b601cc0d882ff026602f473482db0a0210c4187402980fe016c0e4802900e204ca025c00f02ee1c5c7dd806f001e05dc38b81cb1f76016c20a804b04e601f46e6404b8052012c27580e71d7d01ce038806f1f7501c603f82ff017a472c734406f9fb603fc0144063a1f61c9487a4023810e020c01140618be2054c09285d5040e0e3402993f30e46070a00cc0ad003101761df808080b7003c0f24057847a121c05b40558c0e077a023cad705ea2daa01dc03f22ed00b6037801e8057079c39d906b00561d32009c0130aa200540f2801300761c44398836f06e6011c02782c100aa0a2463b873b04560d9409585710aea15a4026818b0f7e00b415586fd1a762f6a016c42b043200b41dc405598ee0fc48cd836509c608ac2b481b508220e7c181404f81a20a7c573404786de0dd4009803b0e222cd201dc03b008e013c3aa80b7001e07941b78b4c809f2dac5a7800f06de0562023c0b7002605c409b801306ca0fac9d6803b008e1d5452a80130076011c00781e506e603443f682ed02e20d941f593ad23f647440d881d10f5e1e8c20780a1078e085c0c88466808f0d945b5800f02b205c41f58373153a4eb48fd80d114ae47443f6830715ae0bb40d8828301420f1c0648467059e06443d0821680770dd43ae801502b1004e00980b70026003c0f2836f06e6122c5a787551699004e009800f03ca0dcc01cd2cb01a1004e009801524460792009c015009e00540098047013a0c1c0f3871f212e1c2c396872706ca07941ba803900b61c2c387803b16d22d7c1658a3903f62bbc2ed8055073e015a02dc70b0d9207ac1248099046a0404151405783fa079c1f2930711721ebc28d87a30d46071c0ba40558e1e1b1c08f403b860e06dc1ea813d0dc63b642a184b70516024a01cc09d007611bc5af82cb0a3a174c2f88561007220cc51c882907aa461c08e8b4a80772d845ad83b30075004e023872d06ca347402a816d03ca0dd4009809f03ca010e5b48a3916b20f2c90b80528027087c0dc90970e1e1c2c1fb81e70e76050c13780130a96010c1498339131e069c21b40559a3a013a029c34908a5013e2d281e4808f003c0f28373091500ee1198bd5150100e61408452806f01cc173401f800200542cb854b0962027c04a801b1376142c04e8153065a01dc03e8114803b46040db931b0449006e114854d0a7606dc4c782248003000400a8007001a004c00d801d1376046c01b80c6803b006c0098007013e005404680770a1601540a991b70155006e0098007013e00540008161003a023403b801b00a900760008007012a04bc00a8161002600340b28229036a165c4dd82df0b8e1e5c271871f0325004e0068007012a0fd405b81351d09003600a81e5000e00540068013137605dc08380548027003400380950452000400992d901aa1c5c025805702bd004e0038095036a00542cb80b70b9a220c060866102f2189c61d846305750036003809502ca08a400a8597036e) (ReplayFast.packedGroup 6 0x2409d8002800b001400183cd24de002400192cb026d00161c180028003002c0958009000200345468003000a01fc007400d843e002e004800b000204da005c003001a05fc00580010e2200bc037400d800605fc00582fd000209c469d800d001200042a88a8d0006002c03f8004801b034c63b8c3b001a0d84142936c801705fc00080030016154400880d318ee013461d800d06c200fc9b693b5050900460bf800100161544017800306fa02d4995817f0006019c12f808b007e001a007c00905120b8404f83270051002e0bf80030016097412382d500a245847f783830022019c0078277045a05cc05d400f84d617fc9c7400b8012000454680058012000403c817f141a47ec54d83cb001d0006001817f047a1efc1f78d6700360c4400a88a91a86000400286bf0926157403d8f4101e6398a000c0031dc205fc00a93b5007e002c1f78d671a86006c1b987bf047a06e417f826d04e2021402980170d7607f4000803703e900160bf801500061efc002837d1dc24ed401f855107de4e0c05a839b0002029412f835a802b000c11e801b002a087c029401580061efc11e801b062205fc04386f9002a0074095801f0d7e124c2ae871702423e1a00dc01b02fe021400d81ab0141007e00187bf1dc205a400f80230922024200fc17f010900760bf821f0109006e00183ef02fe006c06891610706098c00e855100d500763df8593043e22a200dc0031dc208f412a801d1982006a00ec4d90005006e00186bf047a1aec47982fb1cf6017c755401580061efc11e817f18ee15d400a804b014206ac0298038802b087c00f4003802a006c05b800307fa1cec10f801d022611cc000400380060a1a00fc3fd022600ec6178001252e0d84615401b8012027200ac009013a000c00a828680330f4c0138237014d005613f8056801f004c5564003801e0054001847d06ea080c21a894b029a1e8c400876315aa086c1c882e301a22d3418a80d4802b00640078203037e05fc5ac8b69024a1b9c00980430029000e00c800f040606fc0bf83750006034403a8763007a2e6416c80d6800700241ba805d001e080c23e85d5086a252c556814d0f4a1e8c03c882b10021d743b18ba915361b0c060801b169a21040478319013e0bb40628003027d006e38880ac8033017400782030f361e8c82d847c802b035c01e400f843e0834004807d001e0dd410185070392005c05189490f4e1e943c6879d0206065c061814d259e127a007c0b70012003c00b80a3043e01f4101842b14fe01743ca87a70f1a3314081400f801205fc101821f14fe12c40dc81c9010a0cdc019400982e6006c10f81cb002a079400c800f050e004c0ec801700a603441c18009003e01e402c80ef05fe1aec1c991cb1d31007e00c800f050e006c10f801503ca014c06881cb00260e0c004807901d20d3c06f40098032003c143801b043e005400481e500a603441c183cd03f2027c0a9801300aa07840648a5703624f3200dc015001207940fc809f02a600640078287002601f40cb80550f32030c0649165181e24d41be8071144500260b98551025600640078287002a004c0ec800903f2014c06883cd0036007c16280bf21162e941c18d3b041d007e1c1812b0856154400992bd00c615c4018401b82560054004807d00361fbc1c18dd480370594095855107064af413e8c990125006600c804102de06dc00981d90aa2027c01581f900fa015401280c30036153429d80bf04ba007c05b81e3010602ba015c16f03c900960b781d900821544012802f00f2027c0db827f002607e40a98055032e030c3cc9165116e0f64059802b1f1e02dc139802c805702fc05b802b0001009602081730aa2027c0b7801303b200240fc807d02a6065c3cc9165116e0f64059855102de36ec05880b6803301040b781b704fe012c00c825d048e016c15381730102440c0fc8093006a0094046821102850066020804b0ab205bc0db827f002607640f28173016e0a5c23e81f9002e01340e28295008e00ac69d827d062640a412d80c900323ff2023c07d0295010613f81cc807b01f40cc400f807a01040b981f3008e0184007800900fa10ac0f9801700920c44051807d03e6103c4ed87a70f4a1e343ce810900da0bb417887ed009d0186007800900fa06fc05e8013002e176405180fd01a20f341f893bf189a4582023c42b03e6011c03083df03e6004c8db8017025e201c04c80c9154901860df80bd022e01848db8c5a80c346dc0974047837e02f40f981d900c2045c0098069008e2d5c55c89db0f424594353921b01c600540048e7108d60dec024406983e606fc08b842b002e2ae44ed87a70f1a042403e806480c307cc1ef80610eba004c00b880715ad01863ae8046808300f40df80730256087c04f8061039601040cd85f1157607cc0d980170bb2028c3ca8e7717f239ec3d584ad0b4e0e72030c1730d7501060b9800f03e606fc0ec86bb017a002400b80a3008231dc095821f0dfe027c063815300c22b2473380cd25263a62020c017001e00240f9840f043e276c3d087ab22ca21fc020875515461b9c5cd404183e62ea404b860d013d00f60b9803d0082005c007800900d2035c030c0610111025e0f98ba9012e1e845728089843e2e62034c1f317721e848b28069236e035c3aa8c0f03aa2d3a034d165001e)) (q (ReplayFast.packedGroup 4 0x2c025800d012a07f4055400b800600242a883ef000a09740058c630925002e009807d000a00040018da907060082004c003000a09740bf91fb001e000c002825d00e6003c0008009001604ac03e808100662eec022812d068a02bc07280f88017001c0018a9701a500260e58009000e0014000800300fa36840098dd507062a5c00580d30aa22a32007c0090006003c0088b2b026d004600782ff0005003e001800504ba05fc8fd80090006001412e800f03de06ac1258136801f0024001800504ba00040b981cb061e01f46b9400d83fa000c1f7800702fe16ec28f823a800f001c0008003043e01f41be800d00263752006c00307d6001412e800102e6060a003c0070006001412e817301b1001e001800702e21efc77081b9000a05fc1e683790b260c1c17587ed056601dc00c828d1695001e0098003000e0df40048a8d0016001400682031e6d0036004800500060974506400b8012000c002825d05c9001e2608002800b000c0bf8005001605140fe800703723b8404080a909ca055a003c00502fe002c0a081450006003400780d32336004402692970a9a001a008c00502fe002c10f8144801f00140bf800b028a087c004800502fe002c0a28001000601f4009854f06fa387409b872b009a3862006c00502fe002c2a881448017) (q (ReplayFast.packedGroup 1 0x1412e81570356014c01c8000800f072c0054001801604ac003871702fe000c00483ef1ace1efc0bc800504ba0004164812101d9002e00180090102) (ReplayFast.packedGroup 0 0xca001c005821f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31917 : (runProg 6 (evenMask 217) (s31917,get4 s31917 0) p31917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h56 h60 h64 h80 h84 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7415 u80 80),(R u1 Z3 1)⟩,⟨(R u8 Z786 8),Z5058,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1606,Z6054,Z1606,Z1606⟩,⟨(R u109 Z2421 109),Z6813,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3880,Z7525,(R u84 Z175 84)⟩,⟨Z1042,(R Z5266 u126 126),Z1042,Z1042⟩,⟨Z1851,Z6256,Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z6947,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z374 8),Z4319,Z7724,(R u8 Z374 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z5582 u56 56) u120 120) u126 126),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u103 Z2027 103),Z6470,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u60 Z3005 60),Z7120,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z566,(R (R Z4607 u56 56) u120 120),Z566,Z566⟩,⟨(R u84 Z1447 84),Z5778,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 Z2269 108),Z6729,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3351,Z7281,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,(R Z7439 u80 80),(R u65 Z32 65)⟩,⟨Z900,(R (R Z5098 u56 56) u120 120),Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6106,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6840,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4095,Z7589,(R u8 Z261 8)⟩,⟨Z1122,Z5418,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6314 u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2714 113),Z7010,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z465,(R Z4414 u126 126),Z7763,Z465⟩,⟨Z1330,(R (R Z5634 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2115 109),Z6520,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3054 60),Z7167,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z599,(R (R (R Z4714 u56 56) u120 120) u126 126),Z599,Z599⟩,⟨(R u93 Z1488 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),(R Z6749 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3451,Z7308,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R Z7462 u80 80),(R u65 Z66 65)⟩,⟨(R Z957 u20 20),Z5150,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1762,Z6154,Z1762,Z1762⟩,⟨(R u49 Z2525 49),Z6869,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z299 u72 72),Z4148,Z7644,(R Z299 u72 72)⟩,⟨Z1148,(R Z5471 u126 126),Z1148,Z1148⟩,⟨Z1957,Z6362,Z1957,Z1957⟩,⟨Z2787,(R Z7068 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z506,Z4487,Z7809,Z506⟩,⟨Z1369,(R (R Z5676 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2170,Z6580,Z2170,Z2170⟩,⟨(R u64 Z3169 64),(R Z7199 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z682,(R (R Z4933 u56 56) u120 120),Z682,Z682⟩,⟨(R u29 Z1505 29),Z5976,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6768,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3495,Z7345,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,Z7493,(R u1 Z104 1)⟩,⟨(R u84 Z1026 84),(R (R Z5231 u56 56) u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1821,Z6196,Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6907,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z358 8),Z4207,Z7689,(R u8 Z358 8)⟩,⟨Z1184,Z5522,Z1184,Z1184⟩,⟨(R u103 Z2004 103),Z6418,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2934 113),Z7086,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z541,(R (R Z4540 u56 56) u120 120),Z541,Z541⟩,⟨Z1411,(R Z5741 u126 126),Z1411,Z1411⟩,⟨(R Z2212 u44 44),Z6664,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7242,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z747,(R (R Z5008 u56 56) u120 120),Z747,Z747⟩,⟨(R u29 Z1564 29),Z6012,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),(R Z6789 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3566,Z7390,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7424 u80 80),(R u65 Z20 65)⟩,⟨(R u8 Z791 8),Z5066,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1627,Z6064,Z1627,Z1627⟩,⟨Z2435,Z6820,Z2435,Z2435⟩⟩,⟨⟨(R u84 Z187 84),Z4050,Z7540,(R u84 Z187 84)⟩,⟨(R u93 Z1077 93),Z5276,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1855 108),Z6274,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2616 113),Z6956,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z379 8),Z4334,Z7736,(R u8 Z379 8)⟩,⟨(R u93 Z1286 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2043 8),Z6478,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z3037,Z7134,Z3037,Z3037⟩⟩,⟨⟨Z571,Z4651,Z571,Z571⟩,⟨(R u84 Z1456 84),(R Z5788 u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u108 Z2275 108),Z6734,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3392,(R Z7293 u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R Z7444 u80 80),(R u1 Z37 1)⟩,⟨(R Z907 u20 20),Z5120,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6846,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z281,(R (R Z4108 u56 56) u120 120),Z7606,Z281⟩,⟨Z1133,Z5434,Z1133,Z1133⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6328 u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,Z7025,Z2734,Z2734⟩⟩,⟨⟨Z478,Z4442,Z7773,Z478⟩,⟨Z1348,(R (R Z5643 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u109 Z2128 109),Z6536,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3061 60),Z7179,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4720 u56 56) u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1492 93),(R (R (R Z5871 u56 56) u120 120) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z6753,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,Z7312,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z7466 u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z967 84),(R (R Z5161 u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1774,Z6164,Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z6875,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4162,Z7650,(R u8 Z308 8)⟩,⟨Z1161,(R (R Z5490 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1963,Z6372,Z1963,Z1963⟩,⟨Z2828,(R Z7072 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z510,(R Z4506 u126 126),Z7834,Z510⟩,⟨Z1382,(R Z5700 u126 126),Z1382,Z1382⟩,⟨(R u108 Z2175 108),Z6588,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3237,Z7207,Z3237,Z3237⟩⟩,⟨⟨Z695,(R (R Z4962 u56 56) u120 120),Z695,Z695⟩,⟨(R u29 Z1509 29),Z5984,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6774,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3501,Z7356,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7503,(R u65 Z118 65)⟩,⟨(R u84 Z1030 84),(R (R Z5243 u56 56) u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1828,Z6210,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6930,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z362 8),Z4219,Z7695,(R u8 Z362 8)⟩,⟨Z1196,(R Z5530 u126 126),Z1196,Z1196⟩,⟨(R u103 Z2009 103),Z6430,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u60 Z2959 60),Z7093,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z550,Z4551,Z550,Z550⟩,⟨(R u60 Z1417 60),(R (R (R Z5748 u56 56) u120 120) u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2218 108),Z6680,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u64 (R Z3288 u56 56) 64),Z7252,(R u64 (R Z3288 u56 56) 64),(R u64 (R Z3288 u56 56) 64)⟩⟩,⟨⟨(R Z772 u80 80),Z5015,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1569 29),Z6020,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2382,Z6794,Z2382,Z2382⟩,⟨Z3575,(R Z7400 u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R Z7429 u80 80),(R u65 Z24 65)⟩,⟨(R u8 Z797 8),Z5072,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6078,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u108 Z2466 108),Z6826,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u65 Z221 65),Z4070,Z7552,(R u65 Z221 65)⟩,⟨Z1102,(R (R Z5299 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u108 Z1859 108),(R Z6294 u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u60 Z2642 60),Z6979,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4362 u126 126),Z7743,(R u65 Z434 65)⟩,⟨Z1307,(R (R Z5604 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u103 Z2057 103),Z6488,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3044,Z7142,Z3044,Z3044⟩⟩,⟨⟨Z579,(R Z4667 u126 126),Z579,Z579⟩,⟨(R u29 Z1474 29),(R (R Z5807 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2286 108),Z6739,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3413,(R Z7297 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R Z7450 u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z922 84),(R (R Z5134 u56 56) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1736,Z6128,Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z6852,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z291,Z4123,Z7621,Z291⟩,⟨Z1139,Z5442,Z1139,Z1139⟩,⟨Z1937,(R Z6341 u80 80),Z1937,Z1937⟩,⟨Z2770,Z7034,Z2770,Z2770⟩⟩,⟨⟨Z492,(R Z4462 u126 126),Z7785,Z492⟩,⟨Z1355,(R Z5652 u126 126),Z1355,Z1355⟩,⟨(R Z2157 u44 44),Z6550,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7188 u80 80),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4906,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z5960,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z6758,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3463,Z7333,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R Z7480 u80 80),(R u1 Z89 1)⟩,⟨(R u84 Z1018 84),Z5182,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1791 u39 39),(R Z6176 u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2550 113),Z6881,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,(R (R Z4175 u56 56) u120 120),Z7657,Z343⟩,⟨Z1170,(R Z5501 u126 126),Z1170,Z1170⟩,⟨Z1969,Z6386,Z1969,Z1969⟩,⟨(R Z2835 u120 120),(R Z7077 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z518,Z4516,Z7844,Z518⟩,⟨Z1394,(R Z5707 u126 126),Z1394,Z1394⟩,⟨Z2179,Z6608,Z2179,Z2179⟩,⟨(R Z3261 u128 128),Z7229,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z719 u80 80),Z4979,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),Z5992,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),(R Z6780 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3527,Z7364,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7510,(R u65 Z128 65)⟩,⟨(R u84 Z1034 84),Z5248,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1837,Z6224,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z6935 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4239 u56 56) u120 120),Z7702,(R u8 Z366 8)⟩,⟨(R u8 Z1204 8),(R Z5540 u126 126),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2015 103),Z6450,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2982,Z7109,Z2982,Z2982⟩⟩,⟨⟨Z557,Z4568,Z557,Z557⟩,⟨(R u60 Z1426 60),(R (R Z5757 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2223 108),Z6713,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3320,Z7259,Z3320,Z3320⟩⟩,⟨⟨Z778,Z5020,Z778,Z778⟩,⟨(R u93 Z1583 93),Z6034,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),Z6798,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3589,(R Z7405 u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3653,(R Z7434 u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5092,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6090,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z6833,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4083,Z7572,(R u65 Z233 65)⟩,⟨Z1113,Z5306,Z1113,Z1113⟩,⟨Z1863,(R Z6306 u80 80),Z1863,Z1863⟩,⟨(R (R Z2675 u120 120) u124 124),Z6987,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4384,Z7754,(R u65 Z447 65)⟩,⟨Z1322,(R Z5615 u126 126),Z1322,Z1322⟩,⟨(R (R Z2082 u72 72) u120 120),Z6504,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z3049 u124 124),Z7158,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z591 u44 44),Z4691,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1484 93),(R (R (R Z5848 u56 56) u120 120) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u108 Z2293 108) u124 124),Z6744,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3432,(R Z7302 u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R Z7456 u80 80),(R u65 Z62 65)⟩,⟨Z927,(R (R Z5144 u56 56) u120 120),Z927,Z927⟩,⟨Z1756,Z6138,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6858,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4136,Z7635,(R Z295 u72 72)⟩,⟨Z1144,(R (R Z5460 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1951,Z6350,Z1951,Z1951⟩,⟨(R Z2783 u120 120),Z7056,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z502,Z4470,Z7803,Z502⟩,⟨Z1359,Z5662,Z1359,Z1359⟩,⟨(R Z2162 u44 44),Z6564,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7192 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4917 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,Z5968,Z1500,Z1500⟩,⟨(R u109 Z2321 109),Z6762,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3488,Z7340,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,Z7489,(R u1 Z100 1)⟩,⟨(R u84 Z1022 84),(R Z5192 u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u103 Z1809 103),Z6186,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2554 113),Z6890,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4186,Z7679,(R u8 Z354 8)⟩,⟨Z1174,(R (R Z5517 u56 56) u120 120),Z1174,Z1174⟩,⟨Z1973,Z6410,Z1973,Z1973⟩,⟨(R u113 Z2921 113),Z7082,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z533,Z4531,Z533,Z533⟩,⟨Z1407,(R (R Z5734 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2189,Z6622,Z2189,Z2189⟩,⟨(R u64 Z3268 64),Z7235,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z724,Z4991,Z724,Z724⟩,⟨Z1553,Z6000,Z1553,Z1553⟩,⟨(R u45 Z2338 45),(R Z6784 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3542,Z7374,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z7516,Z141⟩,⟨(R u84 Z1038 84),Z5257,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1847,Z6244,Z1847,Z1847⟩,⟨(R u113 Z2602 113),(R Z6940 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z370 8),Z4251,Z7709,(R u8 Z370 8)⟩,⟨(R u84 Z1228 84),(R (R Z5568 u56 56) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2022 103),Z6458,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2995 u124 124) u126 126),Z7115,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z562,Z4587,Z562,Z562⟩,⟨Z1440,(R Z5772 u126 126),Z1440,Z1440⟩,⟨Z2230,Z6720,Z2230,Z2230⟩,⟨Z3335,Z7267,Z3335,Z3335⟩⟩,⟨⟨(R u8 Z782 8),(R (R Z5047 u56 56) u120 120),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u93 Z1593 93),(R Z6043 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),Z6804,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3595,(R Z7411 u80 80),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7420 u80 80),(R u1 Z5 1)⟩,⟨(R u8 Z788 8),Z5060,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1623,Z6058,Z1623,Z1623⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6815,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3881,Z7531,(R u84 Z177 84)⟩,⟨(R u29 Z1044 29),Z5267,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1852 108),Z6260,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2613 113),Z6948,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z375 8),Z4322,Z7725,(R u8 Z375 8)⟩,⟨Z1254,(R (R Z5583 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u103 Z2028 103),Z6472,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u60 Z3006 60),Z7123,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z567,(R (R Z4608 u56 56) u120 120),Z567,Z567⟩,⟨(R u84 Z1450 84),(R (R Z5779 u56 56) u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2270 108),Z6731,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3352,Z7284,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R Z7440 u80 80),(R u65 Z34 65)⟩,⟨Z901,(R (R Z5111 u56 56) u120 120),Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6108,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6842,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4099,Z7592,(R u8 Z262 8)⟩,⟨Z1124,Z5422,Z1124,Z1124⟩,⟨(R u109 Z1905 109),(R Z6316 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z7011,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z471,Z4418,Z7770,Z471⟩,⟨Z1343,(R Z5636 u126 126),Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z6524,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3056 60),Z7170,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u108 Z600 108),(R (R (R Z4715 u56 56) u120 120) u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1489 93),(R (R (R Z5864 u56 56) u120 120) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2304 45),Z6750,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3452,Z7309,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R Z7463 u80 80),(R u65 Z67 65)⟩,⟨(R Z958 u20 20),(R (R Z5153 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1763,Z6156,Z1763,Z1763⟩,⟨(R u49 Z2526 49),Z6871,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z4151,Z7646,Z300⟩,⟨Z1154,Z5474,Z1154,Z1154⟩,⟨Z1960,Z6366,Z1960,Z1960⟩,⟨Z2805,(R Z7069 u80 80),Z2805,Z2805⟩⟩,⟨⟨Z507,Z4492,Z7810,Z507⟩,⟨Z1370,(R (R Z5689 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2171,Z6582,Z2171,Z2171⟩,⟨Z3183,(R Z7200 u80 80),Z3183,Z3183⟩⟩,⟨⟨Z692,Z4956,Z692,Z692⟩,⟨(R u29 Z1506 29),Z5978,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6769,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3496,Z7347,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,Z7495,(R u65 Z115 65)⟩,⟨(R u84 Z1027 84),(R Z5233 u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1822,Z6198,Z1822,Z1822⟩,⟨Z2575,Z6914,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z359 8),Z4210,Z7691,(R u8 Z359 8)⟩,⟨Z1190,Z5523,Z1190,Z1190⟩,⟨(R u103 Z2006 103),Z6420,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2942,Z7087,Z2942,Z2942⟩⟩,⟨⟨Z543,(R Z4546 u126 126),Z543,Z543⟩,⟨Z1412,Z5742,Z1412,Z1412⟩,⟨(R Z2213 u44 44),Z6668,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7243,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z748,(R Z5010 u126 126),Z748,Z748⟩,⟨(R u29 Z1565 29),Z6014,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),(R Z6790 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3569,Z7395,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7425 u80 80),(R u65 Z21 65)⟩,⟨(R u8 Z792 8),Z5068,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1637,Z6066,Z1637,Z1637⟩,⟨(R u64 Z2449 64),Z6821,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R Z189 u72 72),Z4051,Z7541,(R Z189 u72 72)⟩,⟨(R u93 Z1083 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,Z6280,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6971,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,Z4336,Z7738,Z406⟩,⟨(R u93 Z1287 93),(R Z5596 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2045 8),Z6482,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z3038,Z7135,Z3038,Z3038⟩⟩,⟨⟨Z573,(R (R Z4659 u56 56) u120 120),Z573,Z573⟩,⟨(R Z1462 u124 124),(R (R Z5798 u56 56) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2277 108),Z6735,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3393,(R Z7294 u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7445 u80 80),(R u1 Z38 1)⟩,⟨Z908,(R (R Z5123 u56 56) u120 120),Z908,Z908⟩,⟨Z1723,Z6118,Z1723,Z1723⟩,⟨(R u113 Z2513 113),Z6848,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z282,(R Z4114 u126 126),Z7607,Z282⟩,⟨Z1134,Z5436,Z1134,Z1134⟩,⟨Z1924,(R Z6330 u80 80),Z1924,Z1924⟩,⟨Z2744,Z7028,Z2744,Z2744⟩⟩,⟨⟨Z483,Z4443,Z7774,Z483⟩,⟨Z1349,(R Z5645 u126 126),Z1349,Z1349⟩,⟨Z2133,Z6538,Z2133,Z2133⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7182,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4730 u126 126),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1493 93),Z5954,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6754,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,Z7314,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R Z7474 u80 80),(R u65 Z71 65)⟩,⟨Z988,(R (R Z5174 u56 56) u120 120),Z988,Z988⟩,⟨(R Z1786 u39 39),Z6170,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2531 49),Z6876,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z340,Z4163,Z7652,Z340⟩,⟨Z1165,(R Z5492 u126 126),Z1165,Z1165⟩,⟨Z1966,Z6378,Z1966,Z1966⟩,⟨(R u103 Z2830 103),(R Z7073 u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z511,Z4510,Z7835,Z511⟩,⟨Z1383,Z5701,Z1383,Z1383⟩,⟨(R u108 Z2176 108),Z6592,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3255,Z7212,Z3255,Z3255⟩⟩,⟨⟨Z696,Z4968,Z696,Z696⟩,⟨(R u29 Z1510 29),Z5986,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z6775,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3503,Z7357,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3841,Z7504,(R u65 Z125 65)⟩,⟨(R u84 Z1031 84),(R Z5245 u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1830,Z6212,Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R Z6932 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z363 8),Z4220,Z7697,(R u8 Z363 8)⟩,⟨Z1198,Z5531,Z1198,Z1198⟩,⟨(R u103 Z2010 103),Z6434,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u60 Z2962 60),Z7095,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z551,Z4555,Z551,Z551⟩,⟨Z1419,(R (R Z5749 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u108 Z2219 108),Z6682,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3317,Z7254,Z3317,Z3317⟩⟩,⟨⟨(R Z773 u80 80),Z5016,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),Z6022,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),Z6795,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3578,(R Z7401 u80 80),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R Z7430 u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5088,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6080,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u108 Z2472 108),Z6829,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u65 Z226 65),Z4074,Z7553,(R u65 Z226 65)⟩,⟨Z1107,Z5302,Z1107,Z1107⟩,⟨Z1860,(R Z6298 u80 80),Z1860,Z1860⟩,⟨(R (R Z2651 u20 20) u56 56),Z6982,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4364 u126 126),Z7744,(R u65 Z440 65)⟩,⟨Z1309,(R Z5606 u126 126),Z1309,Z1309⟩,⟨(R u103 Z2058 103),Z6496,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z3046 u124 124),Z7143,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z582,Z4671,Z582,Z582⟩,⟨(R u29 Z1476 29),(R (R (R Z5812 u56 56) u120 120) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R u108 Z2289 108) u124 124),Z6740,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3417,(R Z7298 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R Z7451 u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z923 84),Z5137,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1737,Z6130,Z1737,Z1737⟩,⟨(R u113 Z2517 113),Z6853,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z292,Z4124,Z7624,Z292⟩,⟨Z1140,Z5449,Z1140,Z1140⟩,⟨Z1940,(R Z6342 u80 80),Z1940,Z1940⟩,⟨Z2779,(R Z7038 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z496,(R Z4463 u126 126),Z7788,Z496⟩,⟨Z1356,Z5657,Z1356,Z1356⟩,⟨(R Z2158 u44 44),Z6552,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7189 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4910,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),Z5962,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6759,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3464,Z7334,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,(R Z7481 u80 80),(R u1 Z90 1)⟩,⟨(R u84 Z1019 84),(R (R Z5183 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z1796 103),Z6178,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2551 113),(R Z6886 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4176 u56 56) u120 120),Z7658,(R u103 Z344 103)⟩,⟨Z1171,Z5502,Z1171,Z1171⟩,⟨Z1970,Z6402,Z1970,Z1970⟩,⟨Z2893,(R Z7078 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z519,Z4520,Z7846,Z519⟩,⟨Z1395,Z5711,Z1395,Z1395⟩,⟨Z2180,Z6610,Z2180,Z2180⟩,⟨Z3263,Z7230,Z3263,Z3263⟩⟩,⟨⟨(R Z720 u80 80),Z4980,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z5994,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),(R Z6781 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3531,Z7368,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,Z7512,(R u65 Z129 65)⟩,⟨(R u84 Z1035 84),Z5252,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1840 u44 44),Z6228,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2589 49),(R Z6936 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z367 8),(R (R Z4240 u56 56) u120 120),Z7703,(R u8 Z367 8)⟩,⟨(R u8 Z1209 8),(R (R Z5547 u56 56) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2016 103),Z6452,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2992,Z7110,Z2992,Z2992⟩⟩,⟨⟨Z559,(R (R Z4575 u56 56) u120 120),Z559,Z559⟩,⟨(R u60 Z1429 60),(R Z5759 u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2224 108),(R Z6716 u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3325,Z7260,Z3325,Z3325⟩⟩,⟨⟨(R u8 Z779 8),(R (R Z5025 u56 56) u120 120),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u93 Z1590 93),Z6036,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),Z6801,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3591,(R Z7406 u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R Z7435 u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5093,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6094,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6834,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z4087,Z7575,Z244⟩,⟨Z1114,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1114,Z1114⟩,⟨(R u108 Z1864 108),(R Z6308 u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2681,Z6999,Z2681,Z2681⟩⟩,⟨⟨Z455,Z4388,Z7757,Z455⟩,⟨Z1323,Z5616,Z1323,Z1323⟩,⟨Z2083,Z6512,Z2083,Z2083⟩,⟨(R Z3050 u124 124),Z7161,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z593,(R (R Z4694 u56 56) u120 120),Z593,Z593⟩,⟨(R u93 Z1485 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u108 Z2294 108) u124 124),Z6745,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨Z3433,(R Z7304 u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R Z7457 u80 80),(R u65 Z63 65)⟩,⟨Z934,(R Z5146 u126 126),Z934,Z934⟩,⟨Z1759,Z6146,Z1759,Z1759⟩,⟨Z2522,Z6859,Z2522,Z2522⟩⟩,⟨⟨(R Z296 u72 72),Z4138,Z7638,(R Z296 u72 72)⟩,⟨Z1145,(R Z5462 u126 126),Z1145,Z1145⟩,⟨Z1953,Z6354,Z1953,Z1953⟩,⟨(R (R Z2784 u120 120) u126 126),Z7058,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z503,Z4472,Z7805,Z503⟩,⟨Z1360,Z5666,Z1360,Z1360⟩,⟨(R u108 Z2164 108),Z6570,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7193 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4926,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5970 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),(R Z6764 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3489,Z7341,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,Z7490,(R u1 Z101 1)⟩,⟨(R u84 Z1023 84),Z5208,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1815,Z6188,Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z6893,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z355 8),Z4187,Z7680,(R u8 Z355 8)⟩,⟨Z1177,(R Z5519 u126 126),Z1177,Z1177⟩,⟨Z1974,Z6412,Z1974,Z1974⟩,⟨(R u113 Z2927 113),Z7083,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z534,Z4534,Z534,Z534⟩,⟨Z1408,(R Z5736 u126 126),Z1408,Z1408⟩,⟨Z2209,Z6654,Z2209,Z2209⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7238,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z729,Z4992,Z729,Z729⟩,⟨(R u29 Z1554 29),Z6006,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),(R Z6785 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3545,Z7375,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z150,Z3877,Z7517,Z150⟩,⟨(R u84 Z1039 84),Z5259,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1848,Z6246,Z1848,Z1848⟩,⟨(R u113 Z2603 113),(R Z6941 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z371 8),Z4314,Z7710,(R u8 Z371 8)⟩,⟨Z1229,(R (R Z5573 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u103 Z2024 103),Z6460,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2996 u124 124),Z7116,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z563,Z4588,Z563,Z563⟩,⟨(R u84 Z1441 84),Z5773,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2231,Z6723,Z2231,Z2231⟩,⟨Z3337,Z7269,Z3337,Z3337⟩⟩,⟨⟨Z783,Z5050,Z783,Z783⟩,⟨(R u93 Z1594 93),Z6046,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2412 109),Z6807,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3596,(R Z7412 u80 80),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7421 u80 80),(R u1 Z18 1)⟩,⟨Z789,Z5062,Z789,Z789⟩,⟨(R u64 Z1624 64),Z6060,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6818,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3885,Z7533,(R u84 Z181 84)⟩,⟨(R u93 Z1070 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1853 108),Z6262,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2614 113),Z6951,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z377 8),Z4328,Z7733,(R u8 Z377 8)⟩,⟨(R u29 Z1255 29),(R Z5586 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2029 103),Z6474,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z3009 60),Z7129,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z568,(R Z4615 u126 126),Z568,Z568⟩,⟨Z1451,(R (R (R Z5784 u56 56) u120 120) u126 126),Z1451,Z1451⟩,⟨(R u108 Z2272 108),Z6732,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3357,Z7285,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R Z7441 u80 80),Z35⟩,⟨(R Z905 u20 20),Z5117,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6110 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6843,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4106 u56 56) u120 120),Z7594,(R u8 Z263 8)⟩,⟨Z1125,(R (R Z5427 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u109 Z1906 109),(R Z6318 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z7013,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z472,Z4422,Z7771,Z472⟩,⟨Z1345,Z5637,Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z6528,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7173 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u108 Z601 108),(R (R (R Z4716 u56 56) u120 120) u126 126),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1490 93),(R (R Z5865 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2307 45),Z6751,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3454,Z7310,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R Z7464 u80 80),(R u65 Z68 65)⟩,⟨(R Z959 u20 20),Z5158,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1765,Z6158,Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z6872,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z303 8),Z4155,Z7647,(R u8 Z303 8)⟩,⟨Z1155,Z5475,Z1155,Z1155⟩,⟨Z1961,Z6368,Z1961,Z1961⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7070 u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z508,(R (R Z4498 u56 56) u120 120),Z7815,Z508⟩,⟨Z1374,(R (R Z5694 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u108 Z2173 108),Z6584,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3211,Z7203,Z3211,Z3211⟩⟩,⟨⟨Z693,Z4957,Z693,Z693⟩,⟨(R u29 Z1507 29),Z5980,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6770,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3498,Z7353,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,Z7501,(R u65 Z116 65)⟩,⟨(R u84 Z1028 84),Z5237,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1824,Z6200,Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R Z6917 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z360 8),Z4211,Z7692,(R u8 Z360 8)⟩,⟨Z1193,Z5526,Z1193,Z1193⟩,⟨(R u103 Z2007 103),Z6426,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2946,Z7089,Z2946,Z2946⟩⟩,⟨⟨Z544,(R Z4547 u126 126),Z544,Z544⟩,⟨Z1413,(R (R Z5743 u56 56) u120 120),Z1413,Z1413⟩,⟨(R Z2214 u44 44),Z6674,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u64 Z3280 64),Z7245,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z750,Z5012,Z750,Z750⟩,⟨(R u29 Z1567 29),Z6016,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),(R Z6791 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3570,(R Z7398 u80 80),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7426 u80 80),(R u65 Z22 65)⟩,⟨(R u8 Z794 8),(R (R Z5069 u56 56) u120 120),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R Z1653 u80 80),Z6068,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u64 Z2455 64),Z6823,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z194,Z4055,Z7543,Z194⟩,⟨Z1091,(R (R Z5294 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1857,Z6284,Z1857,Z1857⟩,⟨Z2626,Z6974,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4354 u56 56) u120 120),Z7739,(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),Z5597,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2048 8),Z6484,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z3042,Z7137,Z3042,Z3042⟩⟩,⟨⟨Z576,(R (R Z4660 u56 56) u120 120),Z576,Z576⟩,⟨(R u29 Z1468 29),(R Z5800 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2279 108),Z6736,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3395,(R Z7295 u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R Z7447 u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z920 84),(R Z5125 u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1725,Z6120,Z1725,Z1725⟩,⟨(R u113 Z2514 113),Z6850,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z283,(R Z4115 u126 126),Z7609,Z283⟩,⟨Z1135,Z5438,Z1135,Z1135⟩,⟨Z1927,(R Z6334 u80 80),Z1927,Z1927⟩,⟨Z2754,Z7029,Z2754,Z2754⟩⟩,⟨⟨Z486,(R (R Z4454 u56 56) u120 120),Z7782,Z486⟩,⟨Z1353,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1353,Z1353⟩,⟨Z2136,Z6546,Z2136,Z2136⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7183,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4731 u126 126),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1494 93),Z5956,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6755,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,Z7318,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z87,Z3773,(R Z7476 u80 80),Z87⟩,⟨(R u84 Z1016 84),(R Z5176 u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1788 u39 39),Z6172,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2532 49),Z6878,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4167,Z7654,(R u103 Z341 103)⟩,⟨Z1167,(R (R Z5495 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1967,Z6380,Z1967,Z1967⟩,⟨Z2831,(R Z7074 u80 80),Z2831,Z2831⟩⟩,⟨⟨Z512,Z4511,Z7840,Z512⟩,⟨Z1389,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1389,Z1389⟩,⟨(R u108 Z2177 108),Z6596,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3258 u128 128),Z7227,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z715,Z4969,Z715,Z715⟩,⟨(R u93 Z1527 93),Z5988,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),Z6777,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3505,Z7360,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,Z7506,(R u65 Z126 65)⟩,⟨(R u84 Z1032 84),Z5246,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1831,Z6214,Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R Z6933 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z364 8),Z4227,Z7699,(R u8 Z364 8)⟩,⟨Z1201,Z5532,Z1201,Z1201⟩,⟨(R u103 Z2012 103),Z6440,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2965,Z7107,Z2965,Z2965⟩⟩,⟨⟨Z555,Z4556,Z555,Z555⟩,⟨(R u60 Z1420 60),(R Z5752 u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2220 108),Z6696,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3318,Z7255,Z3318,Z3318⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5017 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),Z6024,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z6796,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3581,(R Z7402 u80 80),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R Z7431 u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5089,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6082,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6830,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z4078,Z7555,(R u65 Z227 65)⟩,⟨Z1108,(R (R Z5303 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u108 Z1861 108),(R Z6300 u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u84 Z2664 84),Z6983,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z441 65),Z4366,Z7745,(R u65 Z441 65)⟩,⟨Z1318,Z5610,Z1318,Z1318⟩,⟨(R u103 Z2061 103),Z6500,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z3047 u124 124),Z7146,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4679 u56 56) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1477 29),(R (R Z5813 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2290 108),Z6742,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3422,(R Z7299 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7453 u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z924 84),Z5139,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1749,Z6134,Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z6854,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z293,Z4130,Z7625,Z293⟩,⟨Z1142,(R (R Z5450 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1943,(R Z6343 u80 80),Z1943,Z1943⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7053 u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z497,Z4466,Z7789,Z497⟩,⟨Z1357,(R (R Z5659 u56 56) u120 120),Z1357,Z1357⟩,⟨(R Z2159 u44 44),Z6554,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7190 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4911,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),Z5964,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6760,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3465,Z7335,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R Z7484 u80 80),(R u1 Z91 1)⟩,⟨(R u84 Z1020 84),(R (R (R Z5188 u56 56) u120 120) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u103 Z1798 103),Z6182,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2552 113),Z6887,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4182 u126 126),Z7664,(R u103 Z346 103)⟩,⟨Z1172,(R (R (R Z5504 u56 56) u120 120) u126 126),Z1172,Z1172⟩,⟨Z1971,Z6404,Z1971,Z1971⟩,⟨(R u49 Z2895 49),(R Z7079 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z522,Z4526,Z522,Z522⟩,⟨Z1396,(R (R Z5713 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2182,Z6612,Z2182,Z2182⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7232,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4981,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z5996,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),(R Z6782 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3536,Z7371,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,Z7513,(R u65 Z130 65)⟩,⟨(R u84 Z1036 84),Z5253,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1845,(R Z6234 u80 80),Z1845,Z1845⟩,⟨(R u49 Z2590 49),(R Z6937 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z368 8),(R Z4246 u126 126),Z7706,(R u8 Z368 8)⟩,⟨(R u8 Z1215 8),(R Z5549 u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 Z2019 103),Z6454,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7112,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z560,(R (R Z4576 u56 56) u120 120),Z560,Z560⟩,⟨(R u60 Z1432 60),Z5760,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u108 Z2225 108),Z6717,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3328,Z7263,Z3328,Z3328⟩⟩,⟨⟨Z780,(R (R Z5038 u56 56) u120 120),Z780,Z780⟩,⟨(R u93 Z1591 93),Z6038,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z6802,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3593,(R Z7408 u80 80),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3671,(R Z7436 u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5096,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6096,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6836,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z4088,Z7580,Z247⟩,⟨Z1116,(R (R Z5309 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1867,(R Z6310 u80 80),Z1867,Z1867⟩,⟨(R u49 Z2682 49),Z7001,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,(R (R Z4406 u56 56) u120 120),Z7760,Z459⟩,⟨Z1327,(R (R Z5621 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z6514,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3051,Z7164,Z3051,Z3051⟩⟩,⟨⟨Z594,(R (R Z4695 u56 56) u120 120),Z594,Z594⟩,⟨(R u93 Z1486 93),(R (R Z5853 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z6746,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3434,(R Z7305 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R Z7458 u80 80),(R u65 Z64 65)⟩,⟨Z936,Z5147,Z936,Z936⟩,⟨Z1760,Z6148,Z1760,Z1760⟩,⟨(R u49 Z2523 49),Z6860,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z297 u72 72),Z4146,Z7640,(R Z297 u72 72)⟩,⟨Z1146,Z5464,Z1146,Z1146⟩,⟨Z1954,Z6356,Z1954,Z1954⟩,⟨(R Z2785 u126 126),Z7059,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z504,Z4474,Z7806,Z504⟩,⟨Z1362,(R (R Z5668 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u108 Z2165 108),Z6572,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7196 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4927,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5972 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6766,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3491,Z7343,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,Z7491,(R u1 Z102 1)⟩,⟨(R u84 Z1024 84),Z5213,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1818,Z6192,Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z6896,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4194,Z7685,(R u8 Z356 8)⟩,⟨Z1180,Z5520,Z1180,Z1180⟩,⟨Z1975,Z6414,Z1975,Z1975⟩,⟨(R u113 Z2928 113),Z7084,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z536,(R (R Z4538 u56 56) u120 120),Z536,Z536⟩,⟨Z1409,Z5737,Z1409,Z1409⟩,⟨(R Z2210 u44 44),Z6656,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7239,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z745,(R (R Z4998 u56 56) u120 120),Z745,Z745⟩,⟨(R u29 Z1555 29),Z6008,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),(R Z6787 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3547,Z7383,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3878,Z7522,(R u8 Z159 8)⟩,⟨(R u84 Z1040 84),Z5261,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u108 Z1849 108),Z6248,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2604 113),(R Z6943 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4316,Z7718,(R u8 Z372 8)⟩,⟨(R u84 Z1232 84),Z5576,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2025 103),Z6462,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7118,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z564,Z4595,Z564,Z564⟩,⟨(R u84 Z1444 84),(R (R Z5775 u56 56) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2235,Z6726,Z2235,Z2235⟩,⟨Z3339,Z7270,Z3339,Z3339⟩⟩,⟨⟨Z784,(R (R (R Z5052 u56 56) u120 120) u126 126),Z784,Z784⟩,⟨(R u93 Z1595 93),Z6050,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6809,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3613,(R Z7413 u80 80),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7423 u80 80),(R u65 Z19 65)⟩,⟨Z790,Z5064,Z790,Z790⟩,⟨(R u64 Z1626 64),Z6062,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 Z2424 109),Z6819,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3887,Z7536,(R u84 Z183 84)⟩,⟨(R u93 Z1076 93),(R Z5275 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z6272,Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6953,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z378 8),Z4332,Z7735,(R u8 Z378 8)⟩,⟨(R u93 Z1281 93),Z5587,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,Z6476,Z2030,Z2030⟩,⟨Z3018,Z7132,Z3018,Z3018⟩⟩,⟨⟨Z570,Z4619,Z570,Z570⟩,⟨(R u84 Z1453 84),(R (R Z5785 u56 56) u120 120),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2273 108),(R Z6733 u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3359,Z7290,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R Z7442 u80 80),(R u1 Z36 1)⟩,⟨(R Z906 u20 20),Z5118,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6112 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6845,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z267,(R (R Z4107 u56 56) u120 120),Z7597,Z267⟩,⟨Z1128,Z5433,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6326 u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,Z7014,Z2731,Z2731⟩⟩,⟨⟨Z475,Z4426,Z7772,Z475⟩,⟨Z1347,(R (R Z5639 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z6534,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7177,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z605,(R (R Z4718 u56 56) u120 120),Z605,Z605⟩,⟨(R u93 Z1491 93),(R Z5868 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z6752,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3455,Z7311,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R Z7465 u80 80),(R u65 Z69 65)⟩,⟨(R Z960 u20 20),Z5159,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1773,Z6160,Z1773,Z1773⟩,⟨(R u49 Z2529 49),Z6874,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z306 8),Z4156,Z7649,(R u8 Z306 8)⟩,⟨Z1158,(R (R Z5477 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1962,Z6370,Z1962,Z1962⟩,⟨(R u103 Z2827 103),(R Z7071 u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z509,(R (R Z4500 u56 56) u120 120),Z7833,Z509⟩,⟨Z1380,(R (R Z5698 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u108 Z2174 108),Z6586,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u64 Z3216 64),Z7205,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z694,Z4961,Z694,Z694⟩,⟨(R u29 Z1508 29),Z5982,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6773,Z2329,Z2329⟩,⟨Z3500,Z7354,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,Z7502,(R u65 Z117 65)⟩,⟨(R u84 Z1029 84),Z5240,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1825,Z6202,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6927,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z361 8),Z4212,Z7694,(R u8 Z361 8)⟩,⟨Z1195,(R (R Z5528 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u103 Z2008 103),Z6428,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u60 Z2958 60),Z7092,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z545,Z4550,Z545,Z545⟩,⟨Z1416,(R Z5745 u126 126),Z1416,Z1416⟩,⟨(R u108 Z2217 108),Z6678,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7249,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R Z771 u80 80),Z5014,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1568 29),Z6018,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6793,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3572,(R Z7399 u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7428 u80 80),(R u65 Z23 65)⟩,⟨(R u8 Z795 8),(R Z5071 u126 126),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1654 u128 128),Z6070,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2457 u44 44),Z6824,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R u1 Z195 1),Z4062,Z7544,(R u1 Z195 1)⟩,⟨Z1095,(R Z5296 u126 126),Z1095,Z1095⟩,⟨(R u108 Z1858 108),Z6288,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2628,Z6976,Z2628,Z2628⟩⟩,⟨⟨Z429,(R (R Z4356 u56 56) u120 120),Z7742,Z429⟩,⟨Z1304,Z5601,Z1304,Z1304⟩,⟨(R (R Z2051 u39 39) u56 56),Z6486,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z3043,Z7140,Z3043,Z3043⟩⟩,⟨⟨Z577,(R Z4666 u126 126),Z577,Z577⟩,⟨(R u29 Z1473 29),(R (R Z5803 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2281 108),Z6737,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3401,(R Z7296 u80 80),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R Z7448 u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z921 84),Z5132,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1735,Z6122,Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6851,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,Z4119,Z7618,Z290⟩,⟨Z1137,(R (R Z5439 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1936,(R Z6340 u80 80),Z1936,Z1936⟩,⟨(R Z2757 u56 56),Z7031,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z491,(R (R Z4456 u56 56) u120 120),Z7784,Z491⟩,⟨Z1354,(R (R Z5649 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2156,Z6548,Z2156,Z2156⟩,⟨(R u60 Z3067 60),Z7186,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4904,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1495 93),Z5958,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6756,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3462,Z7323,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R Z7477 u80 80),Z88⟩,⟨(R u84 Z1017 84),(R (R Z5179 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1789,(R Z6174 u80 80),Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6879,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4174 u56 56) u120 120),Z7655,(R u103 Z342 103)⟩,⟨Z1169,(R (R Z5499 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1968,Z6382,Z1968,Z1968⟩,⟨(R u103 Z2833 103),(R Z7076 u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z516,Z4512,Z7843,Z516⟩,⟨Z1392,(R (R Z5704 u56 56) u120 120),Z1392,Z1392⟩,⟨(R u108 Z2178 108),Z6606,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3260 u128 128),Z7228,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4975 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),Z5990,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R Z6779 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3506,Z7362,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,Z7509,(R u65 Z127 65)⟩,⟨(R u84 Z1033 84),Z5247,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1834,Z6218,Z1834,Z1834⟩,⟨(R u49 Z2587 49),(R Z6934 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4238 u56 56) u120 120),Z7700,(R u8 Z365 8)⟩,⟨Z1203,(R (R Z5538 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u103 Z2013 103),Z6444,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2971,Z7108,Z2971,Z2971⟩⟩,⟨⟨Z556,Z4563,Z556,Z556⟩,⟨(R u60 Z1423 60),Z5754,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2222 108),Z6704,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3319,Z7257,Z3319,Z3319⟩⟩,⟨⟨Z776,(R Z5019 u126 126),Z776,Z776⟩,⟨(R u93 Z1582 93),Z6030,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),Z6797,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3585,(R Z7403 u80 80),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7432 u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5091,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6086,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2495 49),Z6831,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4079,Z7559,(R u65 Z232 65)⟩,⟨Z1111,(R Z5305 u126 126),Z1111,Z1111⟩,⟨(R u108 Z1862 108),(R Z6302 u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2670 84),Z6984,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z446 65),Z4368,Z7746,(R u65 Z446 65)⟩,⟨Z1321,(R (R Z5613 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2067,Z6502,Z2067,Z2067⟩,⟨(R Z3048 u124 124),Z7147,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4687 u126 126),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u29 Z1483 29),(R Z5816 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u108 Z2292 108) u124 124),Z6743,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨Z3427,(R Z7301 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R Z7455 u80 80),(R u1 Z45 1)⟩,⟨Z926,Z5141,Z926,Z926⟩,⟨Z1755,Z6136,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6857,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4132,Z7633,(R Z294 u72 72)⟩,⟨Z1143,Z5455,Z1143,Z1143⟩,⟨Z1946,(R Z6344 u80 80),Z1946,Z1946⟩,⟨(R (R Z2782 u120 120) u126 126),Z7054,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z498,Z4467,Z7794,Z498⟩,⟨Z1358,(R Z5661 u126 126),Z1358,Z1358⟩,⟨(R Z2160 u44 44),Z6560,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7191 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4916,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),Z5966,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6761,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3467,Z7337,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R Z7486 u80 80),(R u1 Z92 1)⟩,⟨(R u84 Z1021 84),(R (R Z5189 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u103 Z1808 103),Z6184,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),Z6889,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4183 u126 126),Z7676,(R Z347 u72 72)⟩,⟨Z1173,(R (R Z5505 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1972,Z6408,Z1972,Z1972⟩,⟨Z2916,(R Z7080 u80 80),Z2916,Z2916⟩⟩,⟨⟨Z531,Z4527,Z531,Z531⟩,⟨Z1406,(R (R Z5721 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2187,Z6614,Z2187,Z2187⟩,⟨(R u64 Z3267 64),Z7233,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z722,(R (R Z4987 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1534 93),Z5998,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2337 45),(R Z6783 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3540,Z7372,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z7514,Z139⟩,⟨(R u84 Z1037 84),(R (R Z5254 u56 56) u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u108 Z1846 108),Z6238,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2591 49),(R Z6938 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4247 u126 126),Z7707,(R u8 Z369 8)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5555 u56 56) u120 120),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u103 Z2021 103),Z6456,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7113,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z561,(R Z4583 u126 126),Z561,Z561⟩,⟨(R Z1434 u20 20),(R (R Z5770 u56 56) u120 120),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2229,Z6719,Z2229,Z2229⟩,⟨Z3333,Z7266,Z3333,Z3333⟩⟩,⟨⟨Z781,(R (R Z5043 u56 56) u120 120),Z781,Z781⟩,⟨(R u93 Z1592 93),(R Z6042 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6803,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3594,(R Z7409 u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3672,(R Z7438 u80 80),(R u65 Z31 65)⟩,⟨Z883,Z5097,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6102,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6839,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4094,Z7583,(R u8 Z249 8)⟩,⟨Z1119,(R Z5312 u126 126),Z1119,Z1119⟩,⟨Z1871,(R Z6312 u80 80),Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z7007,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z460,(R (R Z4408 u56 56) u120 120),Z7761,Z460⟩,⟨Z1328,Z5632,Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z6516,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7165,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4702 u126 126),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1487 93),(R (R (R Z5858 u56 56) u120 120) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z6748,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3437,Z7307,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R Z7459 u80 80),(R u65 Z65 65)⟩,⟨Z954,Z5148,Z954,Z954⟩,⟨Z1761,Z6150,Z1761,Z1761⟩,⟨(R u49 Z2524 49),Z6861,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,Z4147,Z7643,Z298⟩,⟨Z1147,(R (R Z5469 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1956,Z6358,Z1956,Z1956⟩,⟨(R (R Z2786 u120 120) u126 126),Z7066,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z505,Z4476,Z7808,Z505⟩,⟨Z1368,Z5671,Z1368,Z1368⟩,⟨(R u108 Z2166 108),Z6578,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7197 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z671,Z4932,Z671,Z671⟩,⟨(R u29 Z1503 29),Z5974,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),Z6767,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3493,Z7344,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,Z7492,(R u1 Z103 1)⟩,⟨(R u84 Z1025 84),(R (R Z5218 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1819,Z6194,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R Z6902 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4196,Z7688,(R u8 Z357 8)⟩,⟨Z1181,Z5521,Z1181,Z1181⟩,⟨Z1976,Z6416,Z1976,Z1976⟩,⟨(R u113 Z2933 113),Z7085,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z539,(R (R Z4539 u56 56) u120 120),Z539,Z539⟩,⟨Z1410,(R (R Z5739 u56 56) u120 120),Z1410,Z1410⟩,⟨(R Z2211 u44 44),Z6660,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 Z3274 64),Z7240,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z746,Z5001,Z746,Z746⟩,⟨(R u29 Z1556 29),Z6010,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2357 109),(R Z6788 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3563,Z7386,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3879,Z7523,(R Z165 u20 20)⟩,⟨(R u84 Z1041 84),(R (R Z5264 u56 56) u120 120),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1850,Z6252,Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z6944 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z373 8),Z4318,Z7721,(R u8 Z373 8)⟩,⟨(R u84 Z1238 84),(R (R Z5577 u56 56) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2026 103),Z6464,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2999,Z7119,Z2999,Z2999⟩⟩,⟨⟨Z565,Z4599,Z565,Z565⟩,⟨Z1445,(R Z5777 u126 126),Z1445,Z1445⟩,⟨Z2241,Z6728,Z2241,Z2241⟩,⟨Z3341,Z7278,Z3341,Z3341⟩⟩,⟨⟨(R u8 Z785 8),(R (R Z5053 u56 56) u120 120),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1604,Z6052,Z1604,Z1604⟩,⟨(R u109 Z2420 109),Z6810,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3614,(R Z7414 u80 80),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31917 ok31917)
