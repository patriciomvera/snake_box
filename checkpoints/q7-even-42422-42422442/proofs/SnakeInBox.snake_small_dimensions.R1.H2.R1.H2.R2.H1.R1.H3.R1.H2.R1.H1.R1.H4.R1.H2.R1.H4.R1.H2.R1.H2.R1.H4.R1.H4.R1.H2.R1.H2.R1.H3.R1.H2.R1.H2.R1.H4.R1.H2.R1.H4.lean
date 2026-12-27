import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s21339 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900814488306475052) (lf 57349) (lf 57349)) (node (lf 134153036538034) (lf 9298077842039919706156) (lf 134153036538034) (lf 134153036538034)) (node (lf 2040009) (lf 1044942872669356040) (lf 2040009) (lf 2040009)) (lf 1040507)) (node (node (lf 5167751181) (lf 954870336271843392) (lf 5167751181) (lf 5167751181)) (node (lf 8389107757) (lf 7527172400960118521908) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 6125057700878335901710) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 15101075601) (lf 9150341744470226436112) (lf 15101075601) (lf 15101075601)) (node (lf 1035945575395639430) (lf 9298167936022699835476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 1062940778772758566) (lf 7315742763) (lf 7315742763)) (lf 3506497)) (node (node (lf 24741897609229) (lf 9150593946049359642640) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 140754334285892) (lf 1712209) (lf 1712209)) (node (lf 68727329300565) (lf 1153056758496673872) (lf 68727329300565) (lf 68727329300565)) (lf 3506557))) (node (node (node (lf 1597587) (lf 864786790262095907) (lf 1597587) (lf 1597587)) (node (lf 135801968418983) (lf 7084360467899201519662) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 140751447654408) (lf 1728715) (lf 1728715)) (lf 1720444884832141374)) (node (node (lf 3154239495) (lf 918844288233209928) (lf 3154239495) (lf 3154239495)) (node (lf 516143) (lf 8265060179407863906358) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 7674737325460087685134) (lf 7852564549) (lf 7852564549)) (lf 3359007)) (node (node (lf 99517413499013) (lf 6715398548333900709904) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638012103) (lf 114359611817992) (lf 15638012103) (lf 15638012103)) (node (lf 15906676941) (lf 1044943972181000248) (lf 15906676941) (lf 15906676941)) (lf 3391829)) (node (node (lf 11142328850567594852366) (lf 8265006128515753967656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027399313) (lf 1130538762238869612) (lf 14027399313) (lf 14027399313)) (lf 9298276040563618513108) (lf 783715955024183312))) (node (node (node (lf 107763146522757) (lf 918841538447507508) (lf 107763146522757) (lf 107763146522757)) (node (lf 66524816023593) (lf 9371810776238875213870) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980386013) (lf 7305550241306580729868) (lf 16980386013) (lf 16980386013)) (lf 17249067233)) (node (node (lf 1225023080250834952) (lf 1117004870861127756) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1581245) (lf 9371846814931498893376) (lf 1581245) (lf 1581245)) (node (lf 7047274535) (lf 1044949469739221014) (lf 7047274535) (lf 7047274535)) (lf 3326247)) (node (node (lf 127005875314855) (lf 8264952072126085890064) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388872717) (lf 85221681070094) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 9002902928456405270596) (lf 140203773485231) (lf 140203773485231)) (lf 3440993)) (node (node (lf 1417361) (lf 7895990184446622285868) (lf 1417361) (lf 1417361)) (node (lf 12544200348022960848916) (lf 936826793187459080) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140204444672215) (lf 954842291477438480))) (node (node (node (lf 9740205152082650513412) (lf 963870381587324982) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564851) (lf 9371909855430677545006) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 7674593209172499939340) (lf 1843421) (lf 1843421)) (lf 3293443)) (node (node (lf 10182981059645083369476) (lf 1117015860944044067) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 117111747322053) (lf 7822338331533634011208) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 8560172045895129923620) (lf 1908841) (lf 1908841)) (lf 3506485)) (node (node (lf 57728185999397) (lf 8265042144118633463824) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886822541) (lf 1062940781927301158) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105553) (lf 9076734941847163109446) (lf 2105553) (lf 2105553)) (lf 3482023)) (node (node (lf 8929043885775664726162) (lf 8264961094718503436332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951430) (lf 1062939679260966920) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 66528440393833) (lf 774711505823563816)))) (node (node (node (node (lf 548883) (lf 954870334929666092) (lf 548883) (lf 548883)) (node (lf 1499191) (lf 9298113870836938735660) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 1107993268392067080) (lf 1007709) (lf 1007709)) (lf 2056427)) (node (node (lf 774698310208405636) (lf 1008911880586788928) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12685058221) (lf 8265096207105371308084) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 1153011674090078222) (lf 1925315) (lf 1925315)) (lf 3195157)) (node (node (lf 352291) (lf 6641602564839673528336) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 9298167937122211463254) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1153030367398641702) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227973)) (node (node (lf 11068532865973856059428) (lf 9372062961325334003728) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6510223433) (lf 140754334302278) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028083) (lf 9076870070726705397868) (lf 139104933028083) (lf 139104933028083)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 954870335063883822) (lf 1409359877) (lf 1409359877)) (node (lf 135252212596902) (lf 7822239238048180518958) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810525) (lf 140753058463752) (lf 1810525) (lf 1810525)) (lf 9445881521099734106334)) (node (node (lf 783705509597364358) (lf 1008916280780783688) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 17114341567) (lf 9150539923744552026166) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 1153049057485979662) (lf 15638241477) (lf 15638241477)) (lf 3490079)) (node (node (lf 8412490009117514285188) (lf 7822203192758487072784) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249747652) (lf 130852286480392) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590605) (lf 1098992666072973368) (lf 139104127590605) (lf 139104127590605)) (lf 3359063)) (node (node (lf 131403384938639) (lf 8265060171711282511912) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 747674506507681800) (lf 5839167571) (lf 5839167571)) (lf 9298262528114529304756) (lf 810727102260609040))) (node (node (node (lf 2617319431) (lf 1008905283517022260) (lf 2617319431) (lf 2617319431)) (node (lf 499755) (lf 9150485876150976970798) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 9076437672385918910476) (lf 15101321431) (lf 15101321431)) (lf 141304224751841)) (node (node (lf 1187983) (lf 1008922871206674499) (lf 1187983) (lf 1187983)) (node (lf 581699) (lf 8265096213702441074752) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 7674593222366639472676) (lf 7986798631) (lf 7986798631)) (lf 3457325)) (node (node (lf 8486322024707362447522) (lf 7084369458605781860368) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827885064449117683724) (lf 140747891392526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17248936169) (lf 8707800059272789360708) (lf 17248936169) (lf 17248936169)) (lf 3539297)) (node (node (lf 1581201) (lf 9371729710346070769708) (lf 1581201) (lf 1581201)) (node (lf 14832804037) (lf 140747017928712) (lf 14832804037) (lf 14832804037)) (lf 140204310421719) (lf 1008895936393117712))) (node (node (node (lf 5033287691) (lf 1116992774085738550) (lf 5033287691) (lf 5033287691)) (node (lf 1466523) (lf 9298276001523035996206) (lf 1466523) (lf 1466523)) (node (lf 2105569) (lf 7674728317161321299980) (lf 2105569) (lf 2105569)) (lf 3449251)) (node (node (lf 1269907) (lf 1135030259721961539) (lf 1269907) (lf 1269907)) (node (lf 7822338331541218279556) (lf 8265105225299742343240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 8560226089090658467876) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178809)) (node (node (lf 128104447402149) (lf 7822338300747308433424) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132620) (lf 129752774836280) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679219) (lf 9076861042636729712710) (lf 7852679219) (lf 7852679219)) (lf 3252619)) (node (node (lf 64324987412517) (lf 7527136367765052981292) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101255881) (lf 1044926379994693640) (lf 15101255881) (lf 15101255881)) (lf 1693419988264583272) (lf 864783498371137576)))) (node (node (node (node (lf 1335429) (lf 1116987273641484332) (lf 1335429) (lf 1335429)) (node (lf 65424767508503) (lf 9298122878036193493036) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 1098987168514752520) (lf 1827037) (lf 1827037)) (lf 14020088513050138345532)) (node (node (lf 918828891447050372) (lf 1116998268757762112) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 9002758783581515202574) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293463)) (node (node (lf 1400995) (lf 7527046280379342618640) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 9372081019704308629600) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792429613) (lf 1153049059096592422) (lf 68726792429613) (lf 68726792429613)) (lf 3375437)) (node (node (lf 11611185293) (lf 8264925063722461151272) (lf 11611185293) (lf 11611185293)) (node (lf 44535388905489) (lf 140751448268880) (lf 44535388905489) (lf 44535388905489)) (lf 139104933028069) (lf 3539327))) (node (node (node (lf 2483134469) (lf 1116988373152940067) (lf 2483134469) (lf 2483134469)) (node (lf 31339772813353) (lf 9371765740242601426990) (lf 31339772813353) (lf 31339772813353)) (node (lf 794717) (lf 140753326931976) (lf 794717) (lf 794717)) (lf 9408965512754617893054)) (node (node (lf 1187857) (lf 1135017070347386952) (lf 1187857) (lf 1187857)) (node (lf 1581121) (lf 9371954895824997842998) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1108015258624950292) (lf 15906676901) (lf 15906676901)) (lf 3227941)) (node (node (lf 30239724216359) (lf 9297942718657935556624) (lf 30239724216359) (lf 30239724216359)) (node (lf 614411) (lf 882790748511567884) (lf 614411) (lf 614411)) (node (lf 1957999) (lf 1099005860212703288) (lf 1957999) (lf 1957999)) (lf 3359067)) (node (node (lf 1433769) (lf 9150593959243499175976) (lf 1433769) (lf 1433769)) (node (lf 14295916691) (lf 936825693675814920) (lf 14295916691) (lf 14295916691)) (lf 69827109511223) (lf 864780748316999696))) (node (node (node (lf 4765048839) (lf 1144013269854871604) (lf 4765048839) (lf 4765048839)) (node (lf 1007679) (lf 8265060175009817395246) (lf 1007679) (lf 1007679)) (node (lf 193520556802128) (lf 6125057699778824273932) (lf 193520556802128) (lf 193520556802128)) (lf 17249018049)) (node (node (lf 5570207763) (lf 1144030862041055299) (lf 5570207763) (lf 5570207763)) (node (lf 1630403) (lf 9150548936441364922432) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 891802890870915108) (lf 15638257863) (lf 15638257863)) (lf 3457327)) (node (node (lf 1384489) (lf 9371765723749927010320) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 747687708499165220) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105583) (lf 8707908145663846449220) (lf 2105583) (lf 2105583)) (lf 3178857)) (node (node (lf 3691405331) (lf 7822230229749414133804) (lf 3691405331) (lf 3691405331)) (node (lf 65426781003799) (lf 114354578178056) (lf 65426781003799) (lf 65426781003799)) (lf 140204310192311) (lf 1116971880478695440))) (node (node (node (lf 1140957195) (lf 1144014369366499382) (lf 1140957195) (lf 1140957195)) (node (lf 4362575925) (lf 9150404814656219037748) (lf 4362575925) (lf 4362575925)) (node (lf 942147) (lf 1153030365653811212) (lf 942147) (lf 942147)) (lf 3383707)) (node (node (lf 156136825651212) (lf 1144037463741677664) (lf 156136825651212) (lf 156136825651212)) (node (lf 1630279) (lf 8265096220299510841420) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 9076734923155465437220) (lf 15638257833) (lf 15638257833)) (lf 3391803)) (node (node (lf 3154485291) (lf 7896161305839299887120) (lf 3154485291) (lf 3154485291)) (node (lf 7449747527) (lf 17181925432) (lf 7449747527) (lf 7449747527)) (node (lf 9224480056519836713138) (lf 8707908152260916215888) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3449251)) (node (node (lf 64325255864341) (lf 7896107278036934131756) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040023) (lf 108856349229064) (lf 2040023) (lf 2040023)) (lf 136905775554793) (lf 1008898681950502947)))) (node (node (node (node (lf 1335431) (lf 1144008874291871788) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407855638) (lf 9371954890327439704108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 1062963868517138440) (lf 1810587) (lf 1810587)) (lf 9445872513900345000124)) (node (node (lf 139279) (lf 1135014321366990912) (lf 139279) (lf 139279)) (node (lf 8523358271) (lf 8265006136212335362102) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 1044913185855307790) (lf 7047258181) (lf 7047258181)) (lf 3440925)) (node (node (lf 88255274378863047984037892) (lf 9150359758868735950864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 85221680726024) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726093) (lf 1044942872669356088) (lf 15906726093) (lf 15906726093)) (lf 3359055)) (node (node (lf 1433647) (lf 8264961092519480180776) (lf 1433647) (lf 1433647)) (node (lf 114912724066449) (lf 1071984265065775208) (lf 114912724066449) (lf 114912724066449)) (lf 136905641074869) (lf 878294295977984016))) (node (node (node (lf 4630814725) (lf 864790095440904244) (lf 4630814725) (lf 4630814725)) (node (lf 66524279136297) (lf 7896071250339426730030) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369933) (lf 639588114377064460) (lf 8389369933) (lf 8389369933)) (lf 141304359002305)) (node (node (lf 44531361882121) (lf 1008918473160097827) (lf 44531361882121) (lf 44531361882121)) (node (lf 175926223028284) (lf 7896107289032050409536) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 891820483057057814) (lf 1892455) (lf 1892455)) (lf 3162407)) (node (node (lf 88859811084653856798556166) (lf 7379508356586416799760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 1062934733606715404) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 140753863868472) (lf 16040943791) (lf 16040943791)) (lf 3539291)) (node (node (lf 12953428137) (lf 6641611587432091074604) (lf 12953428137) (lf 12953428137)) (node (lf 1744981) (lf 738668406630367240) (lf 1744981) (lf 1744981)) (lf 113038991888536552793096246) (lf 900827137522073616))) (node (node (node (lf 40134926016521) (lf 900827140072210486) (lf 40134926016521) (lf 40134926016521)) (node (lf 1548467) (lf 9298113871936450363438) (lf 1548467) (lf 1548467)) (node (lf 23623114832) (lf 8781388846397831544844) (lf 23623114832) (lf 23623114832)) (lf 3195139)) (node (node (lf 5704425491) (lf 1117010366271782998) (lf 5704425491) (lf 5704425491)) (node (lf 46734412161093) (lf 9298167925027583557696) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 1071946878650089508) (lf 16040911015) (lf 16040911015)) (lf 3326259)) (node (node (lf 31338833174537) (lf 9150449830861283524624) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510062301381) (lf 140748495478820) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941713) (lf 1153055658179723332) (lf 1941713) (lf 1941713)) (lf 3342697)) (node (node (lf 12148170899) (lf 9297969755648862617644) (lf 12148170899) (lf 12148170899)) (node (lf 1540295949585891350) (lf 90163711868936) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 9372063017957968232630) (lf 1135014318145765392))) (node (node (node (lf 5167521805) (lf 918839888039215168) (lf 5167521805) (lf 5167521805)) (node (lf 4094074925) (lf 7896071253637961613364) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 1153035863212032012) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 19193643022) (lf 1144052854756982908) (lf 19193643022) (lf 19193643022)) (node (lf 1035945575462789314) (lf 9298167931624653324364) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16712016041) (lf 9076861023945032040484) (lf 16712016041) (lf 16712016041)) (lf 3350935)) (node (node (lf 11745452171) (lf 9371900831738748370960) (lf 11745452171) (lf 11745452171)) (node (lf 5033746447) (lf 1098986071620747332) (lf 5033746447) (lf 5033746447)) (node (lf 68727329415221) (lf 9076861048134287851600) (lf 68727329415221) (lf 68727329415221)) (lf 3391869)) (node (node (lf 93091568025198314593337364) (lf 7822338316140471222316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1745097) (lf 135247849521160) (lf 1745097) (lf 1745097)) (lf 16712114409) (lf 1144021519011135528))))) (node (node (node (node (node (lf 155653) (lf 900827139401121836) (lf 155653) (lf 155653)) (node (lf 134152566751396) (lf 9371864818334892130348) (lf 134152566751396) (lf 134152566751396)) (node (lf 1117015867253227720) (lf 1062957271447273480) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2072827)) (node (node (lf 81000834017446539126980612) (lf 963875884313002048) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1024061) (lf 8265042163909842763828) (lf 1024061) (lf 1024061)) (node (lf 1892547) (lf 738668407972724750) (lf 1892547) (lf 1892547)) (lf 3375377)) (node (node (lf 15033958544) (lf 9297915697060171284496) (lf 15033958544) (lf 15033958544)) (node (lf 1646665) (lf 9371954912317672259668) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 140748628885542) (lf 16040960235) (lf 16040960235)) (lf 3522881)) (node (node (lf 59926403964941) (lf 9298167898639304491024) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436448841) (lf 1062958374113345606) (lf 5436448841) (lf 5436448841)) (node (lf 68727329300533) (lf 9076861061328427384936) (lf 68727329300533) (lf 68727329300533)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 864786796906020910) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104465887019174) (lf 8264952088618760306734) (lf 104465887019174) (lf 104465887019174)) (node (lf 1728667) (lf 1062977062656868360) (lf 1728667) (lf 1728667)) (lf 1720444884832075838)) (node (node (lf 385039) (lf 954873077803057219) (lf 385039) (lf 385039)) (node (lf 8523341871) (lf 9150503894947532996662) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 9002947934765865107470) (lf 7852564517) (lf 7852564517)) (lf 3408159)) (node (node (lf 125906229502117) (lf 7084333429808762830864) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 127553751547912) (lf 14027399365) (lf 14027399365)) (node (lf 16980484301) (lf 1107994367903711288) (lf 16980484301) (lf 16980484301)) (lf 3424597)) (node (node (lf 11745419407) (lf 7896107275837910876200) (lf 11745419407) (lf 11745419407)) (node (lf 15101206673) (lf 140753327317100) (lf 15101206673) (lf 15101206673)) (lf 9298276040563618513076) (lf 783705504496336912))) (node (node (node (lf 1105927) (lf 954862082686738484) (lf 1105927) (lf 1105927)) (node (lf 11511308765289750364200) (lf 7527172397661583638574) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14832804045) (lf 7674485122781442850828) (lf 14832804045) (lf 14832804045)) (lf 17249067201)) (node (node (lf 9731956877) (lf 1135019269370642508) (lf 9731956877) (lf 9731956877)) (node (lf 2105537) (lf 7896125303430559924288) (lf 2105537) (lf 2105537)) (node (lf 7986864231) (lf 1098992666072973334) (lf 7986864231) (lf 7986864231)) (lf 3162411)) (node (node (lf 100617059360903) (lf 9150395787665754980368) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162573) (lf 936833944174329870) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 9076689904751377694788) (lf 140203773452463) (lf 140203773452463)) (lf 3473761)) (node (node (lf 12953395345) (lf 8264925065921484406828) (lf 12953395345) (lf 12953395345)) (node (lf 12544308438262509879316) (lf 1044913185854963720) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204444672183) (lf 954870333050617872))) (node (node (node (lf 9740205152083120300038) (lf 1008906378532012067) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1564843) (lf 9150593962542034059310) (lf 1564843) (lf 1564843)) (node (lf 15101305041) (lf 8781397853597086302220) (lf 15101305041) (lf 15101305041)) (lf 3326211)) (node (node (lf 5838659603) (lf 1117015860944044099) (lf 5838659603) (lf 5838659603)) (node (lf 125908377247941) (lf 7896125307828606435400) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273269289) (lf 7674737337554715590692) (lf 57731273269289) (lf 57731273269289)) (lf 3522869)) (node (node (lf 57727112224777) (lf 9150485859658302554128) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132676) (lf 140754334040102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153052362330144976) (lf 1153035867104346182) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 3195253)) (node (node (lf 1482805) (lf 9150404810258172526636) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 140748494503944) (lf 15101255893) (lf 15101255893)) (lf 66528440393785) (lf 878296496611885096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900885470511148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772796967) (lf 9371900847131911159852) (lf 31339772796967) (lf 31339772796967)) (node (lf 680011) (lf 140750642249736) (lf 680011) (lf 680011)) (lf 2072701)) (node (node (lf 918813498284261508) (lf 1008911876090257472) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16980091061) (lf 8265105214304626065460) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 747675607227482126) (lf 1925283) (lf 1925283)) (lf 3277077)) (node (node (lf 417827) (lf 6715389541134645952528) (lf 417827) (lf 417827)) (node (lf 57729796874311) (lf 9371954913417183887446) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 8707800042780114944038) (lf 1941613) (lf 1941613)) (lf 3342661)) (node (node (lf 11068532857727317475340) (lf 9372080975723843518480) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436416017) (lf 1044949473161969744) (lf 5436416017) (lf 5436416017)) (node (lf 136905641320629) (lf 9076897092324469669996) (lf 136905641320629) (lf 136905641320629)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 1008901980485435427) (lf 2483101701) (lf 2483101701)) (node (lf 135252682399910) (lf 7896026214343152943150) (lf 135252682399910) (lf 135252682399910)) (node (lf 6510321749) (lf 1071986461069115400) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106302)) (node (node (lf 95667176464522) (lf 1117002666804314179) (lf 95667176464522) (lf 95667176464522)) (node (lf 12819292335) (lf 8265105215404137693238) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 9076861011850404134926) (lf 15638241445) (lf 15638241445)) (lf 3522847)) (node (node (lf 8412526037914533249156) (lf 7895990169053459496976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 17181138952) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 1107999865461932088) (lf 139104127590573) (lf 139104127590573)) (lf 3424599)) (node (node (lf 8781505959233624260750) (lf 8265096200508301541416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 76969572139016) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9298276040562678857908) (lf 878300893047848976))) (node (node (node (lf 4764803079) (lf 1008905279020490804) (lf 4764803079) (lf 4764803079)) (node (lf 1007677) (lf 9298059828740921819182) (lf 1007677) (lf 1007677)) (node (lf 17114603743) (lf 1152999579327774732) (lf 17114603743) (lf 17114603743)) (lf 141304224751809)) (node (node (lf 1187981) (lf 1008922877850550356) (lf 1187981) (lf 1187981)) (node (lf 614467) (lf 9150539929242110165056) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 8560036937906308562980) (lf 6912794663) (lf 6912794663)) (lf 3506477)) (node (node (lf 8486285992611741450374) (lf 7379517363785671557136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947084) (lf 140754333843470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927441) (lf 9002947964452679057476) (lf 16040927441) (lf 16040927441)) (lf 3162467)) (node (node (lf 864786797510852752) (lf 6715425585324827770924) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 16443416773) (lf 3758276616) (lf 16443416773) (lf 16443416773)) (lf 140204310421687) (lf 1008885487811190800))) (node (node (node (lf 9814001136676590682123) (lf 1116992771199623222) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 1400987) (lf 9372062977818008420398) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 1153029266142167052) (lf 942181) (lf 942181)) (lf 3482023)) (node (node (lf 1269899) (lf 1135030264486920288) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 9150593976835685220424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 8707800041680603316260) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277113)) (node (node (lf 15637749927) (lf 7896125277042280857616) (lf 15637749927) (lf 15637749927)) (node (lf 8707854107422429315212) (lf 130852286480440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 1153051260267364422) (lf 16577896691) (lf 16577896691)) (lf 3342711)) (node (node (lf 64324987412501) (lf 7896071249239915102252) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711950551) (lf 1062940778772611080) (lf 16711950551) (lf 16711950551)) (lf 1693419988264583224) (lf 900827139132686376)))) (node (node (node (node (lf 1597573) (lf 1116999921515298860) (lf 1597573) (lf 1597573)) (node (lf 30239992635415) (lf 9371909854331165917228) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810643) (lf 1107994367903711240) (lf 1810643) (lf 1810643)) (lf 114852565098911132447113276)) (node (node (lf 918828891648401540) (lf 1116999922857476160) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362592311) (lf 9298276004821570879540) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 1153012773601722382) (lf 1876069) (lf 1876069)) (lf 3326231)) (node (node (lf 1466531) (lf 7822194185559232315408) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 9372081032898448162936) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792233005) (lf 9076861025044543668262) (lf 68726792233005) (lf 68726792233005)) (lf 3391821)) (node (node (lf 15906218149) (lf 9297942731852075089960) (lf 15906218149) (lf 15906218149)) (node (lf 53331750395921) (lf 140751448006736) (lf 53331750395921) (lf 53331750395921)) (lf 139104933028053) (lf 107214061027363))) (node (node (node (lf 4630618117) (lf 1135002771930857507) (lf 4630618117) (lf 4630618117)) (node (lf 66524279136309) (lf 7379562416274619760686) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241820749) (lf 140753461166088) (lf 6241820749) (lf 6241820749)) (lf 141304359002361)) (node (node (lf 9346855575561) (lf 1144024264971190339) (lf 9346855575561) (lf 9346855575561)) (node (lf 1441187619047702584) (lf 9298276005921082507318) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 936838887815544854) (lf 16443547845) (lf 16443547845)) (lf 3260709)) (node (node (lf 30239724199943) (lf 9371729694952907980816) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772262603) (lf 1130511268005314572) (lf 15772262603) (lf 15772262603)) (node (lf 7449960495) (lf 140753058463800) (lf 7449960495) (lf 7449960495)) (lf 3391835)) (node (node (lf 12953444497) (lf 9298167911833444024360) (lf 12953444497) (lf 12953444497)) (node (lf 14430134419) (lf 1044912086343319560) (lf 14430134419) (lf 14430134419)) (lf 66528440148023) (lf 864770297789153296))) (node (node (node (lf 11208351879) (lf 864791194952532022) (lf 11208351879) (lf 11208351879)) (node (lf 417835) (lf 9371864819434403758126) (lf 417835) (lf 417835)) (node (lf 193520556802128) (lf 738667308461096972) (lf 193520556802128) (lf 193520556802128)) (lf 9482770506747171569856)) (node (node (lf 3422740499) (lf 1144030866671910996) (lf 3422740499) (lf 3422740499)) (node (lf 1663171) (lf 9298122889031309770816) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 936838887815708708) (lf 15638257831) (lf 15638257831)) (lf 3506479)) (node (node (lf 31338833174565) (lf 7379562399781945344016) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082829) (lf 90170355810340) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958097) (lf 9076843027138708570180) (lf 1958097) (lf 1958097)) (lf 3211625)) (node (node (lf 7717969971) (lf 7896017206044386557996) (lf 7717969971) (lf 7717969971)) (node (lf 65426780905495) (lf 127550328324104) (lf 65426780905495) (lf 65426780905495)) (lf 135805189939383) (lf 1116999919636250640))) (node (node (node (lf 3020005387) (lf 900825489529700416) (lf 3020005387) (lf 3020005387)) (node (lf 4362575917) (lf 9371765743541136310324) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 8560226075896518934540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 1279072875734794252) (lf 1135043456478969976) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 5839069255) (lf 8265105227498765598796) (lf 5839069255) (lf 5839069255)) (node (lf 16712016101) (lf 1153035864822644772) (lf 16712016101) (lf 16712016101)) (lf 3440955)) (node (node (lf 90068884478223274941366282) (lf 8265096187314162008080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436399631) (lf 936856485035114564) (lf 5436399631) (lf 5436399631)) (node (lf 2007157) (lf 9003056057440805912656) (lf 2007157) (lf 2007157)) (lf 3187075)) (node (node (lf 64324987297813) (lf 8265042159511796252716) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101239497) (lf 114354578456584) (lf 15101239497) (lf 15101239497)) (lf 16712130805) (lf 1008898681950724136)))) (node (node (node (node (lf 1597575) (lf 1144008871808360492) (lf 1597575) (lf 1597575)) (node (lf 93696104703966975552176150) (lf 9298276000423524368428) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827027) (lf 1071971067906097160) (lf 1827027) (lf 1827027)) (lf 9445872513899808129212)) (node (node (lf 3154255887) (lf 1144019869408149568) (lf 3154255887) (lf 3154255887)) (node (lf 4228309039) (lf 9150449851752004452406) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 1062927584633225230) (lf 7047258149) (lf 7047258149)) (lf 3473693)) (node (node (lf 88255274414891845003001860) (lf 9297933711458680799248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 90170355646472) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639757) (lf 1098986069003108408) (lf 139104127639757) (lf 139104127639757)) (lf 3457359)) (node (node (lf 25841409253391) (lf 9150404808059149271080) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206733) (lf 1071986464089030764) (lf 15101206733) (lf 15101206733)) (lf 139104664461525) (lf 774708755769425936))) (node (node (node (lf 11074117765) (lf 864790088998453300) (lf 11074117765) (lf 11074117765)) (node (lf 35737953542185) (lf 8265006131814288850990) (lf 35737953542185) (lf 35737953542185)) (node (lf 761933) (lf 6051171644292049518604) (lf 761933) (lf 761933)) (lf 17249067257)) (node (node (lf 1224988445433233416) (lf 1008918477656555596) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 175926223028280) (lf 8265042170506912530496) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449944167) (lf 936856480001851414) (lf 7449944167) (lf 7449944167)) (lf 3211559)) (node (node (lf 88859811120682653817520134) (lf 7527082309176361648144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 1130533258238197772) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 140753998102584) (lf 17114718439) (lf 17114718439)) (lf 3318163)) (node (node (lf 11611218065) (lf 6715398563727063498796) (lf 11611218065) (lf 11611218065)) (node (lf 64327135158293) (lf 747675606019325960) (lf 64327135158293) (lf 64327135158293)) (lf 140204444672243) (lf 918823943845543952))) (node (node (node (lf 9740061023700435124228) (lf 954863182198366262) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1548459) (lf 9371900848231422787630) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 1153011673955860492) (lf 1843423) (lf 1843423)) (lf 3219847)) (node (node (lf 3556941829) (lf 1117010363385823299) (lf 3556941829) (lf 3556941829)) (node (lf 97926681079912863791333380) (lf 9371954901322555981888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 140748494667812) (lf 16577781959) (lf 16577781959)) (lf 3375413)) (node (node (lf 57728185999399) (lf 9298023783451228373008) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724033677) (lf 140748495216676) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248886993) (lf 8560226107782356140102) (lf 17248886993) (lf 17248886993)) (lf 3178861)) (node (node (lf 16308936883) (lf 9371756731943835041836) (lf 16308936883) (lf 16308936883)) (node (lf 14430134471) (lf 891802890870751240) (lf 14430134471) (lf 14430134471)) (lf 9150697582724241866934) (lf 1144003925214478352))) (node (node (node (lf 42334217707533) (lf 918841539252813888) (lf 42334217707533) (lf 42334217707533)) (node (lf 499765) (lf 8265006135112823734324) (lf 499765) (lf 499765)) (node (lf 1876163) (lf 9076861010750892507148) (lf 1876163) (lf 1876163)) (lf 3326217)) (node (node (lf 1581201) (lf 1144052856904466556) (lf 1581201) (lf 1581201)) (node (lf 963880284776317062) (lf 9371954907919625748556) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638012073) (lf 1153051257985663012) (lf 15638012073) (lf 15638012073)) (lf 3375425)) (node (node (lf 15772016811) (lf 8265105194513416765456) (lf 15772016811) (lf 15772016811)) (node (lf 7449698319) (lf 1130537660042870852) (lf 7449698319) (lf 7449698319)) (node (lf 68727597867093) (lf 1153051260938453072) (lf 68727597867093) (lf 68727597867093)) (lf 3416479)) (node (node (lf 93091568025198314593222676) (lf 7896125292435443646508) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2040021) (lf 17180327944) (lf 2040021) (lf 2040021)) (lf 17249018089) (lf 878297596391964716))))) (node (node (node (node (node (lf 548869) (lf 918828892922937388) (lf 548869) (lf 548869)) (node (lf 1098981675319574692) (lf 8265096202707324796972) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761939) (lf 1071964470836232200) (lf 761939) (lf 761939)) (lf 2089211)) (node (node (lf 112709673787531) (lf 963875879145463872) (lf 112709673787531) (lf 112709673787531)) (node (lf 12953559221) (lf 9298059832039456702516) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 7674584203072756809742) (lf 1892515) (lf 1892515)) (lf 3408145)) (node (node (lf 303139) (lf 9371702673355143708688) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 9298276022413756923988) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 7674728331454972461094) (lf 15906726091) (lf 15906726091)) (lf 3547567)) (node (node (lf 59926403915789) (lf 9371954874934276915216) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 140750777180230) (lf 6510223437) (lf 6510223437)) (node (lf 68727329169461) (lf 1153055660595642472) (lf 68727329169461) (lf 68727329169461)) (lf 3359103))) (node (node (node (lf 1089541) (lf 878307492130979886) (lf 1089541) (lf 1089541)) (node (lf 1107989974220161190) (lf 7084369475098456277038) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1663131) (lf 1099005860212703240) (lf 1663131) (lf 1663131)) (lf 14093884496544902529086)) (node (node (lf 783705509597364358) (lf 954873085252239432) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1040447) (lf 9371864823832450269238) (lf 1040447) (lf 1040447)) (node (lf 6778560549) (lf 9076734911060837531662) (lf 6778560549) (lf 6778560549)) (lf 3440927)) (node (node (lf 6641602578041397330052) (lf 7379481334988652527632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 129752774836232) (lf 15638012101) (lf 15638012101)) (node (lf 16980484269) (lf 140750776483896) (lf 16980484269) (lf 16980484269)) (lf 3490133)) (node (node (lf 16040452263) (lf 8265042157312772997160) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229187940496) (lf 140753998143606) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 9298276040563618382004) (lf 878297594512916496))) (node (node (node (lf 1006706695) (lf 954870335466537012) (lf 1006706695) (lf 1006706695)) (node (lf 11511308769138242404392) (lf 7896107279136445759534) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980353237) (lf 8559928838321111941132) (lf 16980353237) (lf 16980353237)) (lf 141304358772929)) (node (node (lf 9731956877) (lf 1144026468625399884) (lf 9731956877) (lf 9731956877)) (node (lf 1597507) (lf 8265060184905422045248) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 1108015258624950294) (lf 7449927719) (lf 7449927719)) (lf 3375405)) (node (node (lf 127005875364007) (lf 9297969740255699828752) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 1044920335231418382) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960209) (lf 1153030369411907652) (lf 16040960209) (lf 16040960209)) (lf 3490145)) (node (node (lf 1581225) (lf 9150368781461153497132) (lf 1581225) (lf 1581225)) (node (lf 102762974726246480931749908) (lf 1062927584632881160) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 136905775440055) (lf 963849490866135056))) (node (node (node (lf 9740205152083120300036) (lf 1008906378532118582) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1564827) (lf 9298167915131978907694) (lf 1564827) (lf 1564827)) (node (lf 17248821457) (lf 936825693676175372) (lf 17248821457) (lf 17248821457)) (lf 3350935)) (node (node (lf 5838921751) (lf 1117015865977405536) (lf 5838921751) (lf 5838921751)) (node (lf 117111747289221) (lf 8265060189303468556360) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500509225) (lf 8560181053094384680996) (lf 66527500509225) (lf 66527500509225)) (lf 3359031)) (node (node (lf 57728185999369) (lf 9298059812248247402512) (lf 57728185999369) (lf 57728185999369)) (node (lf 8117504253868195217548) (lf 114359611818040) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1990771) (lf 9003056051943247773766) (lf 1990771) (lf 1990771)) (lf 3162487)) (node (node (lf 31339638579237) (lf 9371765739143089799212) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711868629) (lf 91263223513096) (lf 16711868629) (lf 16711868629)) (lf 66528440295481) (lf 783718705078321192)))) (node (node (node (node (lf 1106053) (lf 1008900880973979692) (lf 1106053) (lf 1106053)) (node (lf 31339772698647) (lf 8265105209906579554348) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007699) (lf 936857579513495560) (lf 1007699) (lf 1007699)) (lf 14020088513050675347516)) (node (node (lf 7527046280383705464964) (lf 1008913531800387648) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16980091053) (lf 9150593965840568942644) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 7674593210272011567118) (lf 1990851) (lf 1990851)) (lf 3326229)) (node (node (lf 1351843) (lf 7084324422609508073488) (lf 1351843) (lf 1351843)) (node (lf 44535120453641) (lf 9298276029010826690656) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478797) (lf 1153035864956862502) (lf 68726792478797) (lf 68726792478797)) (lf 3162439)) (node (node (lf 11068532865973856059404) (lf 8264916056523206393896) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510223377) (lf 1062963871671484496) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576213) (lf 1153056760375722092) (lf 139104664576213) (lf 139104664576213)) (lf 3473791))) (node (node (node (lf 4630585349) (lf 1008901980485607470) (lf 4630585349) (lf 4630585349)) (node (lf 1107989974220161190) (lf 8264961095818015064110) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321741) (lf 1099008059235991560) (lf 6510321741) (lf 6510321741)) (lf 9445881521099733975230)) (node (node (lf 95667176464518) (lf 1117002671837872200) (lf 95667176464518) (lf 95667176464518)) (node (lf 17114325175) (lf 9150593966940080570422) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 936838887815544852) (lf 16443613413) (lf 16443613413)) (lf 3178789)) (node (node (lf 8412526040113556504708) (lf 8264925050528321617936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 630859) (lf 17180876808) (lf 630859) (lf 630859)) (node (lf 139104127393965) (lf 140751447654456) (lf 139104127393965) (lf 139104127393965)) (lf 3490135)) (node (node (lf 12953444525) (lf 8265105207707556298792) (lf 12953444525) (lf 12953444525)) (node (lf 14430150867) (lf 882782497342062600) (lf 14430150867) (lf 14430150867)) (lf 2023543) (lf 819744752043212816))) (node (node (node (lf 1543626759) (lf 1008913530995081268) (lf 1543626759) (lf 1543626759)) (node (lf 516147) (lf 9371846805035894243374) (lf 516147) (lf 516147)) (node (lf 17114587351) (lf 882782497342128140) (lf 17114587351) (lf 17114587351)) (lf 17249050849)) (node (node (lf 1712273) (lf 1117009263874179139) (lf 1712273) (lf 1712273)) (node (lf 680003) (lf 9298113881832055013440) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 8707610890496253411364) (lf 16040927463) (lf 16040927463)) (lf 3359023)) (node (node (lf 8486322021408760414342) (lf 8264961079325340647440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939107644646129676) (lf 129752774836244) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958121) (lf 9076734940747651481668) (lf 1958121) (lf 1958121)) (lf 3309923)) (node (node (lf 1466419) (lf 7379508371979579588652) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 107756703105032) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310323415) (lf 1008913528579162128))) (node (node (node (lf 9597722763) (lf 1135007172595253302) (lf 9597722763) (lf 9597722763)) (node (lf 9224227824150015983770) (lf 9372080992216517935150) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827459) (lf 7674737324360576057356) (lf 827459) (lf 827459)) (lf 3514795)) (node (node (lf 156134677839884) (lf 1144037461594194016) (lf 156134677839884) (lf 156134677839884)) (node (lf 8412670170696942895236) (lf 9298167929425630068808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757367775272) (lf 8781587017975575740452) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3309881)) (node (node (lf 15637749925) (lf 8265060158517142978576) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898083468) (lf 17181139000) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880275) (lf 9076870049835984470086) (lf 16577880275) (lf 16577880275)) (lf 3408249)) (node (node (lf 31339638464533) (lf 8265006130714777223212) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843415) (lf 140748628738056) (lf 1843415) (lf 1843415)) (lf 1693419988264484920) (lf 918841537642201128)))) (node (node (node (node (lf 1138823) (lf 1135001675037114412) (lf 1138823) (lf 1138823)) (node (lf 65424633258007) (lf 9150593961442522431532) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810635) (lf 140750776483848) (lf 1810635) (lf 1810635)) (lf 9445872513900345131228)) (node (node (lf 1171471) (lf 1135012670153392192) (lf 1171471) (lf 1171471)) (node (lf 4362592303) (lf 7379562420672666271798) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 882783596854050830) (lf 7315726437) (lf 7315726437)) (lf 3375389)) (node (node (lf 1351717) (lf 7895981161854204739600) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 129752774959212) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429720636300764741676) (lf 891820483057057848) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3457357)) (node (node (lf 15906218125) (lf 8264952085320225423400) (lf 15906218125) (lf 15906218125)) (node (lf 53331750363153) (lf 140754334384208) (lf 53331750363153) (lf 53331750363153)) (lf 139104933028021) (lf 123158389325859))) (node (node (node (lf 2483200005) (lf 1144009973803499566) (lf 2483200005) (lf 2483200005)) (node (lf 35737953558569) (lf 7527136368864564609070) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369941) (lf 140753863868424) (lf 8389369941) (lf 8389369941)) (lf 17249067261)) (node (node (lf 44531361898509) (lf 1144024269602144328) (lf 44531361898509) (lf 44531361898509)) (node (lf 1441187619047702584) (lf 9372080996614564446262) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 107756703383574) (lf 16443547813) (lf 16443547813)) (lf 3309861)) (node (node (lf 56628540203047) (lf 6715425569931664982032) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 936833944040112140) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 1108015258624950328) (lf 8523735087) (lf 8523735087)) (lf 3473755)) (node (node (lf 1581231) (lf 9371954888128416448552) (lf 1581231) (lf 1581231)) (node (lf 16309182611) (lf 1062926485121237000) (lf 16309182611) (lf 16309182611)) (lf 69826975031351) (lf 878307490117713936))) (node (node (node (lf 13355835527) (lf 864791188510081078) (lf 13355835527) (lf 13355835527)) (node (lf 11585104751533025017898) (lf 8265096203806836424750) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 23623114844) (lf 7305649320498383061004) (lf 23623114844) (lf 23623114844)) (lf 3162371)) (node (node (lf 115460667555987) (lf 1008923970718318659) (lf 115460667555987) (lf 115460667555987)) (node (lf 1728707) (lf 9371909865326282195008) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 1044925280483213348) (lf 16577847527) (lf 16577847527)) (lf 3522863)) (node (node (lf 22542605918217) (lf 7822284257551779889168) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 1044925283906158628) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941737) (lf 1153049061109858372) (lf 1941737) (lf 1941737)) (lf 3260777)) (node (node (lf 92487031301390908245950482) (lf 8264952087519248678956) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1540295949585891398) (lf 129749620015112) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 9372063017957968363734) (lf 1134996725959720976))) (node (node (node (lf 5167489035) (lf 900825483422752832) (lf 5167489035) (lf 5167489035)) (node (lf 532541) (lf 7379562419573154644020) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 8707800028486463782924) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 157234323701774) (lf 1144050655733727352) (lf 157234323701774) (lf 157234323701774)) (node (lf 5839052807) (lf 9371909871923351961676) (lf 5839052807) (lf 5839052807)) (node (lf 15638241449) (lf 8707908128071660404772) (lf 15638241449) (lf 15638241449)) (lf 3473723)) (node (node (lf 11745468587) (lf 9150539902853831098384) (lf 11745468587) (lf 11745468587)) (node (lf 7449747471) (lf 1130517868833275972) (lf 7449747471) (lf 7449747471)) (node (lf 68727597867123) (lf 9076843033735778336848) (lf 68727597867123) (lf 68727597867123)) (lf 3219847)) (node (node (lf 93089501971846011145191444) (lf 9150485875051465343020) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16711950549) (lf 127550328602632) (lf 16711950549) (lf 16711950549)) (lf 16712130793) (lf 1008913530189774888)))) (node (node (node (node (lf 1335435) (lf 1144021519279570988) (lf 1335435) (lf 1335435)) (node (lf 93696104730989123407757334) (lf 9372062976718496792620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827019) (lf 1098992666072973320) (lf 1827019) (lf 1827019)) (lf 9335178535360133824700)) (node (node (lf 3154239499) (lf 1144019866924638272) (lf 3154239499) (lf 3154239499)) (node (lf 516151) (lf 9371810780636921724982) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1107963581578018830) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 88255274414894044026257412) (lf 9371720687753653223440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147973) (lf 91269867290632) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 140750642249784) (lf 139104127639725) (lf 139104127639725)) (lf 3162451)) (node (node (lf 61026049777679) (lf 9371765736944066543656) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432081) (lf 1108015261108060268) (lf 14027432081) (lf 14027432081)) (lf 139104664461493) (lf 774698305241579536))) (node (node (node (lf 13221601413) (lf 878307492533633076) (lf 13221601413) (lf 13221601413)) (node (lf 66524816023605) (lf 9150449847353957941294) (lf 66524816023605) (lf 66524816023605)) (node (lf 1024093) (lf 6124958620587021942796) (lf 1024093) (lf 1024093)) (lf 141304358969569)) (node (node (lf 1225023080250851340) (lf 1008918473160097859) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 175926223011896) (lf 9150485886046581620800) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986815079) (lf 1044942872669356054) (lf 7986815079) (lf 7986815079)) (lf 3260711)) (node (node (lf 100617059377319) (lf 7822230214356251344912) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710733) (lf 140747891376140) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 7674737355146901635140) (lf 16040911023) (lf 16040911023)) (lf 3375457)) (node (node (lf 1417385) (lf 7084333445201925619756) (lf 1417385) (lf 1417385)) (node (lf 64327135043605) (lf 78069083783176) (lf 64327135043605) (lf 64327135043605)) (lf 136905775538359) (lf 918813493921603600))) (node (node (node (lf 9740205138888510980100) (lf 954870335600754742) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1548443) (lf 8265105211006091182126) (lf 1548443) (lf 1548443)) (node (lf 15101321425) (lf 747674507715854348) (lf 15101321425) (lf 15101321425)) (lf 3260675)) (node (node (lf 5704425477) (lf 1144031964036055126) (lf 5704425477) (lf 5704425477)) (node (lf 97926681115941660810297348) (lf 9298276011418640646208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 7305793448880598712356) (lf 16577781927) (lf 16577781927)) (lf 3391797)) (node (node (lf 57727112241161) (lf 7527172381168909221904) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 91269867438118) (lf 130306960629957) (lf 130306960629957)) (node (lf 2105577) (lf 8707800060372300988486) (lf 2105577) (lf 2105577)) (lf 3244397)) (node (node (lf 12282388627) (lf 7822239236948668891180) (lf 12282388627) (lf 12282388627)) (node (lf 14967038151) (lf 936838887815544840) (lf 14967038151) (lf 14967038151)) (lf 9372063017957162926262) (lf 1143993478645571600))) (node (node (node (lf 3020005381) (lf 954868685058244672) (lf 3020005381) (lf 3020005381)) (node (lf 8389107765) (lf 9150449850652492824628) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 1153051256375050252) (lf 1876131) (lf 1876131)) (lf 3358987)) (node (node (lf 1843345) (lf 7527028265980833103888) (lf 1843345) (lf 1843345)) (node (lf 1035937878814244998) (lf 8265105231896812109908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150634525732254580904) (lf 936839987327336486) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408193)) (node (node (lf 8633859947400709554314) (lf 9298122862643030704144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449665551) (lf 140750642962500) (lf 7449665551) (lf 7449665551)) (node (lf 68727597867061) (lf 1153052360450097232) (lf 68727597867061) (lf 68727597867061)) (lf 3441021)) (node (node (lf 134702322573477) (lf 8265060173910305767468) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843401) (lf 891820483057057800) (lf 1843401) (lf 1843401)) (lf 1153058410315284712) (lf 864785697394393132))))) (node (node (node (node (node (lf 548871) (lf 918841537910636588) (lf 548871) (lf 548871)) (node (lf 134153036538020) (lf 9150539918246993887276) (lf 134153036538020) (lf 134153036538020)) (node (lf 761931) (lf 1098986069003108360) (lf 761931) (lf 761931)) (lf 2056435)) (node (node (lf 112709673787525) (lf 963877535526600768) (lf 112709673787525) (lf 112709673787525)) (node (lf 16980123837) (lf 8265060178308352278580) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 8560027918612425900046) (lf 1990891) (lf 1990891)) (lf 3457297)) (node (node (lf 319523) (lf 6420241635954756255760) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 9150593984532266614870) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 8560181054193896308774) (lf 15906726059) (lf 15906726059)) (lf 3195205)) (node (node (lf 11068316684945203691532) (lf 9298275985030361579536) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436448785) (lf 140750776918086) (lf 5436448785) (lf 5436448785)) (node (lf 112434676557187077582389300) (lf 1153056760107286632) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3383707))) (node (node (node (lf 872488965) (lf 900815587818102830) (lf 872488965) (lf 872488965)) (node (lf 135252682399922) (lf 7527091332868290822190) (lf 135252682399922) (lf 135252682399922)) (node (lf 9224371956932425629850) (lf 1108013059601661960) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358953199)) (node (node (lf 79174434898054) (lf 963880284506996808) (lf 79174434898054) (lf 79174434898054)) (node (lf 12953575607) (lf 8265096208204882935862) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 1153035863346249742) (lf 16443580645) (lf 16443580645)) (lf 3473695)) (node (node (lf 8412526040113757855906) (lf 7527055287578597376016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638077641) (lf 138004547862536) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 1044949469739221048) (lf 15906480301) (lf 15906480301)) (lf 3539285)) (node (node (lf 16040452239) (lf 9298059825442386935848) (lf 16040452239) (lf 16040452239)) (node (lf 1728595) (lf 639588113840177160) (lf 1728595) (lf 1728595)) (lf 9150688575524852891828) (lf 810737552788455440))) (node (node (node (lf 1543577607) (lf 963869282075697204) (lf 1543577607) (lf 1543577607)) (node (lf 516157) (lf 8265042160611307880494) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 9002650696090946486284) (lf 16980353229) (lf 16980353229)) (lf 17249050873)) (node (node (lf 114908697059469) (lf 963886874261880899) (lf 114908697059469) (lf 114908697059469)) (node (lf 565315) (lf 7896161332227578953792) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 747687701855387684) (lf 7986798663) (lf 7986798663)) (lf 3391789)) (node (node (lf 6715398561535624495238) (lf 9371756716550672252944) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344237589254090412032012) (lf 1062934733740933134) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958125) (lf 8560226106682844512324) (lf 1958125) (lf 1958125)) (lf 3514795)) (node (node (lf 1384593) (lf 9297942734051098345516) (lf 1384593) (lf 1384593)) (node (lf 12544308438262509764628) (lf 1098956382188716040) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 136905775308983) (lf 1008885487810928656))) (node (node (node (lf 1006739467) (lf 1008913531129298998) (lf 1006739467) (lf 1006739467)) (node (lf 1466539) (lf 9371954891426951331886) (lf 1466539) (lf 1466539)) (node (lf 1843409) (lf 140746884055052) (lf 1843409) (lf 1843409)) (lf 3416479)) (node (node (lf 10256777044238822162438) (lf 1135030262339436640) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8412670172896167502018) (lf 8265096218100487585864) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196222757368004680) (lf 1153030367264423972) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424567)) (node (node (lf 11342766245) (lf 9371846788543219826704) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 127553751547960) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913395) (lf 1153049061244076102) (lf 7986913395) (lf 7986913395)) (lf 3211639)) (node (node (lf 31339638579221) (lf 7379562415175108132908) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761493) (lf 936839987327189000) (lf 1761493) (lf 1761493)) (lf 66528306077753) (lf 878297596123529256)))) (node (node (node (node (lf 1138821) (lf 1008913530458210348) (lf 1138821) (lf 1138821)) (node (lf 65424767508519) (lf 9150548925446248644652) (lf 65424767508519) (lf 65424767508519)) (node (lf 1558312547454173258) (lf 1044943972181000200) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 14020088513050675216444)) (node (node (lf 918828891648401546) (lf 1116998271643877440) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1135012671898681516) (lf 9298167918430513791028) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990819) (lf 8560036925811680657422) (lf 1990819) (lf 1990819)) (lf 3277079)) (node (node (lf 1368227) (lf 7379472327789397770256) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 9372063005305799114848) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478765) (lf 8707908129171172032550) (lf 68726792478765) (lf 68726792478765)) (lf 3342663)) (node (node (lf 11068532865973856010252) (lf 7084333443002902364200) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 53331750395977) (lf 1071971068778758224) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576181) (lf 1153056760912593012) (lf 139104664576181) (lf 139104664576181)) (lf 3506559))) (node (node (node (lf 1409392645) (lf 1008913530592428078) (lf 1409392645) (lf 1409392645)) (node (lf 35737953558581) (lf 9297978763947629002798) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 1108015258624950280) (lf 8389402717) (lf 8389402717)) (lf 9445881521099197104318)) (node (node (lf 95667109314694) (lf 1135017065582231619) (lf 95667109314694) (lf 95667109314694)) (node (lf 17114325167) (lf 9298167919530025418806) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 134148203675668) (lf 15906676933) (lf 15906676933)) (lf 3195173)) (node (node (lf 1368103) (lf 9150368766067990708240) (lf 1368103) (lf 1368103)) (node (lf 876619) (lf 698136016963354636) (lf 876619) (lf 876619)) (node (lf 9298226494919463764140) (lf 1062977062656868408) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539287)) (node (node (lf 1433773) (lf 9150548923247225389096) (lf 1433773) (lf 1433773)) (node (lf 16309199059) (lf 891789696731021320) (lf 16309199059) (lf 16309199059)) (lf 69827109511255) (lf 878301992559493136))) (node (node (node (lf 2617434119) (lf 1116991671687995444) (lf 2617434119) (lf 2617434119)) (node (lf 516139) (lf 7896125293534955274286) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 1098955282677137420) (lf 1843297) (lf 1843297)) (lf 17249050817)) (node (node (lf 1543675923) (lf 1117009268907638868) (lf 1543675923) (lf 1543675923)) (node (lf 1614019) (lf 8265105220901695832128) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1153012775078117412) (lf 16577798375) (lf 16577798375)) (lf 3408175)) (node (node (lf 8486322024707295297670) (lf 9150404794865009737744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114897932) (lf 129752774836246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248936145) (lf 1153035866970128452) (lf 17248936145) (lf 17248936145)) (lf 3342691)) (node (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 108856348950536) (lf 1761367) (lf 1761367)) (lf 140204310323383) (lf 1116982327450206224))) (node (node (node (lf 1155085) (lf 1144014371850010678) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 8264961099116549947444) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 9076689873965052117004) (lf 843843) (lf 843843)) (lf 3547567)) (node (node (lf 156136825651220) (lf 1144037459110920259) (lf 156136825651220) (lf 156136825651220)) (node (lf 8412670172895966150788) (lf 9371954905720602493000) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016103) (lf 9002947946860493013028) (lf 16712016103) (lf 16712016103)) (lf 3359035)) (node (node (lf 127554691580068) (lf 9150503874056812068880) (lf 127554691580068) (lf 127554691580068)) (node (lf 7449747531) (lf 17180876856) (lf 7449747531) (lf 7449747531)) (node (lf 16577880243) (lf 1153056757825585222) (lf 16577880243) (lf 16577880243)) (lf 3424633)) (node (node (lf 64325255864357) (lf 7527172396562072010796) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761481) (lf 107756703383560) (lf 1761481) (lf 1761481)) (lf 1693419988130267192) (lf 954870334661230632)))) (node (node (node (node (lf 1204359) (lf 1135014320024813612) (lf 1204359) (lf 1204359)) (node (lf 65424633159703) (lf 9298167914032467279916) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 1044949469739221000) (lf 2056413) (lf 2056413)) (lf 9445872513900345131196)) (node (node (lf 3154255887) (lf 1135012667535679552) (lf 3154255887) (lf 3154255887)) (node (lf 532543) (lf 7896071254737473241142) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 936826793187803150) (lf 7852597349) (lf 7852597349)) (lf 3391773)) (node (node (lf 29140078370853) (lf 8264916043329066860560) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874249) (lf 85221546491912) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980484331) (lf 936856480001851448) (lf 16980484331) (lf 16980484331)) (lf 3539277)) (node (node (lf 8707709974640019669132) (lf 7822239234749645635624) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 1062977065811017832) (lf 14027432137) (lf 14027432137)) (lf 136905641205941) (lf 756694357259911184))) (node (node (node (lf 4630683653) (lf 1144009971319988270) (lf 4630683653) (lf 4630683653)) (node (lf 66524816023607) (lf 7822284274044454305838) (lf 66524816023607) (lf 66524816023607)) (node (lf 761941) (lf 140753998102536) (lf 761941) (lf 761941)) (lf 141304359002337)) (node (node (lf 44531361898505) (lf 954875284275494988) (lf 44531361898505) (lf 44531361898505)) (node (lf 1441187619047702584) (lf 7822320312737077985344) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 108856349229078) (lf 15369543845) (lf 15369543845)) (lf 3326245)) (node (node (lf 88858040197222780681601030) (lf 7084360451406527102992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053954476615417994) (lf 1130517865075179532) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17114718443) (lf 140753326932024) (lf 17114718443) (lf 17114718443)) (lf 3490139)) (node (node (lf 1433745) (lf 9372062974519473537064) (lf 1433745) (lf 1433745)) (node (lf 8929188018558074372242) (lf 140746883694600) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 113039213253971786519593014) (lf 900799095143686160))) (node (node (node (lf 13356032135) (lf 878307492667850806) (lf 13356032135) (lf 13356032135)) (node (lf 1564861) (lf 9150539919346505515054) (lf 1564861) (lf 1564861)) (node (lf 193520556802128) (lf 7674584201973245181964) (lf 193520556802128) (lf 193520556802128)) (lf 3187075)) (node (node (lf 3556941843) (lf 1008923977362178134) (lf 3556941843) (lf 3556941843)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1062939679261130788) (lf 16040911047) (lf 16040911047)) (lf 3277107)) (node (node (lf 57727112241189) (lf 7896071233846752313360) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 1062939682415673380) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105581) (lf 9076861041537218084932) (lf 2105581) (lf 2105581)) (lf 3309929)) (node (node (lf 12282405043) (lf 9150395803058917769260) (lf 12282405043) (lf 12282405043)) (node (lf 1540278906820018198) (lf 747687700647411720) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 9372063017957968363702) (lf 1134986279256612880))) (node (node (node (lf 3020038157) (lf 900827140743299136) (lf 3020038157) (lf 3020038157)) (node (lf 8389140541) (lf 7822284277342989189172) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 9076734909961325903884) (lf 1925349) (lf 1925349)) (lf 3260681)) (node (node (lf 19193643030) (lf 1144050653250650179) (lf 19193643030) (lf 19193643030)) (node (lf 98531217821732469624815622) (lf 9150593979034708475980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016073) (lf 1153049058962374692) (lf 16712016073) (lf 16712016073)) (lf 3522875)) (node (node (lf 15772000427) (lf 9298113855443775946768) (lf 15772000427) (lf 15772000427)) (node (lf 7449698375) (lf 1062957274601717828) (lf 7449698375) (lf 7449698375)) (node (lf 68727329415253) (lf 1153049061915164752) (lf 68727329415253) (lf 68727329415253)) (lf 3375485)) (node (node (lf 93091568025198314593337380) (lf 9298059827641410191404) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843413) (lf 129749620293640) (lf 1843413) (lf 1843413)) (lf 17249018101) (lf 1135014319756378152)))) (node (node (node (node (lf 1597579) (lf 819750793317302307) (lf 1597579) (lf 1597579)) (node (lf 93696104730988573316399126) (lf 9372080991117006307372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826971) (lf 1107999865461932040) (lf 1826971) (lf 1826971)) (lf 2089087)) (node (node (lf 122891) (lf 1144021520621748288) (lf 122891) (lf 122891)) (node (lf 8523341879) (lf 8265042165009354391606) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 140747018272782) (lf 7315693605) (lf 7315693605)) (lf 3522845)) (node (node (lf 99517413531813) (lf 6641611572038928285712) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 10402332680) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980484325) (lf 936857579513495608) (lf 16980484325) (lf 16980484325)) (lf 3375445)) (node (node (lf 11142112669538808283150) (lf 7896071247040891846696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15101206729) (lf 1108015258960576620) (lf 15101206729) (lf 15101206729)) (lf 139104664330421) (lf 878296495001272336))) (node (node (node (lf 13221798021) (lf 900827139937992756) (lf 13221798021) (lf 13221798021)) (node (lf 66524279119913) (lf 9298023799943902789678) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305037) (lf 639588116658765836) (lf 15101305037) (lf 15101305037)) (lf 141304358969537)) (node (node (lf 1225023080250851336) (lf 1008918479804039244) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1581247) (lf 9298059838636526469184) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 936857579513495574) (lf 7047274567) (lf 7047274567)) (lf 3309863)) (node (node (lf 100616656707719) (lf 7896017190651223769104) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162629) (lf 747675611723776014) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718383) (lf 8560181070686570725444) (lf 17114718383) (lf 17114718383)) (lf 3408225)) (node (node (lf 1581229) (lf 7822203208151649861676) (lf 1581229) (lf 1581229)) (node (lf 12544308438262509879364) (lf 882783596853706760) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 140204444672231) (lf 918841536031588368))) (node (node (node (lf 79791760605864921497911300) (lf 963870386754863158) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2056381) (lf 9298122879135705120814) (lf 2056381) (lf 2056381)) (node (lf 15101305041) (lf 7305658327697637818380) (lf 15101305041) (lf 15101305041)) (lf 3285391)) (node (node (lf 5704687637) (lf 1144031961552699459) (lf 5704687637) (lf 5704687637)) (node (lf 97926681115943859833552900) (lf 9372062987713613070400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 7674728330355460833316) (lf 15503777959) (lf 15503777959)) (lf 3424565)) (node (node (lf 31338833158153) (lf 7822320286348798918672) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793800333) (lf 1044926383417786406) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908945) (lf 9002947965552190685254) (lf 1908945) (lf 1908945)) (lf 3285391)) (node (node (lf 16308953267) (lf 7896026213243641315372) (lf 16308953267) (lf 16308953267)) (node (lf 16577650887) (lf 1044925280483049480) (lf 16577650887) (lf 16577650887)) (lf 2039929) (lf 1144021517400522768))) (node (node (node (lf 5167489029) (lf 954868679756505152) (lf 5167489029) (lf 5167489029)) (node (lf 499757) (lf 9298023803242437673012) (lf 499757) (lf 499757)) (node (lf 1925351) (lf 936826793187524622) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 1843393) (lf 8264898028930557345808) (lf 1843393) (lf 1843393)) (node (lf 8486466154191170060422) (lf 9150593983432754987092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 1044926379994841126) (lf 7449976939) (lf 7449976939)) (lf 3440961)) (node (node (lf 1417261) (lf 9371909838938003128336) (lf 1417261) (lf 1417261)) (node (lf 1504246260973486094) (lf 140750642700356) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 66528305913909) (lf 1153055658985029712) (lf 66528305913909) (lf 66528305913909)) (lf 3473789)) (node (node (lf 103366241173668) (lf 9150503889449974857772) (lf 103366241173668) (lf 103366241173668)) (node (lf 2040033) (lf 936856480001851400) (lf 2040033) (lf 2040033)) (lf 1024123) (lf 878307491996762156))))))
set_option maxRecDepth 524288 in
private def p21339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x83409d435f859e00f41af4063820e018a386c70d0ee619cc02582da9ce713fc28a4e71808e32ca3aac1a30cbd0d8638387750cea01821afc36105d50d561af8355084d0c8616884cf06421d5216dc2db00c139be2dd84909cdb1be43b5414d821e0532735c4d1063a12a427e4e3380da031405440658aba33ca031c4c91c650006031800100c939a66e286a29ccf041c264821702753996676837d1909398608384cb02751ae6083820d02761ae43b9867300c5090e0f18242805b2f740168ceb82ca334a016c02d19d60c0c1878ce300ae33246598e4f19de32b46698e57841a179c0f886e91c99393e006801b09660f2c1764ceb8086393c02b8cc9098232b40148cea9c9f0b6c6718043097e33ae03087518cf61be43ac84e885b700a4656402d99d6334c66f8bdd062a00b402182db0bbe17942f38cf319e233bc234856b0ea2015c02a83df09b6332464285d50982189c727819d19d91d465ee816519be0c5401684e119c60ca425f8061058e19d433d87750df21c1c38782dd05ee0ee41e7840285b7059418a804305b6338c02b8cc91966041c260820d1cc21d4409d42db82ca0c540168e56832b0654046833906c2337c01682da9cc7003400a849519d612640ca8cdf06c20232730c49509d5397e0f880e09cbb38d46424565897a05942dc82430aca078c2d34def80ae37ba72dc56b096612426d6c2cf1b59000e02380e70006018272cc303063613ac24c8cde98af00ac0138c56898f131c1e982f69caf38f40258e558eae0184115c73b0cf108a611482610455394e25385f909f938660828e189ca316840ed85a49c9b041c7264e4f820e056409c8e2b00c13936260804f02750be616882f88d7b041c067820d0276039c35e82078ebe1a3a101c20704b2080a725cd9901ed39261ef82f89c8f09dc138827313b1391620b8411055a18b2721c5c31bfd3906086803b024916ae14b86448b4b16ac23c85a484bf097c12b86370c5d38fe3bf86c98ec21b22566c57d0afe2b3271ec4bf09d538ee25b812c9c7301b40444c7580f631d23c6c2ab044517760d086010f1904660828031030a04622ecc5d90902177271bc7910def095438286f68dcf1dc437345d789aa189c2eb43af875e15c23b1c7750ec538d603680a69c67083c09d4e3180321242717c1d704d938b608784d90921341e6838c0f00a22fa2683c0490096341a715c0ad0ce538a671489450af624f2714c57d0afe25da713c05f0d5f1abc3ba86748ea302b43a84e25877e1df63be87238ee21c8a3bcc2950569199e3bc86670edf1cfc22a46698cd21dba711c2c705b538863b9870c9c3f106421283649c3b041408c460d8bfe183270dc2c709320c4416d4e1983da126c01a811a8dd3090c35c87730dd1024e2cf8618811f023c00780928c8b191422a4e178c0a11342e8862c9c2b0a8405180f89bf30a546fc4e138b3616342484e118502144c3084e0f88ae191615c861b8e8a1d1c38044078c0a0aa422586450c5a135414384410c36140c32d434f8896383a1a4c349080e0d3a707c6050c8a3836154862e87b30f6439586a49c17111c30d465b8c06186430d856b095a124232cc00b0cb61962704c6050b7618b420d85709c0f115c3118e058f0a1cf2701c4a905cd380624d81189bff0ab4315476587de0bf23aac3df05fd1bae22781028cbf043c269816b0295195e37486eb0cae197c3b2875508d716e423584ea9bfb110c1b44dfb83ae08926fcc277057118c630286309bef0b3c086803f004537d60da810288c7118c1ac83a486bb12bc1ae82e68d131dd43444df3896e00fc1754dd98eea1aba35bc56b0bb50c7e18f84d105f9199633286b68d43376435042fb85a20bea17ec2d105f937be1688dee8e37377407a466b8cd61c6c1bf4de99bd21a826f8c4310ce137761bf8ddd0d4d19c633886a09bdf137c17e414f821e053a6f6c57b0cce1de46d74deb8162040a6f4c7870e79379e16883008ed3376c22b47198f0e1c62345c75f0d151d763b4875c8dc715ac2d0466f8cde1b8a6f2c6030c35378e3ba87069bc31cf4394c7870e51377e6e2873e9bbb19ac38d46c78ef61b1a338c6710e7a115a6edcda50e7d37663c387768e5b1d1c396472b8cd21caa6ebc6df0ee21a626eac73f0d2f199c34b80ee8c57181431547538e0e1dd43a94dd38afa09f43074dd18cda1e026e7c7850eed372e13d8dca845b08b413381aa9b9b0444089826c9b5f17fc6d74dcb8bfe10f42be860e9b9319ac34380bc9b8f1bf46e2c77b0d2d1b0e6d982b482e7195c36181729b8709dc13989f68dbb1dec36e4dc185a60b542134dbf87520f0a6dec3a907b136e60eb8db89b7702646d14db982ea0a241364db7887a03ba6dac5ff047a15f415a860d1b67369437e4db1839e08626d7c43d0c1d36b625982ec815b1dcc35c40ab815600540564dab8df60ad26d4c7911b4f0ad4381c66f0e051b5633786d48e97195c3a584728f1b188c3c686d18ec21b42366c7870d9936963bd87789b470a5c6d0c2b901f2367e37d8d9d8f0e1a826cdc0f91b331e3c354c7470d511e163c387849b2f0ae46cac7850f0e1bea4b7c2950d3b09d415c80770e0203c4336c66d0d390af603b80f1017a1a5c3bd868485770aec4ff807912310aee03b808112dd091e15e82470575364e218827501dd3646284826b084d) (ReplayFast.packedGroup 6 0x2cc033808319f205546898057063b0dd418f8d78810730bc0138151095604a40bf808306720c746ab83410abe35e218ec31d05d5265e6178c57132e360a62bc05502a230bc0ae8d130346137e26f814a934730bc1be8cab13462f766c189af82ca34d24d1cc2f132f12fc3c3cd1302b234d23bacc2f0eea33e43bdc15f1a691dd669a8151185e05946c181910ec119fe33f8082806f00dc0f6811a8ee7013c106813a8ee3075c15582268ed711d417e4761895604a2122c4d3095605360a6814b02560914094475f9c6e1892399c4b702511c4e2a88d8c8d671a2c359436d86060c6c0ca8d56827313040ae813886cf0d9c20a836c835306a4389456f8e6600ca1dac3b50ade03523acc2c302051d5639e84548e9f1a7c078468d8d921a323a6c4550d221cfa3a3c1d703fd1d1626e814a875f077c1d746b7899e1ada39dc4410ac91c9621f8362806700cc392473988420d9239bc207001508b6155822c8e6b0d0471147338ea60652390c72119ca0c4466e473189ae0bfa392c3411c351c86185830519c11c762b884908e2b0694389c4d902951c36345800a8e0f137c17f470589a20bfa04ec09d0cb11be621884548d73056435c42bd84fe0af2304c6091b2111ae167846a8deb0b3c72d46f3820a3802203c5ff1c21024e3018092869f101c1a746138bfe184a08ec1050239046e082811a85bf0b1c16f4137820e04da17bc2c905ed04e608381388c4b180431246218c021882378c5ff1ba5183e2ff860e8c2317fc30846238c02188a355c7050d551a7e382869e8d271d1c34946ef8e8e1d12376c7470e49075637c81d48cc71be4331467b8df219ea330c73b0cc11ba63b087148d0f1d8434346df8ee21b7a348c77b0d2119f63bd867c8dcb1dec38946bd8f0e1af2035c78700d51b663c386e48cbb1d7c32e46818eea1a021d5c773075519563b9865488e71d3c23946d78e9a11ca207c739081d1afe39a840e8d7b1cc420746938e6e103a348c733081d0eae38e83aa84ab1bcc12a468d8dea095233ec6f104a9075636c81d48cbb1b5c0ea406b8cfa01aa005c65d0015195632a800a8cc3198400546638cc6002a33cc4d705f1181e0868e3a875f181c1d74119893e046212fc44b04bd195e3018e0a8c5f058470c462d8c0a38321aec2cf06b918a61678e0281ab03a406a45718c0e15c20bec11102f9187630286288c33181431646178c0a18ba0a5c10f029505260878148866f0b4c19b412d821a04b2095c10d0255049e0868126825304340944147821e051a174c2cf05d10bbe16782ee8a13182428446158c0618622dcc6030c2d1596301861485ff0b4417f41e1822607821dbc2d5076d0496086812489db180c30e44c7850636ba175c2cf05d50b9e16782e6897f014c3aa44bd855a385a25cc2cf1be511ae1ad82ea86bf008c241814a860312bc1af4245855636e2121c4d50a061242032c4bf042217941e986570489000e0328bdd19d62f74738800280c7136c724400399a62f74656802900060c0c032831519be0c3c67182431966033c03183cf07be33c425e82110d1a039c34986910df21cec3b586ed0b72159c67784b319e617dc2b2406380060c0c0328bdd061e338c6698cad062a337c65986e9059e138417f84b909b6137c6788229199205bc10880630d7a1bbc1e883ff07f626644cb842b08a60efc39f82dd8ef61c82121c2cf00ca179c2f28cef19e2393c1ef84db05fd00b66e382b280072f74032802d04860f3c1ef8cf11966334c2f28211000612f423542db858e0b72121c2431ce22f72121ccd304860b6c5ee424397ba39c4121413b820e04ea121c6790e761afc33d86f90eb200b416880651966090c2638cc900ae137c18082ff19e212f472c44c7820e130473a4301860200b2121c6790e761afc33d86f90eb20b4403285e519e2136c2638e3d041233b472684bb1992015c17f831b19be065624c84e8805b338c6698195199232cc5ee804b00ca12fc1648e610d7233a40128c5701621aec3ba8707005a026472e419597ba012c03284bf05921c34659824319a601940ca8cf10bca0f4c4d78401134506561218cd317ba012c0ca86f90cf60b6a0cac4dd021e019425f8759032a052c0298c8506fa33b42768e3d80ca177c2f38cef19e615ac31385d484872f740258065097e0b24121870d879e1c3417b470f8166017a121cbdd0096090c16d419583460694732402d81622f7403280151cc6065401644c780ca177c2f385db0ad633ba121cbdd19a632cc03284e102de012c164867b0cf21be439d870f0eb21bb42638cf109ba39ec71e8493092e12646778cdf0be615ac1e585db0b4e08241214e7b80ca13840b78bdd00960b24659867b0df21c3c2638cf109ba334c2ef85e719de33cc2b585d50bb6189c09e8ced06fa321473cc0c9015511ae3ac876b08d5000e37c867b0d26000a72fc02900c10c0626d82d10601395e6f782288ddf334c168806519661ba417f84db09be33c411485e50422266a374c06500ae393c6648e5719dd0c0602b830080c707c42f18159041e1ba4031468f8f0e1bbc12a46778d1e1d7c33b468d84220f2c72f8cef0d1a159c2f186f90ed616e272fc3b9079632b467780cf1cbd39de14482049cdb15ac2ea4e6182b201847158ce9841a3982360c5b91cda1b02176c2cf05d901960328ce89ceb)) (q (ReplayFast.packedGroup 6 0x2c5c05980b516412c5e58b80b716692cbe58c8b2f01722d0a70dc2751c330a5c6d5ce151b3a36aa35ccb61169e2e0c5b48b8d09960c3435c470d8e1a03822e3c5c7044d385e31986149c232574040890e9c1b16242b8432386460f2c1734e0b88fe14ba701c90f00f227ba023c04700b513ee27d83289c030a5c15b4b319c020d0c19f8b309c032cd41a28b728127111414580929be30204078431f870a10b404080f1063e37c26f9c2cf05a60d8a6f8c42d0695374e28f85170921373e2c7859d092136e61b68e0508a936be24084750b4d3646291836a9b1b10c467c4d8b9bbe11526c4c38d1b0710c46bcccf91ad3377c22b4d5781320e346f880f89a6b01640604d1381f2063e6f484548317063c124818a99f309fc03b80f099e7351c60b83091ab533c6182831317e133be1398b9e99db2f8467a815d199916a624385a899d71704226861899d3148c1b14ce5827a08a2671c64119bf14fc6694cdd8ba2089a274c23d09d1334e15786169993028c29a81a0998b36543104cb389ba0522658c42f0de132b61438de49957014c0a34c85854a188a36fc1e50d1d07de36f81f698f71134316456d896204a21dbc56d076d315e34786c503111b4e36981a0985f12c40934bdd8b861862369c6a90da51b2e365866d01e52e8609384b5096213b25cfc1710319101e21c8406973b18ec4d7c53f1c850d2e196834a934719244cbc5950c291b5e0a1878c8cc3198436b4787853219ca3bdc2990c411dce3c183dc8ecb09f42c2860e86b30a942d7835907b91abe14686ae8eaf08ec15a475383ae08023a8c41d06d11a4e34987808e5b1b0c307472783f219be33787268e3716b41144713856a36cc308470f87da0fdc55c8ab701ca16cc6de46f38dce1a92357c4410d5d136626c81488dab1e1431143b183ba0ec406a46b58d3e1c9a357c64d096d19ce2d7862089d70a0c21e850b0c2113a62bf85ea897715cc10044b78a4a379224cce3f0311125e1528d9b0c41124e26d82f888ef14d4311446b81ca0bcc38d4463886a15ec30743dd8af6131a1e4c6930f1d0dde2da862086db0a7c2d88620868f0c7c1a3436184f210cc040835b81be03ca1accdcf0c410d462698148863f1ba434d431d8e5a1e3a18cc4b5024d0bde2d6822685df12ac0934139824e049423a800d029500de34386a6800300dc3578000815b126c01586750ce6376405686f3023604e413c81710982012409c813b039e0a6c33e86cf03410b6e225861883531b54207413780a606a204ec673015a19d40838773041a033c237809d026d00a63898028848b1bec15c422b896e09120cac7651bcd031e01e82e8810712dc01f82ee80c305f4136405d890e11dc2d3402980523312021c027008a1c3a014c043185e00a463d802700ba011c03080c719f230bc0238043005231ec6c480831b0612ec02e86750456378c3ab81951af20dc402580331ad2124c24b8d571b1600fc1b683cb05d906561158757018e33e40218d890106360c25d805d09d2065424984971aae362c19183cb048b00fc17640c7985e010c0148c7b1b12020c6c184bb00ba126c2748047004e3952025c027097602e4025406d8ea6388a025c75100bd010e0418d83198a010c67c849b018d010e6178cc5008e00a463d83030106360c18b8d79061e35a418a8d570086009c02e8ba1173a12e41a883590096016c17d8673015a01b2063c02918f60c0c0418d83185e0c5c6bc830f1ad20c546ab8043004e0174023805b185e020c6c183151aae0c3c6b483171af20c0c0148c7b004e01745d08b9d0cea19cc6ec80ad023601b4063824500960d4417e847508fe0bac0078336848b0d641e482e7096632c40f98d8a80db020c6c18d89185e015c02a806c818f30bc0418d83061e35a418182fa80db344c0638caa80970f741ed8426808730bc5d08b9d016202cc655805508ce0bec23183a507ba0f6c1a884268053020c6c1805d185e00a41818317061e0c546bc8d691aae00f41ad806d09720ba424984b319f20ee46c5802b196233140f980cf063e046a014cc2f0052011465580491a26010c0d18e328053020c6c1804b19f2126c014805d185e018433a8dd9023634d40f68cb0809700a402e8c2f009632ac022806100960914655404b809635a402a80c31c69091661780450076020c6c18d890ce608ac0568757048a344c063c19d027101b618c82da80973624025837d06e232ac0638d78809701b401e803b1aae33e4658805d185e012c17b822b1cbd0bde0418d830932017435a80371a6901b66c4806d06fa32aa122cd890106360c25d805d0322059c0948493096a34d427585e71b1500a66178029196101b6617806d005633e40c88e3880db01b41228d57063a35e41ad808a848b30bc025805d06c2020c6c18499185e012c0378d89097601745cf80610ce6388417b837706e2091216dc03d08d5091616d8e2308660ea41a586e90d7d05a60b482448e6b129439a477586661422359c1d7044d1a061a080c911f90c7e35980e0863b0dc46c440838aba363202ecd8900ba020c6c1800d185e1e1c25f8cab06fa0c746b44083935e30ba02ecd89185e1dd463d805d17ba020c67c8151185e2e845ce8d3502b2344c12280570abe35a41868d7881071dec617405d985e009c4d18d69132e32ac02280b300ba19d43408bdd185e) (q (ReplayFast.packedGroup 6 0x1ae03581869c4301bc0784e1d93c20c8455344bb84ea12ea32bc5230cad381e13a809c9c0b26cc0988a649bef36746f8c2971629378e13b8dba9b4336844f0436f931a27cc02c809906dd2da65b486fa9b930bdc2124db5830e04541014ba3931a2e8c4d24d91853236426d3c6111ba205aa3a8c4110ea103d66ce86cd01ea1a3a6d0c36d142936463bb87831a1709ac6d34cef87ce2c2a66ec17103111fc64c687f30fe200aa5d1c43d17370e2c15e4b998c76390a5cbc0f907162e366e486a68e1b1ae450645338d72270a262c6b913c10dfe1c582f306fd0dbe1c5803683a7039415981d19b3e03da0d0c19f04a6087a099c09705421c3407c406b822a07fa015c09b053605c414085ff087a01dc15e86b90d2a1a6c366868f0d0e1b240cf81a103a2074c05d818d030e1314099853306de1444015806b0cc12e2e04b82a101f12e0e6e884c696ef33bc5b5c6c90d352da66ce8b1496bf2da45af89b096d3090411a8aac96cf0e1c05e4b6588461a8a5b0c5a104012d7e11b899896bb371c15c4b5781323682122cd9d04892d56170836696a7367470a4b5183ae108a386c70d0d45076e0ed8570969f202c4078490969b076c2c58e08968f1844399c7330f052d1643382350fe91b4e25382028b2f165c2fe42139c2a0a8436940f5833e084c07a4b438dd20d2a296c2810872144c30887810cda14b23c6c5cf0f192d0601d876096530a545944b3987ce2b3a594c29314592c960248491003e02a2591c09701f12c8607280f48b8b0274578447988f211d42ed42058b8a0812358c75d0d612c7e70a8990963b38545314b1b8dfa37140b54b199686342a060c06f01812c5604c80f88a87150c248478d8b9612421a5c38706951d96037816a8e6b15043ba47338e060ae238ec1770a111c5607280f68e1f075c09e470d9b8a1ae2383ca190d7310f467c4681828a08922e2c267032d14f62de85c5092114e629c853d092111ae14e846a8cf71804703431f84fe0c7a2b7c3110add19d61568cdc8cbb111c6c843ab859a0eaa0eac10b03a91966085865c82e704240b9462f84fe14b21bbc29f06ed069614581a482d70a0c0b54609886a1d92031c2d100c5181e13b8db4807f00fc399405780ae1c1a2b6c03f0c0d090e154862d04861862296c43b1be112ee21d82b71b8e37c2252c7830e0637e2212c2a50c41108e6d284bb098d04f609e878c884310841e643d988960ab430c432384e60aca190c43719f109ae6ce878501ee0844310409d88760272134c6430c5909361ec80f6843b08d4123403781f200dc05f421b80ce00bc386420d88aa381431041a7865a10cc20741a58b2a16e20d1c27708c505ae21e80f082770aa409d8abb055e28cc70a86a50e560ab454a870f07fe2af20b3cd9d01f104ee15486ea815b14b432b409d80f203c2041c2af0a7e18aa02fc5bf1cdd016e10e824d04350116267804480a7164c30a4049803638c2022c5f509f9010e0008555008a014c021404580922c8c58e815b163d010e2ac804302a200e400687150aaa011402f805b16ca05945c5405f96d605945cc405b86ea2d140b28b40808b2c8458c83751651010e0218b1f008a155459140438086155402d40438aaa010a025c05f16362c740a98b1e80930124025405f80be057c0ac8b5080bf2d740aa8b5280b72d9c0b18b5280870594021404b96ce05745ae404982ca05645af404582c2059458d40439646057c5aa4039832615b2000c001171a0334233810305862e8a019c4b30645009e1e585a680032da400082cf004e2ce401e804b00722d84592804300922d1c02280b700662d5c0158b4f169a027402d404b970601241b98b46807303a4075810f00ae008a000c03316ae2ddc252803901622c941898043169a00045b440438066012c5ab403987022ddc0248b4700662d5c0138b39008605fc59280b70626011401c804b82be2da201cc4a50072389c70e40498092009c59c80c50096069c055404b97060dc45cd4049804e2ce41c080c5008603ac02a81af0149010e212841901d6023c044803d06c500ce0138b39007603ac0c880cb0111009e0218b470066009c0298b608067012c5928381084a1064037836906060c4c25c8b76804f2c9432c804b164a02e40218b470702109420c806f06d203a40758027172e00cc6fb816d0d022dda019c049025e015435c4027964a02e4013804900be19d46f1804b0702109420c806f06d200cc5bb84b907f2020a025cb25004e02e40218b1516ae04ec5cb831702c6126c0b38b610092012c056805e82cf010c5a380538346014a09dcb5702762ddc0b5826b00de09740cb816682d712a41678b250702109420c806f06d2107c134842306060c3410682eb0c522e0c304800d0022134419083cb0e39059e59280b900862d1c1c08425083201bc1b483250192384209dcb25004e02e40218b4706261cd438584bf0cf62d84024815500bd010e592804306ea2e6a021cb69027608340d2815102ce05ac0218b57172e19d46ec862f169906960d284df06e62e0a09dcb61027619660ac8b6882770dd45cd820d008638ac09d420d862e15345cb413b80ce01145b08b4f020e009c0218675041a04ec2378659019e2d32106c20d16d102be1fe83ed05f1014e0758053015d2d0e0ab8002965f10f4141861089bf015c26f4b17965e) (ReplayFast.packedGroup 6 0x440454b1f8b6216d45834b1d9cbe1bea45dcc6517e602cc64b45438a82150a3f8c2930b6233141234761803e004c044426b853e09ac34a470d854a03da383c28b0b3e111427646e59b3a1b4e15280f88843110c210836a8d6f056c5f640258162040c0da80248ceb0a4c15944ab89561b4a328c03f06cd121e243847f0bb517166d486228adf32141528d9a89830a7458a4215853e109410a80f6896b1b5434a44778516165470b436f863a0f521a5cd95064309cc15c420b917622fc01141fd8f0a37220eac2ad17b906360ff84b50401059e0ea8472826b1e3c312402b888e00aa012c0251bd500ae29184ec804b00ac14580250c9e024c2dc86150cae142c2088135031a059c2a38268831b09fc03b817106422dac0c64167826a0094015828b0c9e185421485b90a16195c5e18a190546059c3518e6082cf2f0c4fe80790dca0d2a09ac02500560a2c3278615085216e4285865701262f0c4e18a5100ee0c845a1869a805739c401540f585320ae2036c2a308ed018603b803b82e2061a015c025178600ac56c8a3b13da0a0435c807702e21a6c3648db480570a140128bc300560aa432181c51cf2026401d806101ea05c4100806d03ae36740b38e7503f903d604c8bc3142e28544c682a11c2a0dbc3518dc504020fe40eb8a051c3a39d42bd8131192101860128bc30ea604d201dc099004a2f0c10081cd03ae04d40b38e75053603d40988b3f08020dbc13f81710d1e01b2015c2850056018401d406d80ee09fc3628db4807700945e182a1007608040e685c502e209fc300867d0d462c8a01dcbc30076075c26040618ca200ac1428025178608041508061039a075c74c81c500da04c410581710ade17165888d350e0d15be03b827f1786180434786f70d2a1b143c886b90ec1082e50b8a1907e2082a015cbc3005500960128dea825f36cc2634025825e0092299cb530d2904be09785330b3e0a143278657054234d4190c27f06421712299c12f0b3e0a1452a807706421a6c34385330c72195c04c8b6714a114ce19086951b3a299c124c2a5162904be5e182850c9e195c4fe89c305422c8c0e286a31b8a027412486a70da22f0c4e182a1012e26340cf812f0262278415f8e7a89cf075c33a4025838a0092262cb830d71130650c8e611b323682253cb6b030d00ee5e18a1716ca3982012c025050a1d1c01d406d854226cc4c68d350d7100ee0128bc300760aa43218e75013239e409a8167053601b407a403b816202ac01d4495895a129c2b1420b85362c8c10586a30b6a3714386421f97ca2f5c0b08be884170a6c59186a30d4a3714373870d01ca087a01dc0251786026401d8e99053603d4036814909a60b0c64f406d826201b45dd40f5936626342ff828102e203d435c41fd963e2c7409882391915062e29d862a826b29945168533053a388a036c1311916057c64040619c661a0a01dca2d14ce0a7c53285331cd203e2012c025096a2f0c094800d057e07f41058e7a8057299c1528e92804b02c425a8bc30252003c00680a500760afc01f8147004a018404c806d026a059c0c58c99177a3254645815d058e041c0158e0482cf2abc26286950542059a0c5cbbf0fe226ca015c02b131904d6321854d0c5a18ac22686b680db264451689c314c601dc11c8c3e80c33a0474a80971d3204c46458e970abe2efa012c0b1178612d4094803b001e003405282bf004a07f401f8115050a1664328806d0c0a17cc30c862b083e14dc030406d828e01b428585590aaa062c04b8e991d2e323c09a8131193230fc64a856f192d062e53289c30a6601dc34d86c9031501b62ef81471d2a025c74c8ba3191e326c64c8c3f177a3254645849509820c54273834500d92e8e2af8ba3187e325c74dc0b917793a6655784c515621a541518e32991f0a6c5df89b3131a26ac2ff8283064205c407ac0f50d292efe0988c8f02ca2eea5d1c1470abe13dc1b380991d2e38145d1815902622e9c5e08bbf06822a8274bcc3d191a02e45dd4e95945a299c14f8e929d0326d44cc80991d0226c2749ca651c4614ca04dc38701353a46285834a9d1f16cc05ec3a90499026e04d80bc9d1b0a242ce852b0b713a2e6ce8b8a9d130a0c04e4e878b5e125a742c2831b6d3a0e55685af1555369e1838c0c89bb0a0c21e8da68417052c26e82268337082c0cd4e818b62125a732ce6517d92f0e0df8dea97732ee45de816117852cae5a48b2b01662cf264fcbc91952059464f4e4b8262340a3b9c2831b6e1a7c3b9475f854a0ddc0728e4a841f0a8c339419b8536083c0cd875e9cff0fc45674e7d9a062fb40af8cce84470a9c1114e7b83ae088a73ac4d9196618aa738c2b11bd539be21c83430c2139965f18157185138167028aae9cc709dc3074e619646270a72fc785084939762ca8e5b85161d4a71cc5250c8e069234bc6970df934d67348b228ec326cc50b8203022a00fc0c5850b1cb613dc3b08aed007638e469a8af907020d9a72dc5fd080216b45768d350702189429885629cb31664101406b8df61bf434786c7039a01aa72ac59505160802726c6330b86391430a4e49855a170c1134e3f8a160632283c50702f938f658a8099171938ee072824c9c730e4469a4e37826205c40cf4e3596a61bea719cd9d164538c65ae809c9c5739a404e4e279b82196a711ce691629)))) (q (q (ReplayFast.packedGroup 6 0xe0414182cf08c61e04336816b00de3bbc7758e1f082e0fbc0b4c57b0c120e0421e82d10036004c1678455109a235c19484e10bd216b42d785b3040623c44338169055a37ea777c0210036004c00f86f904153bb614c82b69dc710fc7754e6f8f9a009442648a5850637146d28e6f02d50d061a0833f09b9117e6e28da51d0a0ef426344518506004c00f84511142117c3dc808b00f202746e2869f0e7e1e0c37c8b2f115211a41678c6b067e119c63c445f81fa117a42cc6050896370241fc2cf05aa369426384658ae60f3222fc451114210f445484550e7e371431781c11005114621e84650702117c23388a908aa114441f873f0886371445283bd1d0920fe21e82cf05aa1154228873f0ae6371474283bd079a229222fc45f08cb10f41678eeb087e22a4771845488bf20fc45482df88ca117c16f483f87020a0c21e82cf08b2114439e873f0ae636746e28da502d62cbc037850b08422294304857b107e22b41f888a70e2a21640eb8201050a16ac43b4eeb85a60b3c6f983650a1601bc26e42df859e2df45c0845d1b8105361de82de8093043c248804900260532774c59f0ea539f601288fe9b93037c4af4b4189fe061428a473988861ce41e641358546385429a86a90269268e14584411345128e38086ef0df1047611b8674806b00d4251811c82a739f40ac815317c505b60b681911681331614c8cc501e934066e482b297cf054c5f34ccd999a2f845fb815317d53336680815f02b23332680ccd702aa3402773c0cd01960d9a772c2870b71376e144811f0409114621e84511bb6131a771c73f1b8a36940b58b2f00de2efa372c6e5048d3b862f182b69d6f165475b4edf8a463b4a76ec5230c6a159276dc2870c9e195a74ac64b1d293b66157862a9daf045c0014ed589a20be2769c64703cd36a6138823d1b513b4628d87749d9f0a943394c838c7212f25dccbb919051646146859096430a74590473582f61cd2766c29f14493b0e13a8ec29d971cfc37c44a5894a101a36ac6d508a928c614c8295052628c2764c2810c1d3b1e13f80f09d8b095c113435f821e0d7a761c02d01e13ace2548eb29d830c6c2014ea1812e3a8275fc2a504193af65128a410ebe28e275dc015001a02225decbbd08ad0bae01e82ea8cf70a9433d4bf197de0c1c5f84eb99a320c246904eb7851613b236ac6d50e793ad6115819106cd3ace01e82ec9ca309d407840f584ee03d21d9c4b31ca103561d980d4897312e417384b304053ac625482ec9d5f16c42da8ad09d5b367c190498f8516373c2764363888e0d8a043c08700450766150898e81ab076406a4e0b88ea382a755c29705713aa6490871512553356007800d0149332e16e83be998f37143174b31966200025efc4af05cd2ef66f480f6831f063c07b421f977a056c5ef815702c6087a0adcbbd02ca056c10f4bdf97b205746634bbd97be2ef40a9815f043d2f7e66a8ccb02b22f7a753cdb3048d398e24084750b411cce13b87331cc53a9627285ee8d87068c13b86c29d47115c6f480f89d430a846894a43872a0e4c5214b61852e344a0c6c2010ad606345b04e9f84e609dc48d4e9d891a120c2ed4e69970639a438a4e7b8c5e371c1904da9853236a43394e41891a11ec2d341e7888a079a647ce4106cd0e9e1d383e08087106464780429c6715fc73d460d8c1a38cc547460d8afa1832592ce79164908c61188999132a08bc4d04cff801e00340534c99847608fc56b4bbd99fe05545fa4bb9977205945de4c83990632640b18bb883c3078413645918a5616442dc435b839e086614e8218830f09ec21b835a81e736cc3bc40db81b6061c0794b2385462c8a306c57b1511079613c818103de07943064e99863230bc2dc4e97839e39ea74ac28700a53a4e13881f89d1705c413c867c83d31b1c33e81e903113a0e13a8dba815b0a340564e2b9c562c52740c28d0b1218526dbc28d04d92e8e5d18db69cf709ec5a18b829cf3007400c80a49ce30f9c5794e618ae616b42f54e338afe2c0264bc5b1163932466488a7b192e29ba648ce33192e3242719cad704662a622e2c2990b892c7e58f8e829c6309c46ca4e1d84ea0ae270bc2451645184e28585730c25381613a8e309ba337145c14609970637443044dc99b8e2e0a379cdc50de5368620083a480a711140294b4381be2d0a6cdc7770d2a09ec6db81eb098d1b9637286fa9b2b0a6464fc23d056d326e2918564992f08bc11b8a8c992308f455642559b3a1e143698c85012a32420fbc1f704a9325616782d30ec21972645c4471915324629881aa991f142c6564c8b8a5232062c8856498cb0a946ce878501ee19cc21285b101cd2fa606f857f03f11a365c18a0483db096411341e78b2615920c3c1ed03ce1a340c340db84f2036a5f2c1c502052f763518e148def367412446f38dfa03d2331c1cf15310c8e14186f284a70a5419140db8d2a1a6c34786c904a607940c340d781ae036c331460d8dee1e0c3064bd78d722f0e1528e228d8b3a2c3624bbf8a160d9a5aac39716a92ef60af8c8680c3045c0304bbb9b6e336c5d1c1f3098d2e0e13d843701be03ba38ac29d0e292d9e65984d90c611bce6e28da51b6e07c4263421981ca086437980f696cb045c66d412f84ee04bc1594231846229bc11d8a98846308c411a8a7a9687375c0fc4b3f803a) (q (ReplayFast.packedGroup 6 0x30842fd88e50a921bc460d8e6f01860df45e041bb80a20b442ae8d62829b0c546d3410580a200d421e80210036004c167801f020a182416c8e6f04160d9c2858b2f0f0219b474283bd01f6223414b8732820b014401a82d11bf6041434f8783165e0d146368309176104160288dfb00fe0a0c244848308f61234317809d169e06ec3e640d182a20b3c22c873f1b8a369422f81051d0a05ac2638b2f005e01bc250850b06ce053445b870b0cca046400180d11082047c40386b9038e1efa068c57d0439030616780510182353c1688d3d006a2ffc187855d1a8d030601a82d1059e03040688d3f029f0c5c5fe40d185a20b3c060855d1a89030601a82cf061a302c01a830b061a0b3c6008035061a0b3c2a48371180901fe028803501a20c0c241847b05a20b3c03f8bff1842303418380c080ff0c0c241847b05a2053c1828311182a01fc607414f8606120c23d82d1059e302c5fe830b00fe3002068c051006a0c0c241847b05a20b3c0a780d10e7e1164189830d062e351403f8d3e81a300d4141843d059e37146d280d102d62cbc037850b06ce1fb402c87bf01f616ac43d414f80a200d414182cf0fea01643e680fb111a3aac37e8dc51b4a05ac597850b01a201bc1b388be81a300d4181848308f60b4416788a5020a353c69e830f018333cc03fc5fb09f90146028807f0fea030406680130042007c00d820b006a0b4416787cd011601e402c8baf176e2eb4183855b17650306028807f0fea03444658381006a110c41f8685019a1f3402c80c108861224241847b05a61234167814f06d615cc2628527169d053e16782d503e101fe068805111960b3c16a807f029e22fc0f8c4430799053e03f8051029e2394244848308f612340f88407037a2d3a0f8c05105061224241847b091a1e043c1866d0e063a2431787cd169e03ec4468e01023a08f4433884d05121d4a03fc051029e0a0c305847b091a15cc2d184c703c61e0c737870300fd053e068805102570fec465405181a20e0401a843d059e033416f84590e7a1cfc6ce8dc51b4a3a140b584c7165e01bc2b9850b08421f0c35c8809029e234c02887ef1bb6211437881f1119e04ac0f980b30da507ce16882cf17e217ec5fa412b85a20b3c6928d1d06122fea028c38101a20b7c22c873f1b8a05ac0378da5165e142c74282cf098e15cc21080cd0f861ae424e802f0e921c0c19c803505a2054402c8051181630540a683070e1230a43ae854b1ce630ca028c0131b8a1f0c35c88091b4a2cbc28584c70ae605ac0378e8508f60144422812b03e207cc5ec414f8702034416f84590e7e37140b5806f1b4a2cbc28582cf098e15cc21080cd0f861ae440482d306d6104401a8303090611ec0de87ef00b2053c46784fd09ca1584614414f8fde120c00d863b03aa06bc42e814f105204c45f642df819a00d418183a4843b0fec46041698212042c33e40d181a203346fa40d1887a0e0406884590e7e37147428da5098e0eec39e85ff0d7a0cc4197832d0aee160406c8169019a1e4c1c084590e7e36945978dc502d63a14017803505a20b14010801b0026007c3d28d890a2a1fec3ad81bd0caa1d2c3f3835f0abe138c68341698702034420b845881a318240668e6e80ff03ec755888c806b01fc10e80d1119618247378451074200d4068807f043a232c22f876d02d21144305847b05a2123416782df077a10041f783290b42239446b8cc309c2357c1e985e885bf01fc10e80d1119611443b9840111c908760b4810788ce11a422d846117222e546e040d187f2114203fc169087a115c068807f08a20b3c39f8dc51b4a05ac597806f0a160e5c1b340d1806a034439f81059b8a36940b58345165d03460b4843d08ad01fe0b48459006a114439f845f1c3d01d603c834680a3376c14484230fde0b0c0eb8881043a217201ac0350802114201ac16905be00d41f940498e7e116201ac16905be0c9c037803500920b3c2288283087a115c39f8da5165e118c7714049887a0b3c460834106cd00d603c8081006a1f4c0e08812806b05a416f845900ea020403f8283087a1cf439f8da5098e2cbc23186f10aea0cf42868da5165e131c24e8dc51d0a05a41938451087a17fc27d82d1059e34f45b98b750912120c23d82c5091a1af4068803500060124682810700a2132c330403581a2041401a86ad0caa0bd41d544fb85a20b3c27d441796a61cf21f9c43d1ad205aa193c561064d0d062858769165d0c9e06682cf02d20b7c228832708b2355439f8da5098e0d042f38d1c86830e5c3e98013059e007c04588c100f231aa16fc16908a20b7c1a083a11cde18241fc88ca868311440b482df07f22394305847b091a0b3c46585a10af6352a16fc2cf05be11a46a7416988a20d041fe828307e6100420b83811bf623946f68168882f22941f9816907f20ff4465416987e60fbc305847b091a0ee42d0816907fa23920b4c76d0e7e0b3c2bd8d5916f62de4234816887e710f41f988a50edd0fce21e876f07020b3c6e28da502d62cbc037850b06ce387c1418463080223021a0c45106820e0420b83f31bf610f422a873f1b4a2cbc1678dc502d601bc771c50b06ce387e1fc88b687e70e041f98ee3116d37ee46588bf08863baa20bc34108a2117c39f876d08020ff41dc843d0c1611ec24685a1082e1154472441787fa) (ReplayFast.packedGroup 6 0x23141c2803500a2231421684570e921c0c39f8dc50aa6008400d8013059e007c2a382471af604f419c81af037a06443fc835f02a504f6462862f10390146028813d0a9e0d92028c03500a214c41f944039816117c60a43f387e6100a028c431070204f401a853100a2114447d4051889e0142250c4a1096e361c2f18d32896f17842f38d3a894334e46c785e51b0911963ff862f10f5117e1838c2888b3041c0304451854a1b52221c28b132d10a66b4862e8807030447d43f3886219ea0f0c2971c3905f60be81e0878f0b4416783c719e60c1c1f0c30f17fd0f3614b8d56878f0b441678d3d029a356a1dec6e90e8500d601a843104ea16ac01a43ab8c360ada1cccd8b0c5d0d960f980ad19290d1e11b824685a71cf437c40bf870a115a01ac0bf01f602fc169803508a61cf46ce8e15036e2092197cd9d0e290b4e217842d113207cc43d42b38ce2385210cc88705e621da0a5c57d085e09f43b4860e817f00d410c82d30dd6007c00d80a7090611ec00981bf036a04a40a580bf0fce0acc3f140bf836a06fc04c832f017e00dc34282a11b8a36343fd432f865e32342af821e865f05540ae80030abe321a169c219038a06c40de88250ffe0ace70a86a31b8a363210cc0350f6a071406087d9003e004c76d808b0f7e0a1c32182a90c0a1e6402187990912120c23d82d10036004c00f81bf036a04a43cf80a90f4a052c0be808104da086409887af03ae1eac08b800318aa30ec2a9837d18b1086662f8c3d18c20df42a98c628377055c6544035837600d410c8edb01820cba01ac1bb03e603ec01a889884330e343da4035871200d20ddc1bb04170e141c680fb0f7d06ee1c2887a825710dc2bf8dbe814b0a3429285b881230a3425b406182562394010801b0026007c030888d04ea024473787cd047a0294105809d1b8a1bf414b83aa814b39bc030888d04ea06ec05282d3059e197464a806f015a03b431a8dc511e21bf46ca4091837602440f9c39d027b111c0f9409180c2223409588e5014a0244426823d027a232c720857f195d04f61fc81bb00c2223409588e50122213411e8218812306ec09e809106ca232a048c0a500c2223413a80130042007c00d820b087603bc6e286fd0d321c8c34a8785025623940dd8489090611ec2468091169e149415988a905b20f1c2b985b90c6a23c414c8ee10ef50ace0528061111a09d40778dc50dfa1a64391812b11ca06ec1f7834711ae1fd46df82410ae616e431a8399056d02460528061111a09d40098021003e006c105843b01de1a543c2812b11ca06ec167817f0102024462682b305b218d445488f107de0a6433988d6856702040528061111a09d421d80ef1b8a1bf434c87230d361b2409588e503760b3c62682d911520fbc1a388d70fea36fc1208573056616e41278e3e87772e0c35a83c287570184159888c868b0d1475c8bf4842705c40518212825701844468275014a0a5c15c86fd1b8a03bc21b812a87330a64478433d888a0c0e32785251959018619e88eb036a20bc181884d04f602940e281c9037e3b6c3fa87cd101e22fc030807708761b2a19ec60b03750c0e0f1830285ab193c049424d9b66380209ec28b0375029605282d1059e04f41f8840107f6235c45488cb0752037c426824d05aa219c0728cb517960c2465b42d583ae39540dd424d911a09340dd42c583ae3922126c2970b2a0a2c101820103ae219c5a280e50e2a047c12686a3101e16d46e288f10c5e0cf423b421985a20b3c454834509060b541f38445079a235c1798d21038e394a09ec8e5043222a4052888d04ea0b4416782d5027a38041a282c50dfe10a421b8669119611942f7413d91ca0a5c11e82370482213443387f503ae04f4417836b9c6a0ae2162c8e5043222a4052888d00a223ac14b827505a20b3c16a8e011d861bfc33482c5119611141e685730bde0d165f8830f062a3452162c0a5111a09d470086ff0cd21bec6ce802f11ca086445482970f2a0b1406c834511e21b4c07b804d00ce1cdc6324365859e0b542cf844507990d1616882cf05aa0ee4201844d07c216b42f685eb17e20c3c1de8d1484330294446821900a223ac14b827507de0fe446b88cb01be10dc426828b068a380437d86ff1b3a1e1433487150ce6219c47881d7055a080473086b2868b0a2c11b824110ce1fd40eb81ff023e0d144074347874213ea1a2c27505a60b3c73d82b9117e1bf41cc844706ca37147104219820602961a380fb068a39bc46581e307f20292096c1cf046616cc10c40a58f9a120c23d801b0026007c0da81bf038a20bc052812d0fea13f404b8bb8868f0fec465834581f6037c737434184ee1cb219ec447117d0ce66a7834518f1012606088c3091211ec00982cf003e02442978817010218bc6358c7d1b8a0cfc024433191420204401432f871a1f62193c097054200da181c0fb1cdd0bd611a867485bf0e4c22b421d9b4a2cba0d3c69f034d07ce16982cf19d107c6060889883770304475410590f60b6444040d1916a0dcc1b8856e818710fc6f940c1806a014403fc07f05a20b4c16a810708d2116c2308305170a2e24213407f859e11a422d846117022df46e04051806a0b44060805106260c141888c150aba303a028c0c100fe01440688051006a10f416882cf020a01bc0b5869f0f06053467981bb0612))) (q (ReplayFast.packedGroup 6 0x17ee089810d1ced17be1d483ba8bd30ffc2f445eb851207fa2f4c485091e17542f4810f045117a62f488dd10de23d4197c347065e1bea2f4c2990bd604a437d87850bd219cc1b6885e8bd717ac47988d910d216d466245eb846e21b442f85af198917a646c837710d1179e2258ce28bcb0bcc637424d84ee08f412686f08b47039474745818b021eea2d0c4471db9167e21784548b0312ec3cd45758df60c822b7cb1d0251156e089810d03fd153e6d28dc504fa153a20ec411083a117458a8e2b0d4621e46e2816b0d7201bc3fe852706d1153e1918bba8447043c08982228a97121400c839f05f91526008801d011202b459f4543970621f229ecb711b9914e62df85bb06723b4a1adc22f06b5098e28b82630c2e104420e8de504b61422131c25704c6379420a85088a1b0d946ff45038b9a119227dc22f1d2d138e4c089850b62253226bc02512c1022e00a800d0115135607282330b660a746d844cb852a39ea25bc2971c2d12d60bd8ed0892309246f4813c891b10a430c44898b9a1724133448384ee2d1a23dc2750d2e04a2232c44d0c39117e145861488b7112c22086190852185a1ddc43701be0eea22cc6150822106430c8dcd00bd11461468e810b22379428e8266885313546f28503054d0f662e183d880ab015417d43f38a06135c13343ef80a63b4c12c82571c1218ac29d833887d309dc75543c78856115210dce85043605aa009c013131d0e06009854286cb004c3c6405f8026017a1afc0130a710d3e009853c8487004c12143398026374a198c0131b9d0c1e0098e2c85a3004c70942cf80260d3a153c0130cb5099e00984908047004c0114219889a170430e420b8f0a01b20f9c0b9163507c674586fc827b0e3422b410796ba03c2082c26704b607fa043c721000502160098085010d03465628afb150e2bcc6d48af680c30a5c030407f80da366470a4061886209d4322403584e21d5a009c01304ea00d40308051886216aa01ac03500a201fa01ac3ff08d200d203fc3fd00fe22d2028c3ff090612341f685d5020a0ff402882d100fe041c45385af092e03441ba8d6c820b0ffc1fe807f115904066ef86f8806b0fb402881008027004c08283fd00c204f401a889e827b004c082813d0e7a1e14212840107de224c2d78886827b04141fe86f900c10416009820b113e0414449813d00c20fb41fb8887110216bc1d484250f161cac10c83d4827b004c08288930416227c09e83e7110e16bc2188ebe827b004c218820b113e041444988811b72115442b873d0e7e1e146e28307055604f2082c01307fe01841fd888108560fc41058887113e0a9c16882cf03e211540f986470e7a0a940828d9d041a03dc1e98d44860f004c5c1883d03ae07f2105c20b006a0182153c0130206082e00983fd00fe21da080c44b020107c600981f0829f112c30e413d80da2092094c2751dd9040630b861d055a3a72060c2a70d65004e0df8012815318e4316408d8c960692024ce6502aa058c688401381fe018421880fb00260e0407f8061009203043ec879f192a10a43df404980260e0407f8061009200d4046404980260e0407f806108ae1cfc6e2873d1b3a03ec59181b5009102366bc881c80931e9467c87fa80731da437840218862115a00dc2a90c55004e07d80ff00c20b3c009876106ce142c76d801b00263b6c06088168037362400d401f854a355a00dc79f02021f62009c0ff00c2012409e804905a20b3c05480131aba35240e4814f06123062009c5550092008400d8013003e04a40e281c9036a00e4046835f00060f1c3f5833108a104a6054804905a20b3c6ae8d491ae20c1c0a782d11aba0b3c6a4830708f6008400d8013003e06cc0e1835f02522c643f5414f9142200c009801f011a31d43dc40a980a2142c054814f0c9e158a0a7c0a900920f1c0a740a98a160124241847b038a157427e80a9032317e477240a9802611ec0e281290006006c10583f2809303ec0da80490c9e064400f801b015201441688d631afa0df4653404981fe018416882cf06521574024420b836a157432f8c2102aa34320c8c0ff041601820a7c8a11006144c4584101885e0a04333861081870c2c0a7405182020144030839b0a8e030a080c4b50aa6116425a833900a20184244847b00260b3c00f846108b6040404581bf0a5e2cc46e08191010201e43cf4191859e064459d833f16650ce619c8365087a12d4461436588760ce6009801f06ca21ec19c808b0f6a01e40288061070e064219cc365067214fc4128e150d4637140e0846486730d9444f805100c221ec19c83e908ca1abc0f843e9854a180402880610a621a5434f8d9d0f0a03dc3128383065a21dc20783e907a2221a1b2c45f06c912d6028806108b6118423486031b8209742a38de488bf014407e806088b30304461445198c2055c63943f38fda1fdc28987e286cb0d94028806100fe0fcc1fe88b487e70144030807f003e004c045801b0a7e1904054846110b20ff459587b886cb0144030836500fe0ff43dc436580a2018429883fd06ca09d414c84b501390d9603f88a08673014422c419188ce2cd459b846108b63702082c10510ed04f61c28389114101460288531054a10c436a4051806a04f444f8051118a154c009801f0aa207240df87df103a02341c9807b18f104f62a8803500a2) (q (ReplayFast.packedGroup 6 0xb1c1658e07087601d2246c2c90596377407c448b81fa1f72244cead1629121616682cb081e1aac07b41e18df607821f4c43d059a0b2c2ff840f0e060fa223ec66b0d7d116e16382cd0af610d471281a288a30b3416483d781ca0f5c39786ab0e2910a62d9829d1c75107e15682d0883b0a2c2ca8e4c883300944c143f39a6630a40ac8d1087df0fbc6aa83091acd0fbe18a830f1a890b7e16f839f9bbe0e7a1f2c2cb059a1a42127c60d151a2bfc2c28b0c820f093c0c1810685bf10b416f43ad89ae2a0a00dc63f003500460088538870300442464365802214321afc01107dd0d3e00883f2868700442444339802210a2198c01108a10b46008845a810b004404240138022004a167c01107010b060088364854f0044312405f8022017a148c01106bd099e008834e84870044121426580220ce2111c0110661082e00886f483d7004416841bb80220b3a0d5c011054d0676008826680470044011404f809e399a0cdc2af055a05220cbc535042505ce2238c9a821b0a8c2ee40118022071c08681c90fd206dc3f2829503821f840abc27306d5043e676810f1a1e0554611410f82c6055c5f5410d821a15742bc410d821a043c01341539c6a37e2089c29706d50446132841f0c2d022611d84ba80e302045bb862e8093319c69683431a6d009e0a98d0319b605545fd401d8502101c2898498803301247328ccf02ba33da008c019003a009c03880110fb603d438086ef0bd21be43e4401180e2006400e8011035e009c2f4843d011203d414c87010d3a1bbc19b880a81130eb44764071802206d400c889b035e1ff43d88bd70039006600c8010803b004403880198222043c29f82af0356006400e80a680e3009c47c8011036a009c44a8583002206d40138895053206bc40a83210dfa37146c687d4802300440de81bf01121fa44118027112a1ec4038848b090a11f4247810d164a0a8404b81130262214c1568103050610743208617191215340dd4113837e043c64986410205022600881bf004e17a40814071802206fc0138071113620d43ed88f91bf21c0437785e9066e23b2038c011037e01c441181bf004e22540448283087a1ec4088810d10f22cfc04e80791b8a1a7c26e873f0f06142c16f819711120a241ff88390de2223a044c1bf004e225421e81bd0fd21ec42428019021a149c03687891b8a36940b584c700de15cc2fd88390a861bc42f28b55111e0f9443982fd110601641798bda80e3009c342808900e217a420c88e680e303d437e8da51b8a1bec3c28277004e004434280890c0205fc702816b1d0a131c59780710ae612742fd865d03d61a3c28085150eb601b40b94089804e1f543d08df904161bea008c0270916121423e810f091e2c9429e82c3057e0b042c086870faa1e6c3d085ff05020a840088113052237343ed8b630336088c3d640118bfe1e6c008810d003a2d645b68089167a156c0ce87a68d0f123c23e848b090a2c9429e82c3057e0b0404c858196922d2c6e6453d804e123c23e848b090a2c94008801d020602242f487b1112a1ff441180970d7201dc62586950c823674591889a866f10bc09e429185860afc160853c8137346c69883111a51012e3c2871b0849009e01381b1038a026c3d8827500961a5c3d887a7047a1f3c1ff81028097026c3d88e190f41009e04d8603021e04343cb80270522012c6e6429181361e5c01383370f621a1c1ff87cf04820a4432686af0cae1602343c09b0f2e009c08183378c060b0c19b402781361e5c008810d003a0b04146828b0f621e6c04487a70476045c62980810f76040c326802689b31364659861c8cab192439d463d819e013432a45938b7a077c113449f819e084407341198686127c08c86b11681014613b80508a7318cc29c83ef8b260fba2d1c29d0b4504ae06f812a829b0c440a642638c6a098a1ecc28b1dd107a631e83d883cb09e40f4419d830a079206dc27f01b5066e0ce819a8c4b180c71341a1853606822f2c27b1745064e0c98eb48bab08dc3f8448d889a0a1c1548639091a02a22d3c6350cad152e154863f19d50eae1d5845483b30a5c0ec445b8c6e116a089c11102261814154826c8a93180c6db445d88763b0a12ec22f039e3a4a04dc09b016209740df810284bb02c4008801d0112097220cc43104ea0e3470743ad9b12206212ec0b10c0609741618287057e373420c8cad0ab206d473c8b16873f09ec04e4337857e010c6e6425d9bd6026e07f86af0c9a02c42a48697004e189474183ff08fa123c44788390136169c43e80df0afe313a04dc6ad04ba3a0c32680b10a921a5c01388790d5e1ff4317869b0d0e20e41ff888f0c4a1104301848b090a123c00e83370136152c1cf845d0aa621cc213825f075a226c2ea88830b5e179204dc387021a000c08b87e9013606c441146ad9d06193405885490d2e009c43c86af0ffa18bc34d86e9087618942208e911bc9009e1ff844108fa123c291839b06ce009c2b246978516156a342c299052a20d233dc6fb1c3919d613a8b568ccb0a5c702466184ea10ec07745838bd2239a2bcc10f021a087a239c5830af211ca32fc235056d19762f480611091196e3c086ef078d04060808b828c5b10dc23d45e987da17a2312c07700f2201230dc63d19d517a62f485e7052e03f430d8e15162a1e8230dc2750489) (ReplayFast.packedGroup 6 0x2142153c01108620b2a0d6c1ad054d0b2e1c683e4835b004412184310b06362412882331036344c04b81ad106d0a9e00882430862160c11980fb0fb908ce22282c70c7208cc1e58b7e8487004421882cd059618043a64205888a07ac2b241d58b86075420d81df1c8a390c29d853704ca32040ce41df83be38320e1c8c700e2211a0d9c60308ee069414585950826104428f851708b2017c13085710c3a14ec132407180222e0c06f86990e460f02008c0750366238c10288bd002210dc21e88c91dbe23a2008c07500e2222c00888ef05960b3430081c2840b01d4038888b05960b3400888ef0c0210ec0e1c6bd053219ea0d9c07500e2222c00888ef03861fcc12081b30df604a20d9c07500e2222c00888ef0532180416682cb0f0a1af433981b2838701d400888ef036201fc41641b391aa10dc2f4407181f601d43e5807500e210f4474843b1db622f2038c07505960b3400888ef0c02103c3558248802301d41f488e9040a222c31c82a9054e238c17b8011088606940128b4d08221f2c12186190366070c2fa84b10fe6136410f401180ea0bdc4328011119201c446a8e6910950bde03a82a711c60fa4474820511160a1c00888c9059a107472683bb10950a9e03a82051116004446482930bc9081603a8011119210dc03888d507d223a416382cd040a238c2d18865055a0a4c425828b03ae0a9c38f83bf0ae61d4a153c2cd05921ca417b83d485270b3424e420580ea0a5c00888c907d223a4319820510ca10744258b830d2a37146ce86fd01ee3854312882c840b01d4038845111a9004603a83e911d2081400888e284670a1c31c8614840b01d41f488e9088a081444582870c721854049858d109601d41f488e90c720a1c30a8cad095a142c03888d5058e0b2c76d83030a2e099445e880d0a7610ec0408365069a219438886d909a9081603a83e911d201c446a82cd059208146ce872907aa16b470a882d0c6a020a102c07507d223a410286fb048d081603a823d046e212c1ec886483a709d40e940a9855a172c318407180ea0fa447486350152113403a861904ae0aa4157888b105a081403a83e911d2185422388bd0b7201d41f488e90a1601c4052880c840b01d410288c90152113430c82a911160abc41684bd10ca0fa4474857309f6212c2ca88e30bc6386a102c0750152113430c825708ca0fa447482c70592111430a8de50b3616341a7853882ef181430b811104ae0a9c21385051bc902a603a85d110ca170447185c90b9a0fa447482c705960f9c46484370152175c29b834302ee212c1458e8d04460ce440685b9088e09fc28588bd01020d343a7871682ef10dc13d81cf0afe08cc06f87270bf5048e0e782331c6502a603a83e7119210dc2e888650b82238c22683e911d202a444585e3052613b420a8447117a0d1c76184bb0dfa01bc4068dc51706212c09181770a3a1422091c28d0b9a0d0c111852b02460812276c075089a0fa447480a91116170447185e307ce23242e888650b9a13b41a1829300ea0d1c37e8dc51706212c00985290a56199a276c29300ea0fa447483470dfa37145c1884b051619742b984ed0a3a146c333c80d097622f232ec437058e0b3466586fc8c1b14dc13143e980ea18341f4888a8c4b0abc14b807519d6235407288650b860b14672884b006a1fca306c43d0bfe01d416682cb0c1a238c2a5863f11aa1a4435187151c2a21944d7882c8c1b01d421e85ff059a0b2c35e877701f61f2c01286f1109517ee16382cd01be0f122f4c3e7119117962f2884a8673189c19c43c1858e0b3421583c08bcb009407d87ca8bc701d411b823d10ca139c42545038a76140a2cfc2cd0596167c3a645dd846e08f443083d9108d167e12585aa81e703cc2034583859a0b2c3a6458187be2e1a2bcc73f0b3d150e468845b858e0b3421583c708b611f439f85e3199514e61e58d4488fb0b34165845508fa1cf412586bc8a2b10bc286c6670de1123616382cd05962dfc3a6447d859a0b2c1d582510e99116e16682c907aa37841e3405b8262016a03ac0ff00ea03f43d9847d086e116c1f2447d80ea03fc1fb887e88b701d41fe838b10e90f9616682c905960f9404c825108f910fe199819c80eb0ff403a8e830a2901d603a845b01fa0fdc3e0407588b601d424685df077203f429c843f059a193432b8523051615941dd87a880eb01d422d850c891b03f41ff848c8a7b00f46d6448d87fa22ac3e8845b8716116a245c641090b0be4249853c88b70a5c1f242e985d20b9c006876a87cb0264246407587ca116c1fe88b300ea122a22dc45b0d5e182c225846919be03f424280750f46132c3ce448588760ff43db848512de209a22dc3f707fe0ff407e85390a8601d422d455b8b5a0f522a1c8ab0fa201d61c880748a7b14ec0a743418afa08f421c834088b722bc22d88a28a731f443e0845b0fad12661738bdf09661592242c3fd115e1abc40043e588760fdc14c8601059a0b2c35e83e5090a1a5437d871f0f12109424c83ff058e0b34466862f02522e0c1df88110422213c2b982890ea621aa24cc2c7059a12641df85e3025112661ff83f707da233424c88c68a2b03f43db450d81fa1ef2280c2af05a1135e6e5823d1d4d0eee2b983ba89330a6424c449d8afe0eea24cc2cd05920dbe2d7836f0ce5123e2bd8e2480eb))))) (q (q (q (ReplayFast.packedGroup 6 0xbde5668a7f0af629da16dc2990e7a342c3a442cf870a25a2166c9870b0a250a122c24507e50b2e2bd83c2859333cc0a683e11a790af614c82a31d99097e1f784028487308465380b318f107760ee854882cf09ec71540f58582020a03dc10307fa040c1fb80370d5e011c03d806f01ea0a5c2448099172e27c207ac9eb15722b1c04c80f480f700dc081807b07fe110432685230aca195c14583f71b5e1abc12b82590736011c1b48367066a0ccc727820b014e0b6c1138167048601dc04c8c4a848702640d682c91939059e53c82bd15a101ee12f8047006e040c357824302ce0a5c03d84890595059e561816715a9097e023803702061abc121808f0bce0264055825f18860ff42458ba718820c341c38ae284bf193422085530ab2097c6f242cb82ce27ea03dcaf5142601ec1c38e3c8593274c11789de858f14c410942bd952e048c563426b851a014a0a1c1430459098e29f826319be104404185bf0b7609ac1328c80854f164402f4293885a0b6422983bd069109ae02f8ed884a309cc6dd421b8c6616441988e81059e16fc76c40e781ce081e103800a83e72b547578a96835b0a4c5094037835a00da07ac437173500de01b80f5008e2c246c48a1081eb03d40d6c0ff006e2b4c741804681eb06fc01b8b09008e0f34569403784a203fc0238de304a200dc2f3804715aa09243518dc50d7206bc4f5403784a2011c01b81f301ea1bec6ce8099035907ce0238277052e02ac04c81f302a6086a0f9c641073609dc15c8ca703e62f2210dce2b149d00de1288a39008e10f41fe8ab901320a841c58037057a016410d89ea84a3040c158825084ab0c8c12342519bea09541358251160e011c0128a8b0afa06fc2628a0c84a3011c0df82511b122702149ca0f0b62277a135c04704d629740df8133141909ae02381bf04d627046c1839508022912135c42f04d60e54119426b97161a8c6e28d8d080227c212ac04714722b3c128cb8b1b3a1cf419b424b872a360a122c1650d6d04f609e873f1b8a3a22121c07900ee27ea119c6711715086e0de899e82cf0e1c04c8166842b0a5c13b82b90dee1bea002c0050c79070e002821a8017001400541ad8da638545304167971a1b4a0abc2d7077d03d66fc80f514c1035e37e834680eb196c231404782ae255c13a829700ea035c146804702ce14041b5892a82cf040c0abc1bf00e9035e4be80d712f60a0c02385e712560a8407f8957048a011c2f38e151255035e4be80d7125606bc03a40d796a6035a03ac07512ae245402380d31256179c08140d3852e055a03ac075122a011c0dd897b086206ec4bd8edb073225aa03ac91512fa01d44ab843d052e09fc02381531256179c322897a80eb24544be8075127e034c0da892a81af10f43aa40d38bfe0a8470a86a31b3a366c7454075808e01d449585e71be901d614285ff04fe0a840b88e150d4619f40e68422808f25fc023807f125501c615286011b3a1e1410a868e808f01c449f897f054a1f1413d804712f601d44ab82b90df61bf46ce87851b8a1c3436986210c462e0c02684c312e2034c4be82a50f0a188c29886af0c9a245473d896b0a46195c25a839b0ac6095c12d820509a60952069c00504f60ae437e8dc5087a1ccc241816b1d0a13fc03380d708e501d602380ff12f501c64bf804712f601d44be828b035e245415281b50c9a195c0384075835e24540f187c500ea06d44ab4075800a10f413f82a50c020c8424187330df6144428781071b3a1e14347870d0c42188c06982150ad2130c0b3407192d639ec4ab404792fe06bc15281b512ae24542518320802310ec152845d04d63942004c25703f9001e0408b9e800b004421885830bfe001415387d7000e0044218859e800f03ec44b400580120f9c0028007000a002431a8011086211543a487030e7e0b7412182c7059a22744688071077e21442b9828b0ea621c41a383f111ed001e121863901f601d2002c009079e004421882c90b061154246858104a2092c5c3873f174a344c0c7831b1b8a08ac07880ef16b6001c0028b6f165a127c0af80b30cee011a08ec4b305cd01d615387dc8013002400884310b06092c128807504860fec47b82330c8a2242004c0110862160c12584550e7e371407782dd0e7a1ca403a860b048611c4166846f0592047422883d50b5a16dc3b386890ec600245c188d1119a216c319848d170e08a418d8dee801300442188471058e002400282cd08da03842c383be823b090c00884310592237c0e188db0c6611dc0d2848d170e0c6c1ae4075802210c416382cd035a160c22a824b0e7e1d2416e870300ea0b2c14981c3110a231c08e83bf05ee2182149c0110862160c12584550e7e09443a4870305ba1cf439482cd059211441ea85ad052621fc42d8c9f055a1acc4214293802210c416382cd08b60a4c1df885510760bde2b98e5a85970044121889d0a86237a03ac0110bbe06b4218858300ea115439e872904860b34164863911be11441ea85ad059501d6008843100ea0b242468ec1170d0b2e12188d110e20a4c0608850835b004421881ad059622142ee847c859706b4008843108a2160c128824b0596191442a42cb835a004422884310b06094412584550e921c0c16582c9059a1cf439483d50b5a0b2411483f900ae18d45c342cb848622744388c9f07b2) (q (ReplayFast.packedGroup 6 0x16840a18573140a13ec23889e1097a2832095c9ed058227f2011c0fb004604ac068839d02861192068ca7b05822a1a011c0fb025603440118a9915ae04b459c40d18046324409580d1155a074c1f38b0681a304ac01180d11922061c2b783e7163d061e1ce814315620cbc67741438a4618d430685a7040a095c29d862b099e158a068c47705822bdc0968e708047061c246818700461252025c56d191d008e0fc81870256111411e80d10a46012c1ce823d04f204a42b785c50df616b42988d9d07621b4c0118095001a04940a1813f89122642025c39d0a46111409486fb00960ec409f802281a304ac0f582c107ce03420fcc187025607ac0db8a66830f04ac0f58187032e2c3a0c3c12b03d6065c56d823d070904ae07d8411192204ac53d8a6f151a2a240c38a2303f21fc454841f98c6a0ce42d18a8a830f32441c28a7a825709e42088c910256061c56b8ac915b62a642bf80df039e16c40fc8e5f0db5061e09584111922061c57f8b0f078218b20c3c1871c62106c37e8dd1154d061e5588123160504ae2088c910c6a061c1058ad7159228ec54c8339039e04ac567420b830e18d4208820b155a2bfc53183391cd22c1a105c20b07c20f94516420b8c1a18d416b8523073a16842d38daf04ae082c037825d154e04b457e425d84ba11c455542d7858211f20c3c279082232440b8847315ae2b2454c857f086e037c14e81cf03f2061c36d86e100de0ebc34786ed158a10341e28523073a0b5a239cc910709114e6d7825704151046208845308cb11940db8a2288a718d430681b71446105c2298a86882310442398495836e28ea246c1b714c511ce0db847289130dd476b4411882201fc150827915b62c3c581823d1a01104631a860d097a1044229c39d0b420b1c24a836484171d441b3820b0c31104623e841115ae2b241d7845288fb2bdc578847115e511de54c82c11541022651d808914a111be56d82c115f50f96531812314a907ae31a860d07ca07aa204c9d513862634502829500590cd605189908047021401142e593aa28546d48a0c84f70a8c66441f5932a073c4cc41e587ce1a320c0c2b50ef20a64533412b825619bc13d402386ce0da417283350045039e06c80e681db1b746e280ef01da07d40fc8409030a06040f242af85620abc2378a8c88cb01fc548441183820b021e1cab109f62c0a1a1c02d136906ae306808319be10440d542c1836e0b041a18a6713860a6473d4089853202244e1435b822e26621a1c2c1099601fc50c42c18c6a0b041a18a2d13860d6c51181b30126076c53183bf94aa168c52e435b9652022604481c713210d0e16083bf13c218d41a189d50366024c0ed8a15140a168c5064343868628341f3834714090d0e1ad812d1cd216b450a834314090efe1608b29077e06cc25d81c716bd0efe1df84ba8583183431a84bd03aa044c1f281eb0582105c52e8a631446119452a42c193aa28545068471140907ae3068635040a07ac28f82c104c90e161c28e1483b718d40ed43bf838e08c20edc50303b5044e3068635078639142e783be821709d4089410981be397453d402d84ea00b206bc2750212042c47088630cfa035a10dc633043509ee13d8be8830f09ec0c3857f1685114e56781870d6a04aa157cc99047a26c2153c17108a5097612e8dd7030d097606f857f04b9086e157821b0822334c30c8541054d11ce5318a55144608f45c18dc7048d0ebe04089ec85830b041d7447187521272237c24113290f0654680df15fd03861e080e088db0424085868e88d730040af8ce088cb04ac35a836085970ea4165445b87521a4c23141218242008a005c6590015116612082b488a7007436f8776821b14d4051810c85a30a2c16841a786c20ea40d34451852a197a107cd9d0f0a028610780a08887045c62d443b84821b0a1e4c60107520f24339402d970608ec016442d870611aa213c081094e18ba20ec295045e073c0f8c1f104a5106e64b8e30882f14cc31741dd88763942050c70d0da6109406780a10b62039a0bac175055607720e1c0cf038504be2be823d025d0f0e31a860d07860f9623a83e4877f172c1608265077d0f9629d8364870b367c1294303822e3372134c62f1225088e05283030c1a088c208853b04d10ace1c282b282f305e41f2440f8c5e2702201ceaf0b5e2a6a1f9ca3d00da2b7a083c2990aea09dc6c88071020e2cba1f7c64b08850fa625784b31dc90f961558e2e87c318d419c43cd871e0e4c487435f9bbe02fa0e9c29d03a502fe21680be854f18cc15343438c660d7a131c63304c506ce31981b283bf16f40ef41d58c6a07520edc6350c1a0a2c1e18223082616e428f82650686076a1d5c43104ea0eaa1e1c28b044618521e0c68b00150c8614a8320877f0a2c2ce85b881e709dc07943bd828e087a1ddc1bf0dd50e66051892e870f105c22a436b850601d21aec4f503390d3e03c8c68869b37942dc84451b5d05160a285d304510916001824517e6055467e424582be2f9a0aec3f3048a2fec0ae8d02869325644a48955024624da1a3c5331705068609881a08673113466f42d785ae0d9a009c44700250cc655b8b8314e90b3671482cc86470e4c11942558d46367437d825486370c6c4bc42cd859a25d218dc9470c12262a059cc77183e02cc65242f785ee29f456e85851595) (ReplayFast.packedGroup 6 0xd1402940cd822e021a065c1c7036e087c26f8cdb000633442a8837119b1032650b89fd06822852050c9ed022e026e4f680d11589021e4e1806d143101f64d9898d134226a40798990804703ec011406b80d601f40af8161184501f65fb81631a5d01ae66b8cf502ca2f82011c0cb0045017e10f8bb909be017c08b806a80a72bb44f98a4715ca129455d40238046004c0e081c7036e021c2af855d05de01f4029809b1932336c024811713f901f6043854d0382071c177855d0abe06dc011801309ee13bc5cc8219046201f40a482f9014226a44cc89ad066a0cb421640a1848a333405080c9030a31740aa8baa81930e0c4fe40a197b20c346684087819a06dc0e381c10026021c2b681270632049423a800d0142014c04d801319320654194834515da2bac5728abb08720932050c63b0bfa17042e18de704620ca41a2807c813729ec15780bc810f021c0e381b700260704029821f09be03245dc806b010a326408b805f80be000a043c1b7038e0704011863b0ac614dc29d85310192026c0508bb9043e01ac26f81490336045c2e18593000617f4183805f096608ec04383291575034651d8ad9003b05c400e4053931a014c4d440bd951e27545438a2301e629ea050c9d50426288a029c9b30a26014a04dc98d04262642042ca8f1446054c53d407d95da27cc5418a9f148e2aec2ff841c80470704011406b8146270a02fc37319a1008e01183fb0026071c61785570aaa06dc2a38e0b0a16014c02f819b043d017e088805e8047004c0db8547038e382c0118b990462052403584ad0b5214ba035c013038e30bc2aa855908022f7c10f89b3132a26ac4d285850135008e00981c70aae169403582ad004501ae009850b038e06dc02985570a8e04442aa805f8c5630bc302821f1cea1d141108015051e141c1364053936626844ca899113620a5430340238462093c69c40138382008c1458053088e148c75b85a71db6017c4f68a19142a004c2ea89e08027017c0298023051600ac291839d0ae6169c50c8707140a111c75b8a151db627b414c8437010a2834009807f1385017e02f80531db601ac038c07f092901ae03583cf00be008c02984470a463adc38380a100e22bfc2ea8aa680e3017c0db86010532008c02984470a463adc06b807114c6008c029805f0c020a6422385231d6e035c03885d5036e28b2038c27f02e20c8437d807100f9028602f802300a6148c3838013014201fc52a40a18046014c0098209079e017c03f80a080270a2c015858f0b3a148c1488145096a004a050c29904fe20ac15c807d886e09fc37d86fd1b3a3714369870d1ca203bc026807d00e6039a035c05f0532008c02984470a463adc0358b1f01130d2c212406b80be0a640118053088e148c75b870700d62bfc57e85af0ce615bc3c882410e0626ac190870f14a901ae02f802300a6111c2918eb700d601fc246406b886e017c14c80230516014c0158573073a148c0358085036e2972042c3a90ce60f243c4832b05ba055c1b1406b853209fc300817106421bcc37d86fd00d603bc6ce878502d201f403980a080bf008c14580530b4e148c76d8adb088e3adc04280d3036e017a042c0230516014c2d385230e0e2c0c21b8edb15b6111c75b8b0f005615cc1ce81d701122c2c06a80bd00de021472886d71b8a299c37e8320817b3b6c14585a715b6148c22383690666034c009814514cd022614b839d0752022412089b50e1e034c5334089886e3b0c123806f0dfa0d9c16e815680a7014c4fe80fb058227b2029c0d10046022472e864701f611dc14f83f10516014c06d8af1017a2bca06dc0230112034472e864701f611dc14f83f10516014c1608acf159202f607285b50179034604480230366061a044c0fb01122b14317869516a61252044c2c115ee034423b82370fe20b0457b8237052e008c044846f0126076c57885a315e5034614b8023058222e457b827305160f640898af108de10dc30080d1048226a43878a5102e21bcc190806b01de1bec03e8073041d034614b88b904e60adc761847b0ade1bec03e80730b5a36743c280a10ee22942044c63509762bea02fca6314ce28b431a81db01260efa011c02301f6017c4f680891dbe06dc0e38408811303ec095805f8046022406881b700be288c0cb8a9081a303ec068408980460fec13c80230c8e03ec07686010112111c29181b70aca15cc06d82bd038e08c40848a99147626840e78171022e07da084c0fb057a18040848a2d09f62952084c41d154e00b44cc40db8046022422386470a4615942b9865704ae09640db839d01da180413c80fb038e171c0c58ac9147626845678109086e0a940b881170752069c06d806f06d20cac0d4827a834f07ec36d86cd04f5062e14c819714aa00b44c8408981da180407d808915922b1401180fb07e2069c567408981da03ec1608af1068e06dc04440ed8046191c07d80ed088e148c2b2857303ca017c1e18ada80bf111c32385230aca162432b82571916183402f818b0339079601180fb03aa071c5818adb052e0d0a076c02301f6061c13181d501da2b245628a3b1532028c1b086951b3a2c8473f40ed84f203ec160829715422bc4528822f039e037c70a80ed0d45061e07d846e804703ec011812b073a28544ea89ed030e286471882e50dfa37140f241878c6a))) (q (ReplayFast.packedGroup 6 0x37146c680cf01ca26ea028c4911391008e00881bf0022008c001402f92623a54494402381f6152c14280230df21cf439f8d9d16a2032a011c0fb0366017a008c0030022008c0288a41005e0a9421785ff07e228e437c83a90daa344c39e80c986f61af2011c051004500be1fd8a3680470fc451c86f90e7a367438a82c51449004600180111c7228fc13a8431052e0a24001802314da032472c85990ea6047c517899305b608d422b802f02510326536860108620a5c52c83f114be0ea45b086d500570dec3a640238862000c1f880228023000c1fd800301921654145802b07e2191c72e81b3080206942858ebd002202843af8ecb1376331c51340a19392296c5298a4d013f02041c782928023293c53089c114560204008402f813e1bea011c02f14bd000e0018023014203ec05e83bb1389028600180fb0776008c0018285014210bc22a873d0e7e367421181d707ce032a05ec285050210bc2ff84551b121cfc6e28da5084603c430881cd03ae060c490829d0cf90286050836b137d028614080750141000e01180cd0006014401140039042008c305842f08aa1cfc6e28da5050603c426383dd0ae602f400182890ea6289414e818f00ce344a001ca37098e15cc597850b00de0a0c21789bd0a5a061451a839d018e108451983890006071c01f40bd877602f2066c051147903060338dc50af1019e02681c301dd008e033802301f6017e49881bf0091008e07d82d508623b6c22a873f1b8a0334011892f037e017a011c43108aa1cfc6e2873d0f0a03040df80231d9e033a066c43108aa1cf46ce864f0226076c11180cb9d5236244e087151375030621884550e7e371439e8d9d079e0eec01182a51b720834369870d0b5a01340608a29103e03344dd409f9b3a1e1407c83751909019e03380cb14d228fc52f8297013e29b42188052813f10c4017c297106611545b0818f0e7a1cfc02680e301ca36743948dc5145e075c15682271be2027c49880d10752364c728802f01c103462d683d506e60df41bc82f30d22292c1d08b930c4e2e3a065c0610195033e2078a4e819728f451c82d31b3a1e1438a8ecf144a044c520406781920f3c1f381db019620c451e8a5714d60a5c215820d08aa2d840c7873f009a37141d58d931ca2033c24f80dd00ce081a065c06103b60f9c1e78821146e290421583c7054a36e4689818f0e7e01346e280cb019a07044de40cd84fe3b1c03980ef005e039a065c3bb124636244de40c980c228fa063c2e116aa184c39c4023804624ca062c28b0cad02f649189bd0d7228fa054c44707dd02866c48928813716bc2da8a70804f009c177815c8083080c02083cb0765021e20181f2810b16cc4a8407d8b5e16d44a740718b662ad2036c5df035a16cc4f2406b95ea16cc552405f9b1a2712029c5af0419012e2da8377063a36f2024cd89138d008e6c489c8803303ec00c401d855607f200cc023003a00640388ada803b00640db81c7038200744c68991032e26d200ec0130382391c00c81b70476060437d8785003a2c440368a64803b006411d81b70026070472381810df61e140438153047600640db80130382391c0c086fd0df600741ce81c714ce0874285804b0f0a321411d81b7003a0e740e3813f0dc9006600c8023836e004c0424019838e00640db8991002626cc2ff81c1131a01244d08295002626cc09780228093268414a823103ea07c200cc1b7003a0e740e381c1002601244f68a3b15b2045c0b885ff0542017c02580190c76157464c80ca803300741ce81c70382012c0db8a3b00a60ab40518c89018a1d4430b854d026e0062029c1c70462014a02fc2790a16151c2ab85210a32315c1b28662809308ec00981c11c8e06dc00e839d038e0124025807d142e299408b82530dfa1bfc3638669007601bc3a8806b0c76154402f8b0d01520ab431885ad0b9e13a404d8b0080d70124009807d038201ac50b407d838201240db807d0c76157405089c3142a0a5409740a1803a0e740e381c1009608ec08b80ca81370d9c6fe82e3087d017e2ae81b7003a0e740e381c1043e32ac02f407d809206dc0e0806b02a6270a035c01d073a071c0e0804b04762d92029c01d073a071c0e0804b19b5012611d80130382391c0db801d0a16151c2ab85210a320d9459482b50dfa1b1c0248a1706062992024c23b0026070472381b7003a14842ab85470a320d9459482b50dfa3694275402393620b1c5cc401d836e071c0e481c10026008c2ae855505de00744d9898d132a26a44c881d900fa17fc13e84070a2605c43bb86df19f500760e081c700460bbc2a685550aba157c0db81c90026012400e815f004e308461984bf06ea2f22024c0bd1a6e336c69680a1022e0a5c4fe80c900920cfc27b84f305d63472011c1b7038e07240e080230026033402989b3131a26544d4899103b217fc13e82a7080d014e00e811502c2057c0ad8c2909be194c2ab806b0ac2057c0b08c0f1852045460b840100a60c1423585f707f6309406381ef176606144ea401d813608ec54789d5150e007451140cd836e071c0e481c10046004c05e807d01420a5c72382b50df61e1406680d10ac2057409c8cda81a3008c0e081c7036e004c0e480bd00fa028414b8e47056a1bec3c280cd019615b40938125027211d40ae8653002600341f8840105fe) (q (ReplayFast.packedGroup 6 0x37e00180fd15b1036e133822881b3000c3048ae681930a64300843d0aea36743c2870d0da6109464283d101910066001801881af000c07e801281ab000c4968135130903462ff843508b501263be8048819f000c20c402580060092042c003004a26042d1894c80fb01f4042406180060182066c271096d01861ad89e0803f180c00f80cc800701841dd8002819b0a2406781d70e8e1b5c09040cb89a608a205fc2670d01021604289888143329463f83d31941021e12c8ec480a705c4029403980722b7c2d98a9c810704541158bbf031101d615e8a4105362a72015c28d0a4a18d41a6802a80c30704001405189e6014202fc61f010d014e13f8426809310d41654039879e100a00dc63f003500be14d8e36805718d40d540238c6a088a00fc0e902e900460088a22801705dc30e4003800600bc218801f01da00e4024800b027a242405f8dcb08022462005c02f001600ac07680390862007c02480030046115c39f8dc51b4a3a2426389090afa0fec48c40498006246c03089d8807300bc015801f001610c41fd80031402273c28689fe80470f34488839513dd007e00584450056008c0178003003e0e04076803913f6274c16f8046807303b4011800b003e3a54017802b086207ac0da80d901ae038c4dd401f804600bc01580ed0142007c03f81b5120d00ae00583f9007200ac005802f000627344fb851507f627d2015c0ed001600ac01c80d080571be439f8da51b8a1cf439487191b3a033407684310016008c017800300721c540158049050605ac308860f00de142c2b984210ada0b8c32180530de2000c06580db1395014e2a789d68093246c5c5809905e6190c024837f0106102c2ad40399db6008a015c6f90e7a1e1421880530bfe00ac1c4803880a7286c7678a1e8073000c01c89da805f002c1fc800b0046000c076802f019a362449c896300be1454029405f8c9e3b6c2228cad12ba142c18f40539b122592017c43101da002c01180030496014c06680750c860354296824b04fe10c422a873f1b8a36947638dcb1d921844037893b005e15cc285805f053a1084008893505c6036e39a80f481ab017c0da892e80eb092c21880750a1a182c12584311312036c06840758862250c4a382a5005d014e06a80cd049610c4076800b0046000c03a8945130e240c272823f08aa1d0433485ed0b5a014c4c586430106017c4984053854a014c0684075819a092c21880ed0046002c00182870c9e3b6c2228ba10c2a023c2b980e10222037c22a88fd00ea1d02070c94312020aec22140d5838a008a066c3fb001501d633480748017002c06680ed1226039c0708a0901aa03ac50540d5800627441c6833701aa08cc39f829d137e36944ee86f1173a281a075c0cd001603b448980e701c21242073c00b019a03b4489800313a2008c76d82df13f1032e00180cb1211036648c89ff06462712066c0ed0856002c0808023000624240da80cb9d420042050c0eb01cd01d611f8ea480173624001802301da002c03a893d12ea028476d851512ed028621880cb1b8a1cfc167845680eb002c07680231b1210c4200895f00be06d4494400b9b12002c07680ee8017002c076800304fe03344a18075128901ce76d864f07d20b9a005c0ed01de002c1f88036801703b4077842b00061be439e873f1b3a37146d2827f1b122e0c05080f1128a036406e80db00e61c542ff8b2f098e15dc18d893503062e7400582a1002103be0118edb085603bc0018d8901bf044449d40cd8856037c06640ed81f6008a066cdd508a901861c980cc8047113c08180610862008c0db810901da27a2084c43108aa1cf439f8d9d1b8a38543178a3481db0acc4de402382120184076839d028606dc1fd83f90862047c011812514662af470a86a119610496218805f0712052c51e411f947e017c55f410980c203b40db812507f210c41f3811f054a115439e8d9d0f0a042433983f2824b0fec076411f9482017c560411186be18ba084ce15147103b6030843108aa1cf439f8d9d1b8a03b45c18e15036e28da077cd8b170503b60db8e15002103ae48e83931405039e2188003123a280c4ed80cd873e115a01cca1f00722872025c27308b10086072804a801300245a8400383c60334010800281c70a84750818f01ca242a070c42f08562822026c5d30ee1002e22a873f0e7a063c68981690d1e013400540cd836e0332033c0670e19036e300802a803b075c00e402f88aa1cfc2ff828300ea05a401740bf8f021bbc05f40d7853a03942148405031d03561c680991d4503461f38036819f03ac0bc40a9879602a2066c44f1be9032e13489688057115439e8d9d054a1b5410686d30e1a0f4401540c18b5e267205ec35306ae158a054c03f0405028613f843101dd01b62d7806c80370aa45a6801b0a6e14ec2a685970339027e31c8092811b019c07b405f9c2a0e24338405189de15342aa8775033900be1418d130182063a011c011004310c41c340118006004403081bf144100460018011144226e46c480fb123d004600189b9086209cc2d540038006004401181bf004203ec217802f00a2241a017c02101f602f2010c0fb086200844e38a6d12622f0c67c402181f6023474a80a907e23974285840101420a9402f8021005d017e0108907124e027c49240218862290c5de80210e7e) (ReplayFast.packedGroup 6 0x44c15c8dc701a901964b289391346258a019c0ff01fa254a016c60b005a0ffc00a402d87fe0acc016851f0a2e099c32385550bfa15cc2ac8e950a4639741f8840117be08a402b80c301ce07dc2f781cc805b019432380bf00e6164404f8091082a1c740ce84ef0ac61abc0df80a503aa06bc08081bd015a079c01983f10802036c02b825f034e00b409a40bf80ca191c00183a30caa17e42b140738c8e027c03280731db6322c32b825904ae096c3ba819d04ce02fc1128141039501ce032864700e6158c6d080650c8e01cc233856281ab0cc407881dd053901ce323809f00ca13cc27784f9033a01cc3238190813f16240ef84130ac901ce0e582ab02f6142420a85651bca17c40f640658a9a182c1ff80151cba000c04f86470a8e079c00d840101aa0ac41438ee51db606fc0da81c500e63a642f9808f010208a409b84df0132030c6248c41187e30e46228bb900c903561ff82b2813f182c04f84670029027e04f85450c8e035422081091bc9044e0bf8e0281ab027c32380d50cae042612c82570be6089a06ac0031b41027e2a284010c8e05cc32a80030749021611581fe80cf019c0428a9501fe07f2042ce831295019e07e81fc80b7009400dc23b003604ac0428233013e078c06a843d0506016c084824500cd016e0818df50462016c3ac8c7b0a621134042801b0256044c0dc82130311044e11882a9046604f45b382391c9503560428014813f006c02d8085025608cc0c7812302b5021602d81030eb212f40a4405b8206006c095804700b604242d780110332035202dc0470206006c095809f031e021411987150b66039435286e7038a04f411c805a810b040c00d8011010a057a04fc0470206006c095812d0252372c3bb8d9d1c2a0042042c09f03ea044c042405b80b606d4118412d803604ac0968233028e040a0afc1d7050a04a42118bdc80cf019c1b6415b87ce07d20a3c1eb190607d423880468037006c6fa82308037006c0a3818e8037056c1f88047058a08cc07287150d4e1a9436886e70206006c0e285ad027a028c0d041479c2a1a8c6e2814682b7040c0a4cdf5046204240df81970311051e5c182ae80c305940b3813e8087018402182f7052e051c7118b82828f018417b8b05008609546f840438086018607f824c80872a4c17b8277049a03f46dd89428047093c0d4401784ee0a040bb40158356008c0c581b3002a06fc6f58022802b009400a81651bd600440b0813f04f2056c14d8d35013900566f580250c06193c14381b500223a6402182bf00c2051c0a48015002e120423f817c80c30204058808f00c23144098820500a6061a030c061026231740af8ba880c3018410341b3804606ac76d8dea8317008c0588be4810302c404040cf819e062a0d5c023035608840fc80b1019e062c091812d03b60f9c0d941ab83f206ac0c583f1036639a412941ab8162033a011c0230252083c15a814b03f206ac15382b7836e088a15ac023038e04a2153c2751c6a1142107c02301f604a2011c0030566083c19e81b503ea08c40118347031d008e00181b51c72008c153420f800606240da800304623b6c20b820e8567000c08142af87f607d2040c079010205e2153c24501a906b61bb811480e316bc038406d80da06b2152c14b02c214b409f408180ee0204107417f82fe01dc70842a389e20d7214fcd171a3e0c245f9410182020494151811482030a6414a8100853b10dc570402d849600b40fb414d801237e2061c29d0592053406140c18b66030214ec2c9053a0c4c1828c0e853b30041868d3e85270a5c150812482a7069c08f815301c50a4655e8ab7157211c453a428f87520dba146c44108bd017e02f803915a9009e0c08003031100260eb86fb00121bf2008c1b501f608c40e28163037e009416180110272009a008c1bf045e08c40e2816301320094008811701560b0c644427b840601bc3284273836e040a033c7890f1e125c6e28da50d520f74033427183f608e40d240d9823e0364073426d84ee1c4a134c205046a04fa131c161048205a212ec3fb03e1094e1fd81da8027385409240038006004a127c003075d0936001824e8497000c1d64247800639f2122c00309c508fe0018b5e8477000c3e3423380062532118c003125908be00189c28447000c532422180062c3210ec00315f108660018af6841f000c4b6420d80062bf2105c0031459081e0018a6e840b000c55041fd80062a7a0fdc003153107e60018aae83ef000c57341f5800625ca0f9c003154d07c60018ac883df000c52a41e580062bfa0edc003160107660018b02839f000c50641cd80062ba20e1c003159d06ce0018b088357000c56c41a980062b120d3c003157506960018ad68337000c4ea419580062a1a0c7c0031281062e0018a8e8313000c48b4187800627820c0c003142d05e600189fc82ef000c4f64175800628120b4c00314290596001899482c7000c4c84161800626320adc0031331055e00189a08297000c4d94145800626aa09fc003135104f600188fe826b000c4d2412b80062602094c0031305049e0018a50824b000c51d41218006298a08fc00315d904560018ada8223000c57d410980062612080c00314cd03d60018a1881df000c57740ed80062b92075c00315d503a6001896081cf000c54140e38006291a070c00313e5)))) (q (q (ReplayFast.packedGroup 6 0x7c0b88017086a0a8405481a50026118a00fc0190382001c21a81c9038e012c00f803f02e20b14028810d022901460e08019000e10d40e3839d0392005c0258171036e007c01f82c5020202a201fc171002e0e740fd82950151007e02581710382072400b81c7000e00640418157003e0694231802f805e1dda00fc1c70392055c00c82090382005c1ce81b7000e0ee4200801f0f12014401f80e301ca15540b6836681cb05741f8863b035a070a071c4df06a200aa028c1c7036e0064200839d000e0ee408282030b1601440718dad043e137c01540e3801a0ef2041c39d01c5007e3638da5098e15cc101801f00de020a071c435053605c400b80a989060ae4399850b0dfa15cc13d801e809700640e081c9038e001c0bb8161052a10ec0b48009030e08d41f880e2801305dc00b82c501ea002475540138f061c0c3bb8d9d033237e40094007838e001c0e081750006076c140814501ca07940e481b703e207bc14b82411b5607c2011c00301be088c2658180800f070407281c9000602a415281b700460a4c0038177045e098c13a8daa804708640d48275024e0a5c1208daa800f000c0038e7b01bd001e00b84070a261dfc3c186c90e06008c0258007024103b63648023824a008c5cf40e382ee061c0e981ce8153038c2ab8019038202a477340e9818a39ac27e8ce709a6055468440e381ca0e740e480e901c600640e083f907ce02a41ce81b71dce155401584df01d7124c11440e9803207046968bfb07f203340548d1c81c708fc071815681cb0fc400c8003038207240db80e5058a03a40bb8125032e0452074c2c5020209d41fd82b903b600240ec40e5838207240db825d0526005400b83fb03de07cc0a280e50419039e149816102ee08bc0c381cf01cb03940e8845081c708fc138402f8d9a028c01740e187da006a06dc48f0345007618a801c80b3016400e40d98722007206ac38b00390336189801c81930c4400e40c7861e0072062c30d0039030e185801c817f0c2400e40b7860a007205ac317003902b614c828e812b0c9404a4075946201d2044c0df12b501360268088814b0e5c063409f8c82053a01bc07b037600da04ec43d0e6502561fb8628812708f449a40679176019c74d8c3e812302641cc408d9b5e0bf2032c06500390226001805a80ff0bcc00e407380fa011a036c06d0b6616bc2628ab480cf02dc05a8baa80cb0a7c6788bef061a3452026c28b0067193432b402b8652030c00e402185b2007200fc6c71b690076015801d00ca00ac00e80331572008455f801f158201cc033804d156e18242738a7480e700ac00e8021157e069c00f8ac100662ae4058813b0c3601cc14184c10d4636940268463156d00ce015801d00422afc019816b0d2a3674015801d003e2b040d38e150bce28ca019c01d0056069c03f801f158207a415683cf0042112c1fb829103ae11a4019861900ee063414489e680ff007401581a700ce01fc1fb85a3156d01fe00e802b00fe069a010c01d0056069c1fb801d0056069c00f8ac10c6e2adc0108a75011201fa010c01d0056069c00f8ac105a2268c156807300ce168c0104089803a00ac00f8ac1024611c403384bd1571007e00f804d805600741fb81a680430fb455c401f8056007400f8ab907da069a00fc02b003a01344a9801f0d46092200fc02b003a2adc0108067009a254c21b8dc519f20cc44f3808900e616bc1ac8497157e025c00f8a32811300740158dc506620a240eb81a71346108c55f40658066069a026c01d005603f40d3402b81fe03ec074802b00ee09fc02686a31b8a05ac04e811f1db603b2026c0ff009a04d470a81b101c5013607f802b01f6092c08b80e900ee09fc00880358d8a00ea015c1bf01c1007601580fd021600747418924805b0ae437d85ff08da10f426b86fd1b8a36740468da2803b3a0c00e802b005a03f44b3402d8bce00aa00ec01d005a01944878299011200d400ec215003900d62d6801d00ca00b414c860100560ac44878197124a10f42ba80c9020e36743c2807b00ce1b4c3118449012a0dec298822d0d7a37bc1d3401d809a01944fb801d032e292a00ec04d003a06c44d3401d805a01344b2806513ee370c14c8df1032e367452586fb006a0bd400e8a8480cb019414c867480ff0ffc0394065805a01fc0d78924809b09d4015864d012201940398441005a0a6415880a50516024c1468de50b1e0994056895d12be0cb404f807f08660f240338925009a01ea056c29916ad029601586af01220194039802d0532044c056802d053208f4718845d014a1bea056ca811c5624e2048c02b015a01cc357864d018a0fb401682b100f602446d48251127102b61ff802a814b37dc4ae409f8baa01ca016c0fd0057027c0748251013e03a412580a5023e00ac0778299005a01cc5b48e3080570384052811f0056038c04f80e9019a092a015c09f01d2009410d802a814b0a5c04f824b025e01cc30580e9004a0fec06c409f8562027c13980e2813f000c158819902a502464f389cd1b5227c2039c09100e6258a048c091157a09d425b8a49013e06bc4fa409f8122094455e409181fe03aa039c0fd01d50076033801d03c1019614c8275134619242ef860b00e609ac07e8b5d0532024470286611b920192048ca8117062b82039c3f5053209d415889a301fa) (q (ReplayFast.packedGroup 6 0xc024809900c600ec0188041092603440274041808200aa018c0950061013e05680df0176015c03d85df0452020401c85af00d6199403e40418c52008a01dc063000602b405d803b00823b5424984a0808b02b40028d7f018a30d2020c0ad00c602ec04c803500f500ee022803b012e177c05d80bf1cc639b405682f90b4a15cc001809900c601ec004822b0a7a36b402080850bd6021c02780519ade36040628c36809f177c0368072807702b405f80bb008a025c2ef8edb00660134054825904ae09bc6d782f91cda035c11380090bbe36bc73682f90a7a36b467f804f0076019c039404f9b5a33fc29e807b0bbe36bc736804f00a2017c06a80b280a3177c11b823d14e6026c030404f8bbe0d2411b8092808b000c05680a50176034c01b803580fe0012014c029197601445e84029805203140668cb8803b02e4029801d016a32ea018ced5001100a60228bcc804700a406e8023018a30a2014cd771ac6031c61040238186037200ac07100f10006000804900c600d2000c0630002012402d8d7a8003004c0008d5109a202ba000c0231806015406082e900aa03041158be109362f541ef802907b602dc06583cf164e13840008355176a37bc0188beb021e013c35d8dd90236078c00a8c2d1c9e023200ac5e1002901560248c1900aa2f1433c83751855008e0118013817602fc05782fb08ea004a06fc0bf05d1008e05a80491a91007e00f8023019a03146a140dd9ace02d460a40158ace0052064c5f90b4900e62ec8039010102e65e88bcd01922f4a003cc47194602e45e34005800a001a02dc05b000d025604a8006806700cc00340db8e4a001a04fc09f000d00de01b800681a7121400340d18916001a057c0af000d033e35780068197112400340c187c6001a05fc3f7000d02ee1f68006816f0fac00340ad87fa001a054c64d000d029632080068147112c003409981fe001a04bc39b000d0226230800681070ffc00340818102020c60f80c9184d020e00e80cd1ae902066a98c09016a353203ccb130b6a2aca034c7050011018e23480068093119c0034035986235ec0628d6a800f001c01a4045816e2f3a021c0d51c7900f61158008805b018c72b402789fa0114065401b80860b32004c049004d001660a83ff07da0fdc2338d63016a01246b3822b1d6203f401e8c710172339c05a8d670952011c00484fd037a00140c285551ad5002605a8d67095213c426784cd01d235bc04f89010b5e2412002c00501c2011a002c00500122432002c9190036246c74f8297000a00b200dc0691212246400d828b00f2242c20f891d0c021e1c3c483d912260ea405684371d0e0de43484079865e2462034c919003611c41fb8912805f179c0da802e80c30a646cb877a800f001c0174027804e353a00ac4c90029016e06684691861016602d8059019a03245fa405b9a2e2fcc00e8d2680b32fbc05a8d1880a733040668cbc80a302fc65f400381fa000a025c04d0286169c2d085230c1a114a024c049016e03146054049982a03346a240198032357c60e80bf1a9500fe25582031cc613f200cc0191a8203146034019819a006201dcd2b17f2031469140358006006a017c0030205009e61080bf1ac5009667f8eb08047302405b8c12803f35346b080bf183d006660880b71839005e060899b0b6a26da00ac04f042e1b02009c00d05d900466128d73018a3592004c0ff0035001e00480130022005c13e8015000e07140df81610032002200bc1c50012005c0df8161003304cc00840178026045c003c0130012004400381bf17161a8c6e28da5002e1d9413e843d170602940ba401780b20354193401580ee00ec5b586b88027002400881bf0392016c099819a8013001c76d81c9019e06fc0038edb030209e40e2814b022e004403b8034800f03fc0e281bf000e0024008801300f2072404781b50156026461d80990156023c02d8139187a2e9c0ac8c3e8027014c0b04009801207240e280ff0022091c1508060801303fc0df80070022009415080970012055400981670335004e0b8819f198e1b3a004c011012e001c03c80bb16a61a0a003c007037e03fc0bc8025032a09e40e2813f022e020401a400781fe0042002c43d052e09dc2ff83dd003e03441d487770f02037406d8d9d08da19b407b80f902d601a4002833b0cfd000e0db80130006001c10e80170562070401140078012005c0098007002a0a5c0138513038e04fc21d8218802b06dc00c80150012005c00980270a260b14093814d0221009e00b8297000e10d42414009802e0ac400a8007003207040588027038e06dc0b0822f052a10ec0b480b10012009a00bc0130006070405881c9036e02240d48177002e144c20380ed0efd005601f80490392004c0e38015009606a40fd8157005e101a025c01500961294134404b802a0a040b882a101e61de409f82050df604c436680a3033d012601f81c90026001c0e381b7002a058c0928297024e082c21a82350a2609b201fc1c1007e06dc117403f838207240bb82970162009c0038199038e058421d816907e202c4013817704ee039a009c0fb0006004c15b81c10006004c0c080d301bd004e0e081c9002e0e740db81c7000e00640098125045e10d414b848305721bf46e280a90306394200fc04908c5004e00c81c103920e740e380070096) (ReplayFast.packedGroup 4 0x47425c805280171764014802b00ca007c108855515520d9c0108aa2800f022405d80b1002600c405f80830022001c015800b0a9a027c23c8487076a133c0ce4007816200dc01780070156005e04880d50141001e115802f016211e417682e719aa012c04886e3000e080c00d400b8146020c015854d013e185c26783b70bb6098412b800b0ad6080401d4013806202fc04180110176015c00980030132018c03d8019006600b40698059003a00e42ec82970102005c1088aa900422a8c0c989e300ee010a010c0d900420d3a019c05705e2020c4ba83a907ae03ac4a7401981763b5200bc16f043e08a400b40118176000c031804101163aec29380110026036c33c8ed50179004600180411d76003405d80bf0062018c04c807b0066020c00c8011003600f410140198106393c731802b037a394a008c0191d620042020c0bb017e00c40018063013201ec019808300de01040278301045614f42b182030e62014e00d80118022014c06380c31839014e60880b51abd013e041802b003a016402b82ff0e62136c2b180810452142c10884dd1565010605d80bf00c63acc034403b8106032400d80188067020c067808f1d7605cc019804d0ae614f402e8daf05f600ac0148e5300ca0a8c2b5801f010e084455485ef14e100c605d80bf015a))) (q (ReplayFast.packedGroup 2 0x2edc5f1802702a20462005c0630026008a003c063017602c40098031017e020c00880070bb20264044807b001608ac00c80231d62003c00680170036080c01f857300a206c402f801500ea027200dc0b1002600c405f80830192006c02240178162020c0b9804d014e36bc72981b1002d00660418499012a) (q (ReplayFast.packedGroup 1 0x18c05d8047002600d2000c063002602fc008800b0aaa15340008005016200240128242800b018c0038013017e020c00880050012031411584a91866) (ReplayFast.packedGroup 0 0x2b402480030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21339 : (runProg 6 (evenMask 217) (s21339,get4 s21339 0) p21339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h64 h76 h79 h80 h88 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s21339 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4331,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5479,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6842 u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u14 Z267 14),Z4528,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1509 29),Z5608,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z7082,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3373⟩,⟨⟨(R u80 Z823 80),Z4796,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1817 u103 103),Z5845,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2688 49),(R Z7583 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3618⟩,⟨⟨Z1101,Z4895,Z1101,Z1101⟩,⟨Z2030,(R Z6568 u64 64),Z2030,Z2030⟩,⟨Z2963,(R Z7817 u64 64),Z2963,Z2963⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4377,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1401,Z5510,Z1401,Z1401⟩,⟨(R u109 Z2322 109),(R (R Z6862 u64 64) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u15 Z317 15),Z4556,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5675,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2530 49),Z7137,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3460⟩,⟨⟨Z926,Z4814,Z926,Z926⟩,⟨(R u108 Z1852 108),(R Z5998 u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u120 Z2772 120),(R Z7699 u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3708⟩,⟨⟨(R Z1172 u24 24),Z5368,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u120 Z2075 120),Z6684,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z2993,Z3994⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4436,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1431,Z5541,Z1431,Z1431⟩,⟨(R u109 Z2358 109),Z6892,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u120 Z3298 120)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4612,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5716,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2579 49),(R Z7371 u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3506⟩,⟨⟨Z971,Z4833,Z971,Z971⟩,⟨Z1937,(R Z6126 u92 92),Z1937,Z1937⟩,⟨Z2828,Z7738,Z2828,Z2828⟩,Z3760⟩,⟨⟨(R u120 (R u88 Z1243 88) 120),Z5425,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R Z2158 u44 44),(R Z6740 u68 68),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3031,Z4023⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4491,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1489 93),Z5576,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6963,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3325⟩,⟨⟨(R Z483 u12 12),Z4697,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1749,Z5754,Z1749,Z1749⟩,⟨Z2628,Z7525,Z2628,Z2628⟩,Z3569⟩,⟨⟨Z1004,Z4863,Z1004,Z1004⟩,⟨Z1969,Z6430,Z1969,Z1969⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7774,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩,Z3830⟩,⟨⟨Z1304,Z5449,Z1304,Z1304⟩,⟨(R Z2241 u75 75),(R Z6801 u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3054,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4344,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1360,Z5492,Z1360,Z1360⟩,⟨(R u45 Z2300 45),(R Z6846 u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z294 u78 78),Z4534,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1531 93),Z5633,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),(R Z7094 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3413⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4800,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨Z2731,(R Z7604 u64 64),Z2731,Z2731⟩,Z3635⟩,⟨⟨(R Z1117 u24 24),Z4902,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z2035 39),(R Z6600 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2973,Z7844,Z2973,Z2973⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4396,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5525,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨Z2329,(R (R Z6873 u64 64) u68 68),Z2329,Z2329⟩,Z3258⟩,⟨⟨(R Z349 u103 103),Z4572,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1583 93),Z5690,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2551 113),(R Z7162 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3465⟩,⟨⟨Z932,Z4819,Z932,Z932⟩,⟨(R Z1867 u68 68),(R Z6014 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2777,(R Z7709 u92 92),Z2777,Z2777⟩,Z3716⟩,⟨⟨Z1193,Z5385,Z1193,Z1193⟩,⟨(R u45 Z2084 45),(R Z6718 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2997,Z3999⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4450,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1470 29),Z5548,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),Z6899,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3302⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4655,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5733,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),Z7493,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3531⟩,⟨⟨Z984,Z4838,Z984,Z984⟩,⟨Z1947,(R Z6166 u64 64),Z1947,Z1947⟩,⟨(R u120 Z2871 120),Z7743,(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z3764⟩,⟨⟨(R u120 (R u88 Z1247 88) 120),Z5430,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R u108 Z2173 108),(R (R Z6747 u64 64) u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3037,Z4030⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4502,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1494 93),Z5584,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6993,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3333⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4703,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1760,Z5774,Z1760,Z1760⟩,⟨(R Z2651 u56 56),Z7540,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3581⟩,⟨⟨Z1019,Z4869,Z1019,Z1019⟩,⟨Z1974,(R Z6514 u92 92),Z1974,Z1974⟩,⟨(R u49 Z2902 49),Z7789,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3854⟩,⟨⟨Z1316,Z5455,Z1316,Z1316⟩,⟨(R u108 Z2273 108),(R Z6812 u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R (R Z3073 u44 44) u64 64),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4359,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1370,Z5497,Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R Z6853 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z298 u78 78),Z4543,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1553,Z5646,Z1553,Z1553⟩,⟨(R u113 Z2521 113),Z7104,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3428⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4804,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,Z5868,Z1830,Z1830⟩,⟨Z2752,(R Z7622 u64 64),Z2752,Z2752⟩,Z3671⟩,⟨⟨(R u88 Z1133 88),Z5335,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2043,(R Z6626 u64 64),Z2043,Z2043⟩,Z2983,Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4409,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1415,Z5531,Z1415,Z1415⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6877 u64 64) u68 68),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3263⟩,⟨⟨Z353,Z4584,Z353,Z353⟩,⟨Z1606,Z5701,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R Z7285 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3491⟩,⟨⟨Z941,Z4824,Z941,Z941⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6062,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2787,(R Z7720 u92 92),Z2787,Z2787⟩,Z3733⟩,⟨⟨(R u120 (R u88 Z1234 88) 120),Z5409,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u109 Z2116 109),(R Z6723 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3006,Z4006⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4467,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1476 29),Z5554,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6946,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,(R u120 Z3308 120)⟩,⟨⟨(R u1 Z415 1),Z4671,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5740,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7513 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3540⟩,⟨⟨Z989,Z4848,Z989,Z989⟩,⟨Z1951,Z6350,Z1951,Z1951⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7754,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩,Z3793⟩,⟨⟨(R u29 Z1266 29),Z5436,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2205,(R (R Z6771 u68 68) u75 75),Z2205,Z2205⟩,Z3044,Z4039⟩⟩,⟨⟨⟨(R u14 Z249 14),Z4511,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1501 29),Z5595,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2502 49),(R Z7008 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3341⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4708,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1765,Z5797,Z1765,Z1765⟩,⟨(R u120 Z2661 120),Z7544,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3591⟩,⟨⟨(R u29 Z1044 29),Z4883,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1983 39),(R (R Z6532 u64 64) u92 92),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2942,Z7803,Z2942,Z2942⟩,Z3861⟩,⟨⟨Z1323,Z5467,Z1323,Z1323⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z6830 u68 68) u92 92),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3080,Z4293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4366,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1383,Z5502,Z1383,Z1383⟩,⟨(R u109 Z2317 109),(R Z6858 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3207⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4548,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u29 Z1557 29),Z5658,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),(R Z7122 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3454⟩,⟨⟨Z906,Z4810,Z906,Z906⟩,⟨Z1845,(R Z5958 u68 68),Z1845,Z1845⟩,⟨(R u120 Z2763 120),(R Z7691 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3680⟩,⟨⟨Z1148,Z5358,Z1148,Z1148⟩,⟨Z2069,Z6658,Z2069,Z2069⟩,Z2988,Z3988⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4426,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1422,Z5536,Z1422,Z1422⟩,⟨(R u45 Z2337 45),(R Z6885 u75 75),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3294⟩,⟨⟨Z366,Z4601,Z366,Z366⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5711,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2575,(R Z7353 u75 75),Z2575,Z2575⟩,Z3498⟩,⟨⟨Z959,Z4828,Z959,Z959⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨(R u120 Z2817 120),(R (R Z7731 u64 64) u92 92),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3741⟩,⟨⟨(R u88 Z1238 88),Z5418,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2136,(R Z6734 u68 68),Z2136,Z2136⟩,Z3023,Z4012⟩⟩,⟨⟨⟨Z160,Z4476,Z160,Z160⟩,⟨(R u93 Z1485 93),Z5570,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z6955,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,Z3319⟩,⟨⟨(R u14 Z466 14),Z4682,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1723,Z5745,Z1723,Z1723⟩,⟨(R u113 Z2614 113),(R Z7518 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3561⟩,⟨⟨Z997,Z4856,Z997,Z997⟩,⟨Z1961,(R Z6398 u64 64),Z1961,Z1961⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z7767 u64 64),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,Z3800⟩,⟨⟨(R u93 Z1286 93),Z5441,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6795 u68 68) u92 92),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3048,Z4044⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4518,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 Z1505 29),Z5602,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),(R Z7015 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4730,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1812 u103 103),Z5809,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2672 120),Z7559,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3613⟩,⟨⟨(R u93 Z1082 93),Z4888,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1990 39),Z6558,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2953,Z7810,Z2953,Z2953⟩,Z3874⟩,⟨⟨Z1330,Z5474,Z1330,Z1330⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z6837 u68 68) u92 92),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R u108 Z3092 108),Z4312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4332,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5480,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 Z2289 108),(R Z6843 u68 68),(R u108 Z2289 108),(R u108 Z2289 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z270,Z4530,Z270,Z270⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5612,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2513 113),(R Z7084 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3392⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4797,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨Z1818,Z5846,Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3619⟩,⟨⟨Z1105,Z4896,Z1105,Z1105⟩,⟨(R u39 Z2031 39),Z6582,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2964,Z7835,Z2964,Z2964⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4378,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5516,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2324 109),(R Z6869 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4563,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u29 Z1568 29),Z5677,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z7149,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3462⟩,⟨⟨Z927,Z4815,Z927,Z927⟩,⟨(R u108 Z1855 108),(R Z6006 u68 68),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2774 120),(R Z7703 u92 92),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3710⟩,⟨⟨(R u88 Z1180 88),Z5376,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u120 Z2076 120),(R Z6686 u64 64),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z2994,Z3995⟩⟩,⟨⟨⟨Z88,Z4443,Z88,Z88⟩,⟨(R Z1437 u12 12),Z5542,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2360 109),Z6893,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u80 Z381 80),Z4616,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5719,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2586 49),(R Z7374 u75 75),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3517⟩,⟨⟨Z979,Z4835,Z979,Z979⟩,⟨Z1940,Z6138,Z1940,Z1940⟩,⟨Z2831,Z7739,Z2831,Z2831⟩,Z3761⟩,⟨⟨(R u88 Z1244 88),Z5426,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R Z2159 u44 44),(R Z6742 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3032,Z4024⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4493,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1490 93),Z5578,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2476 80),Z6967,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3327⟩,⟨⟨(R u15 Z525 15),Z4699,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1755,Z5755,Z1755,Z1755⟩,⟨Z2638,Z7531,Z2638,Z2638⟩,Z3570⟩,⟨⟨Z1005,Z4865,Z1005,Z1005⟩,⟨Z1971,(R Z6448 u64 64),Z1971,Z1971⟩,⟨(R u120 Z2887 120),(R Z7775 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3843⟩,⟨⟨Z1307,Z5451,Z1307,Z1307⟩,⟨(R u108 Z2269 108),(R (R Z6805 u64 64) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3056,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1362,Z5493,Z1362,Z1362⟩,⟨(R u45 Z2306 45),(R (R Z6847 u64 64) u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3158⟩,⟨⟨(R Z295 u78 78),Z4535,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1533 93),Z5638,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),(R Z7096 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4801,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1824,Z5856,Z1824,Z1824⟩,⟨Z2734,Z7607,Z2734,Z2734⟩,Z3641⟩,⟨⟨(R Z1118 u24 24),Z4903,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z2037 39),Z6606,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2976,Z7846,Z2976,Z2976⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4401,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5526,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2330 45),(R Z6874 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3259⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4579,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1590 93),Z5693,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z7165,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3467⟩,⟨⟨Z933,Z4820,Z933,Z933⟩,⟨Z1871,(R (R Z6026 u64 64) u68 68),Z1871,Z1871⟩,⟨Z2778,(R Z7710 u92 92),Z2778,Z2778⟩,Z3719⟩,⟨⟨Z1200,Z5398,Z1200,Z1200⟩,⟨Z2107,(R (R Z6720 u68 68) u92 92),Z2107,Z2107⟩,Z2998,Z4000⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4451,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1472 29),Z5549,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2411 109),(R Z6900 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3303⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4656,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5735,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z7495,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3533⟩,⟨⟨Z985,Z4839,Z985,Z985⟩,⟨Z1948,(R Z6168 u64 64),Z1948,Z1948⟩,⟨(R u120 Z2872 120),Z7745,(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3765⟩,⟨⟨(R u88 Z1248 88),Z5431,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u108 Z2176 108),(R (R (R Z6768 u68 68) u75 75) u92 92),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3038,Z4031⟩⟩,⟨⟨⟨(R Z218 u13 13),Z4503,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u93 Z1496 93),Z5585,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),(R Z7000 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3335⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4704,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1761,Z5780,Z1761,Z1761⟩,⟨Z2652,Z7541,Z2652,Z2652⟩,Z3585⟩,⟨⟨(R u88 Z1022 88),Z4870,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1975,(R Z6518 u92 92),Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z7790 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3857⟩,⟨⟨Z1317,Z5458,Z1317,Z1317⟩,⟨(R u108 Z2274 108),(R Z6813 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R (R Z3075 u44 44) u64 64),Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4360,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1374,Z5498,Z1374,Z1374⟩,⟨(R u109 Z2314 109),(R Z6854 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3183⟩,⟨⟨(R Z299 u78 78),Z4544,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1554 29),Z5650,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,(R Z7106 u64 64),Z2522,Z2522⟩,Z3430⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4806,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,Z5872,Z1831,Z1831⟩,⟨Z2754,Z7625,Z2754,Z2754⟩,Z3672⟩,⟨⟨(R u88 Z1134 88),Z5338,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2045,(R Z6627 u64 64),Z2045,Z2045⟩,Z2984,Z3918⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4413,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1417,Z5532,Z1417,Z1417⟩,⟨(R u45 Z2334 45),(R (R Z6880 u64 64) u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3291⟩,⟨⟨Z354,Z4587,Z354,Z354⟩,⟨(R (R Z1627 u16 16) u24 24),Z5705,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2556 113),(R Z7312 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3493⟩,⟨⟨Z953,Z4825,Z953,Z953⟩,⟨(R u109 Z1905 109),Z6064,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u39 Z2803 39),(R (R Z7722 u64 64) u92 92),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3735⟩,⟨⟨(R u88 Z1235 88),Z5410,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u109 Z2122 109),(R Z6725 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3009,Z4007⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4470,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1477 29),Z5558,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),(R Z6948 u92 92),(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,Z3313⟩,⟨⟨(R u1 Z420 1),Z4672,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5741,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7514 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3542⟩,⟨⟨Z991,Z4849,Z991,Z991⟩,⟨Z1954,(R Z6358 u92 92),Z1954,Z1954⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7757,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,Z3794⟩,⟨⟨(R u29 Z1267 29),Z5437,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2209,(R (R Z6773 u68 68) u75 75),Z2209,Z2209⟩,Z3045,Z4040⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4514,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1502 29),Z5597,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z7010,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4722,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u39 Z1770 39),Z5802,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u120 Z2665 120),(R Z7545 u64 64),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3593⟩,⟨⟨Z1065,Z4884,Z1065,Z1065⟩,⟨(R u39 Z1984 39),Z6538,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2946,Z7805,Z2946,Z2946⟩,Z3866⟩,⟨⟨Z1327,Z5468,Z1327,Z1327⟩,⟨(R u108 Z2279 108),(R (R Z6831 u68 68) u92 92),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u108 Z3081 108),Z4295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4367,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1384,Z5506,Z1384,Z1384⟩,⟨(R u109 Z2318 109),(R Z6859 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3208⟩,⟨⟨(R u39 Z310 39),Z4550,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1564 29),Z5660,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),(R Z7123 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3455⟩,⟨⟨Z907,Z4811,Z907,Z907⟩,⟨(R u108 Z1846 108),(R Z5974 u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2768,(R Z7694 u92 92),Z2768,Z2768⟩,Z3684⟩,⟨⟨Z1160,Z5360,Z1160,Z1160⟩,⟨(R u120 Z2070 120),Z6674,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z2989,Z3990⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4427,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1424,Z5537,Z1424,Z1424⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6887,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u120 Z3295 120)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4602,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5712,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R Z7354 u75 75),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3500⟩,⟨⟨Z960,Z4829,Z960,Z960⟩,⟨Z1931,Z6084,Z1931,Z1931⟩,⟨(R u120 Z2818 120),(R (R Z7732 u64 64) u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3756⟩,⟨⟨(R u88 Z1239 88),Z5419,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2146,(R Z6735 u68 68),Z2146,Z2146⟩,Z3026,Z4014⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4487,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1486 93),Z5571,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6958 u64 64),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3320⟩,⟨⟨(R u14 Z476 14),Z4683,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1735,Z5746,Z1735,Z1735⟩,⟨(R u113 Z2615 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3563⟩,⟨⟨Z998,Z4857,Z998,Z998⟩,⟨Z1963,(R Z6399 u64 64),Z1963,Z1963⟩,⟨(R u120 Z2883 120),Z7770,(R u120 Z2883 120),(R u120 Z2883 120)⟩,Z3810⟩,⟨⟨(R u93 Z1287 93),Z5442,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2217 108),(R Z6797 u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3049,Z4046⟩⟩,⟨⟨⟨Z263,Z4520,Z263,Z263⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5603,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2509 113),Z7029,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3359⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4732,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1813 u103 103),Z5810,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2673 120),(R Z7560 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3614⟩,⟨⟨(R u93 Z1083 93),Z4889,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1993 39),Z6560,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2958,(R Z7811 u64 64),Z2958,Z2958⟩,Z3875⟩,⟨⟨Z1333,Z5475,Z1333,Z1333⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R u108 Z3095 108),Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4334,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1358 u74 74),Z5489,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2298 45),(R Z6844 u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z277,Z4531,Z277,Z277⟩,⟨(R u93 Z1527 93),Z5615,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z7087,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3393⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4798,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,Z5850,Z1819,Z1819⟩,⟨(R u113 Z2713 113),Z7589,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3620⟩,⟨⟨Z1114,Z4897,Z1114,Z1114⟩,⟨(R u39 Z2032 39),(R Z6598 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2965,(R Z7841 u64 64),Z2965,Z2965⟩,Z3880⟩⟩,⟨⟨⟨Z35,Z4380,Z35,Z35⟩,⟨(R Z1408 u92 92),Z5521,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2326 109),(R Z6871 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z347 u79 79),Z4564,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5679,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2532 49),Z7150,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3463⟩,⟨⟨Z930,Z4816,Z930,Z930⟩,⟨(R u108 Z1858 108),(R Z6010 u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 Z2775 120),(R (R Z7704 u64 64) u92 92),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3713⟩,⟨⟨(R u88 Z1181 88),Z5377,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2078 u103 103),(R Z6711 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2995,Z3996⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4444,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1438 u12 12),Z5545,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2361 109),Z6895,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3300⟩,⟨⟨(R u88 Z382 88),Z4620,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1659,Z5720,Z1659,Z1659⟩,⟨(R u49 Z2588 49),(R Z7390 u75 75),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3527⟩,⟨⟨Z980,Z4836,Z980,Z980⟩,⟨Z1943,Z6146,Z1943,Z1943⟩,⟨(R u120 Z2869 120),(R Z7740 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3762⟩,⟨⟨(R u120 (R u88 Z1245 88) 120),Z5428,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2161,(R Z6743 u68 68),Z2161,Z2161⟩,Z3034,Z4025⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4495,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1491 93),Z5579,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2478 108),(R Z6984 u92 92),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3328⟩,⟨⟨(R u15 Z531 15),Z4700,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1756,Z5756,Z1756,Z1756⟩,⟨Z2648,Z7533,Z2648,Z2648⟩,Z3572⟩,⟨⟨Z1009,Z4866,Z1009,Z1009⟩,⟨Z1972,(R Z6502 u92 92),Z1972,Z1972⟩,⟨Z2893,Z7784,Z2893,Z2893⟩,Z3850⟩,⟨⟨Z1309,Z5453,Z1309,Z1309⟩,⟨(R u108 Z2271 108),(R (R Z6807 u68 68) u92 92),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3061,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4351,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1368,Z5494,Z1368,Z1368⟩,⟨(R u45 Z2307 45),(R Z6848 u68 68),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z296,Z4536,Z296,Z296⟩,⟨(R u93 Z1535 93),Z5644,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),Z7099,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3420⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4802,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1825,Z5866,Z1825,Z1825⟩,⟨Z2742,(R Z7611 u64 64),Z2742,Z2742⟩,Z3642⟩,⟨⟨(R Z1119 u24 24),Z5322,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z2039 39),Z6610,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2978,(R Z7848 u64 64),Z2978,Z2978⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4403,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1412 u75 75),Z5527,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2331 45),(R Z6875 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3260⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4580,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1592 93),Z5699,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),(R Z7207 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩,⟨⟨Z934,Z4821,Z934,Z934⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6027 u64 64) u68 68),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2780,(R (R Z7711 u64 64) u92 92),Z2780,Z2780⟩,Z3722⟩,⟨⟨(R u88 Z1229 88),Z5403,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z2110 109),(R Z6721 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2999,Z4002⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4452,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1473 29),Z5550,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2420 109),(R Z6907 u74 74),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z4663,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5736,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),Z7496,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3536⟩,⟨⟨Z986,Z4844,Z986,Z986⟩,⟨Z1949,(R Z6214 u74 74),Z1949,Z1949⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7746,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,Z3773⟩,⟨⟨Z1254,Z5433,Z1254,Z1254⟩,⟨(R Z2187 u74 74),(R (R Z6769 u68 68) u75 75),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3042,Z4032⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4506,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1499 93),Z5586,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2493 49),Z7001,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3337⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4706,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1762,Z5781,Z1762,Z1762⟩,⟨(R Z2653 u56 56),Z7542,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3586⟩,⟨⟨(R u88 Z1028 88),Z4871,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1976,(R (R Z6530 u64 64) u92 92),Z1976,Z1976⟩,⟨(R u113 Z2933 113),Z7792,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3859⟩,⟨⟨Z1321,Z5459,Z1321,Z1321⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z6817 u64 64) u68 68),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R (R Z3077 u44 44) u64 64),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4362,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1376,Z5500,Z1376,Z1376⟩,⟨(R u109 Z2315 109),(R (R Z6855 u64 64) u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3205⟩,⟨⟨Z300,Z4546,Z300,Z300⟩,⟨(R u29 Z1555 29),Z5653,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),(R Z7118 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3451⟩,⟨⟨Z883,Z4807,Z883,Z883⟩,⟨Z1834,Z5935,Z1834,Z1834⟩,⟨(R Z2757 u56 56),(R Z7688 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3675⟩,⟨⟨(R u88 Z1137 88),Z5347,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2048,(R Z6628 u64 64),Z2048,Z2048⟩,Z2985,Z3954⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4418,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1418,Z5533,Z1418,Z1418⟩,⟨(R u45 Z2335 45),(R (R Z6882 u64 64) u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u120 Z3292 120)⟩,⟨⟨Z357,Z4588,Z357,Z357⟩,⟨(R (R Z1628 u24 24) u64 64),Z5707,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7343 u75 75) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3495⟩,⟨⟨Z954,Z4826,Z954,Z954⟩,⟨(R u109 Z1906 109),Z6070,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u39 Z2807 39),(R Z7725 u92 92),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3738⟩,⟨⟨(R u120 (R u88 Z1236 88) 120),Z5411,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u109 Z2128 109),(R Z6726 u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3018,Z4008⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4471,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5567,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z6950,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,Z3317⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4675,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5742,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7516 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3543⟩,⟨⟨Z992,Z4852,Z992,Z992⟩,⟨Z1957,Z6378,Z1957,Z1957⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7758 u64 64),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,Z3797⟩,⟨⟨Z1278,Z5438,Z1278,Z1278⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z6774 u68 68) u75 75),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3046,Z4042⟩⟩,⟨⟨⟨(R u14 Z256 14),Z4515,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5598,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2506 113),Z7011,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3352⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4726,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u39 Z1783 39),Z5806,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u120 Z2667 120),Z7552,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3594⟩,⟨⟨(R u93 Z1070 93),Z4886,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1987 39),Z6540,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2947,Z7806,Z2947,Z2947⟩,Z3868⟩,⟨⟨Z1328,Z5470,Z1328,Z1328⟩,⟨(R u108 Z2280 108),(R (R Z6833 u68 68) u92 92),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u108 Z3086 108),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4368,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1385,Z5507,Z1385,Z1385⟩,⟨(R u109 Z2319 109),(R Z6860 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3209⟩,⟨⟨(R u15 Z314 15),Z4551,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5662,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2527 49),(R Z7126 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3456⟩,⟨⟨Z908,Z4812,Z908,Z908⟩,⟨Z1847,(R Z5978 u68 68),Z1847,Z1847⟩,⟨Z2769,(R (R Z7696 u64 64) u92 92),Z2769,Z2769⟩,Z3697⟩,⟨⟨Z1167,Z5362,Z1167,Z1167⟩,⟨(R u120 Z2072 120),Z6682,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z2990,Z3991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4428,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1426,Z5539,Z1426,Z1426⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6888,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3296⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4603,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5714,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2577 49),(R Z7356 u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3503⟩,⟨⟨Z967,Z4831,Z967,Z967⟩,⟨Z1934,(R Z6098 u64 64),Z1934,Z1934⟩,⟨(R u120 Z2820 120),Z7733,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3758⟩,⟨⟨(R u120 (R u88 Z1240 88) 120),Z5420,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2156,(R (R Z6737 u68 68) u92 92),Z2156,Z2156⟩,Z3029,Z4015⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4488,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1487 93),Z5572,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2470 80),(R Z6960 u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3323⟩,⟨⟨(R u14 Z477 14),Z4690,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1736,Z5750,Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z7522,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3564⟩,⟨⟨Z999,Z4859,Z999,Z999⟩,⟨Z1967,(R Z6406 u92 92),Z1967,Z1967⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7771,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩,Z3813⟩,⟨⟨(R u93 Z1292 93),Z5447,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2220 108),(R Z6798 u68 68),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3050,Z4047⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4526,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 Z1507 29),Z5605,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),(R Z7030 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3361⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4790,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1814 u103 103),Z5838,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2678,(R Z7580 u92 92),Z2678,Z2678⟩,Z3615⟩,⟨⟨Z1091,Z4892,Z1091,Z1091⟩,⟨(R u39 Z1996 39),(R Z6566 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2959,(R Z7814 u64 64),Z2959,Z2959⟩,Z3876⟩,⟨⟨Z1342,Z5476,Z1342,Z1342⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6839 u68 68),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,(R Z3100 u92 92),Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4336,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5491,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2299 45),(R Z6845 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z286,Z4532,Z286,Z286⟩,⟨(R u93 Z1530 93),Z5620,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z7089,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4799,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,Z5854,Z1821,Z1821⟩,⟨(R u113 Z2714 113),Z7599,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3633⟩,⟨⟨(R Z1116 u24 24),Z4901,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z2034 39),(R Z6599 u64 64),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2968,(R Z7842 u64 64),Z2968,Z2968⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4383,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5523,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2328 109),(R Z6872 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3242⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4568,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1580 93),Z5688,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R Z7151 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3464⟩,⟨⟨Z931,Z4817,Z931,Z931⟩,⟨(R u108 Z1861 108),(R Z6012 u68 68),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u120 Z2776 120),(R Z7706 u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3715⟩,⟨⟨(R u88 Z1184 88),Z5380,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2083,(R Z6713 u68 68),Z2083,Z2083⟩,Z2996,Z3998⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4447,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1468 29),Z5546,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z6898,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u120 Z3301 120)⟩,⟨⟨Z383,Z4651,Z383,Z383⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5732,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7490 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3528⟩,⟨⟨Z983,Z4837,Z983,Z983⟩,⟨Z1946,Z6150,Z1946,Z1946⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7742,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,Z3763⟩,⟨⟨(R u120 (R u88 Z1246 88) 120),Z5429,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R Z2162 u44 44),(R Z6745 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3035,Z4029⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4496,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1493 93),Z5580,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6991 u64 64) u92 92),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3331⟩,⟨⟨(R Z536 u12 12),Z4702,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1759,Z5769,Z1759,Z1759⟩,⟨(R Z2649 u56 56),(R Z7538 u64 64),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3575⟩,⟨⟨(R u88 Z1016 88),Z4867,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1973,(R Z6510 u92 92),Z1973,Z1973⟩,⟨(R u49 Z2895 49),(R Z7786 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3852⟩,⟨⟨Z1310,Z5454,Z1310,Z1310⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6810 u68 68),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3067,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4352,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1369,Z5496,Z1369,Z1369⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z6850 u68 68),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z297 u78 78),Z4542,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1552 u78 78),Z5645,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2519 113),Z7101,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4803,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,Z5867,Z1828,Z1828⟩,⟨Z2743,Z7618,Z2743,Z2743⟩,Z3651⟩,⟨⟨(R Z1121 u24 24),Z5329,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2041,Z6615,Z2041,Z2041⟩,⟨Z2979,(R Z7852 u64 64),Z2979,Z2979⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4404,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1414,Z5530,Z1414,Z1414⟩,⟨(R u45 Z2332 45),(R Z6876 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3261⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4583,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1594 93),Z5700,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2554 113),(R (R Z7245 u74 74) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3489⟩,⟨⟨Z936,Z4823,Z936,Z936⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6030,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2785,(R Z7718 u92 92),Z2785,Z2785⟩,Z3724⟩,⟨⟨(R u120 (R u88 Z1231 88) 120),Z5405,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u109 Z2115 109),(R Z6722 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3005,Z4004⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4459,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1474 29),Z5553,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R Z6914 u74 74),Z2435,Z2435⟩,(R u120 Z3305 120)⟩,⟨⟨(R u1 Z408 1),Z4664,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5738,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7500 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3538⟩,⟨⟨Z988,Z4846,Z988,Z988⟩,⟨Z1950,(R Z6274 u75 75),Z1950,Z1950⟩,⟨(R u120 Z2874 120),(R Z7747 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z3774⟩,⟨⟨(R u29 Z1255 29),Z5434,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R (R Z6770 u68 68) u75 75),Z2189,Z2189⟩,Z3043,Z4038⟩⟩,⟨⟨⟨Z247,Z4510,Z247,Z247⟩,⟨Z1500,Z5593,Z1500,Z1500⟩,⟨(R u49 Z2497 49),Z7007,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3339⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4707,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1763,Z5782,Z1763,Z1763⟩,⟨(R u120 Z2659 120),Z7543,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3589⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4873,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u39 Z1980 39),(R (R Z6531 u64 64) u92 92),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u113 Z2934 113),(R Z7796 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3860⟩,⟨⟨Z1322,Z5464,Z1322,Z1322⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z6829 u68 68) u92 92),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,(R (R Z3078 u44 44) u64 64),Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4364,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1380,Z5501,Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z6857 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3206⟩,⟨⟨(R u15 Z308 15),Z4547,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5657,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2524 49),(R Z7120 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩,⟨⟨Z894,Z4808,Z894,Z894⟩,⟨Z1837,(R Z5954 u68 68),Z1837,Z1837⟩,⟨(R u120 Z2762 120),(R Z7689 u92 92),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3679⟩,⟨⟨Z1146,Z5356,Z1146,Z1146⟩,⟨(R u120 Z2068 120),Z6654,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z2987,Z3986⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4419,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1420,Z5535,Z1420,Z1420⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6883 u64 64) u68 68),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3293⟩,⟨⟨Z360,Z4596,Z360,Z360⟩,⟨(R (R Z1629 u16 16) u64 64),Z5710,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z7344 u75 75) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3496⟩,⟨⟨Z957,Z4827,Z957,Z957⟩,⟨(R Z1920 u103 103),Z6072,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2815 120),(R (R Z7726 u64 64) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3739⟩,⟨⟨(R u120 (R u88 Z1237 88) 120),Z5416,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2133,(R (R Z6730 u64 64) u68 68),Z2133,Z2133⟩,Z3021,Z4011⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1484 93),Z5569,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6951,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3318⟩,⟨⟨(R u14 Z465 14),Z4676,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1712,Z5744,Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R Z7517 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3559⟩,⟨⟨Z993,Z4853,Z993,Z993⟩,⟨Z1960,Z6382,Z1960,Z1960⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7761,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩,Z3799⟩,⟨⟨(R u93 Z1281 93),Z5440,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6793 u68 68),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3047,Z4043⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4516,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1504 29),Z5601,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),Z7014,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3355⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4727,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1789,Z5808,Z1789,Z1789⟩,⟨(R u120 Z2671 120),(R Z7556 u64 64),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3596⟩,⟨⟨(R u93 Z1077 93),Z4887,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1989 39),Z6550,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2952,(R Z7807 u64 64),Z2952,Z2952⟩,Z3873⟩,⟨⟨Z1329,Z5471,Z1329,Z1329⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z6834 u68 68) u92 92),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R u108 Z3090 108),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4373,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1386,Z5508,Z1386,Z1386⟩,⟨(R u109 Z2321 109),(R Z6861 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3211⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4552,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u29 Z1566 29),Z5667,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),(R (R Z7127 u64 64) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3458⟩,⟨⟨Z920,Z4813,Z920,Z920⟩,⟨Z1850,(R (R Z5986 u68 68) u92 92),Z1850,Z1850⟩,⟨(R u120 Z2771 120),(R Z7697 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3707⟩,⟨⟨(R Z1169 u24 24),Z5367,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u120 Z2073 120),Z6683,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z2991,Z3992⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4432,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1428,Z5540,Z1428,Z1428⟩,⟨(R u109 Z2357 109),(R Z6890 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3297⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4604,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5715,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2578 49),(R Z7362 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3505⟩,⟨⟨Z970,Z4832,Z970,Z970⟩,⟨Z1936,Z6119,Z1936,Z1936⟩,⟨(R u120 Z2822 120),Z7735,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3759⟩,⟨⟨(R u120 (R u88 Z1242 88) 120),Z5424,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R Z2157 u44 44),(R Z6738 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3030,Z4016⟩⟩,⟨⟨⟨Z164,Z4490,Z164,Z164⟩,⟨(R u93 Z1488 93),Z5575,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2472 108),Z6962,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3324⟩,⟨⟨(R u14 Z478 14),Z4691,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1737,Z5751,Z1737,Z1737⟩,⟨(R u113 Z2617 113),Z7523,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3566⟩,⟨⟨Z1003,Z4861,Z1003,Z1003⟩,⟨Z1968,Z6426,Z1968,Z1968⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7773,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,Z3823⟩,⟨⟨(R u93 Z1293 93),Z5448,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2223 108),(R Z6800 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3052,Z4048⟩⟩,⟨⟨⟨(R u14 Z265 14),Z4527,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5606,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2511 113),(R Z7060 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3372⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4794,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1815,Z5844,Z1815,Z1815⟩,⟨(R u49 Z2682 49),(R Z7582 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3616⟩,⟨⟨Z1095,Z4893,Z1095,Z1095⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6567 u64 64),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2962,(R Z7816 u64 64),Z2962,Z2962⟩,Z3877⟩,⟨⟨(R (R Z1354 u74 74) u92 92),Z5478,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6840 u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R u45 (R u29 Z3115 29) 45),Z4328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21339 ok21339)
