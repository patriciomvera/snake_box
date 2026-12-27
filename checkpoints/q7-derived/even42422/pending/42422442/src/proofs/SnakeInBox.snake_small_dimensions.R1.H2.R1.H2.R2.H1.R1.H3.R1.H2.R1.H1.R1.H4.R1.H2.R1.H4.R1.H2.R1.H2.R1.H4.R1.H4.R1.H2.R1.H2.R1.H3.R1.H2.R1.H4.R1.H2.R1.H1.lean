import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s36074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 140748494503944) (lf 57349)) (node (lf 15570641060) (lf 900805697045331996) (lf 15570641060) (lf 15570641060)) (node (lf 114912724033677) (lf 9371954882630858309662) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 10402037768) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885787659) (lf 100065222246435) (lf 7674593222366639472676) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 1144014370574942262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364932) (lf 7084360466799689891884) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461525) (lf 882790748645785614) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1204243) (lf 810740302842593320) (lf 8781713142954398154832) (lf 1204243)) (node (lf 1548349) (lf 774704903049543708) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 8265096203806836424750) (lf 8523604055) (lf 8523604055)) (node (lf 17249067201) (lf 1071946881670430756) (lf 17249067201) (lf 17249067201))) (node (node (lf 88255274378863047984037892) (lf 878307492667850806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 6715371534432717832222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 12885540928) (lf 15906709733) (lf 15906709733)) (node (lf 3309873) (lf 1071965573368102982) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138823) (lf 3309933) (lf 1071964470836232200) (lf 1138823)) (node (lf 4094009357) (lf 1134993977180651550) (lf 4094009357) (lf 4094009357)) (node (lf 61028197556239) (lf 8264925063722461151272) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 138002668584968) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9887797112474035109892) (lf 1179683) (lf 1153049058962374692) (lf 9887797112474035109892)) (node (lf 134153036538034) (lf 13691387980) (lf 134153036538034) (lf 134153036538034)) (node (lf 1843415) (lf 8265006130714777223212) (lf 1843415) (lf 1843415)) (node (lf 140204310421719) (lf 140754333843470) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256777044238822162438) (lf 783720904101576748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091061) (lf 7084360458003596869660) (lf 16980091061) (lf 16980091061)) (node (lf 193520556802128) (lf 7527172400960118521908) (lf 193520556802128) (lf 193520556802128)) (node (lf 3547567) (lf 1062940781927301158) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 1144019869408149568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 7379481342685233922078) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 112163608428616) (lf 7449927751) (lf 7449927751)) (node (lf 3408193) (lf 1130537660848177232) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 7674584201973245181964) (lf 2483134469)) (node (lf 3154468903) (lf 783720902826508332) (lf 3154468903) (lf 3154468903)) (node (lf 15101206729) (lf 900812289685913640) (lf 15101206729) (lf 15101206729)) (node (lf 17248936169) (lf 85221546557452) (lf 17248936169) (lf 17248936169))) (node (node (lf 6346382602072256233604) (lf 864780749122306076) (lf 140750642249784) (lf 6346382602072256233604)) (node (lf 1107989974220161190) (lf 6346391615862070296604) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056415) (lf 1144008871808450604) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 17181925396) (lf 2072827) (lf 2072827))) (node (node (lf 34636696838159) (lf 1008900885470511148) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114341567) (lf 9371765730346996776988) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 7527136373262611120182) (lf 876647) (lf 876647)) (node (lf 3195157) (lf 138004279394360) (lf 3195157) (lf 3195157))) (node (node (lf 6715398561535624495238) (lf 1135019269370642508) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 7822239229252087496734) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 9371954907919625748556) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 1130534364192292972) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764852231) (lf 13086867491) (lf 7674728318260832927758) (lf 4764852231)) (node (lf 4362461225) (lf 11678122030) (lf 4362461225) (lf 4362461225)) (node (lf 14430134419) (lf 116559507521576) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 1062934733606715404) (lf 7986896979) (lf 7986896979))) (node (node (lf 96216999387275) (lf 878300893987373086) (lf 8707800059272789360708) (lf 96216999387275)) (node (lf 1564861) (lf 6641584557038233780252) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 9371765740242601426990) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 138005219033110) (lf 2089087) (lf 2089087))) (node (node (lf 12953297041) (lf 1008901980485435427) (lf 12953297041) (lf 12953297041)) (node (lf 1614019) (lf 9371864809538799108124) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 138550679928886) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 1130533261996294212) (lf 3522847) (lf 3522847))) (node (node (lf 3825541157) (lf 15033983072) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 918821190637289502) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 138553498501216) (lf 16040943819) (lf 16040943819)) (node (lf 3391829) (lf 140753864188020) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 90119) (lf 3228003) (lf 936839987327189000) (lf 90119)) (node (lf 11611234443) (lf 1134992877669023772) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 6420241649148895789096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 90170355646472) (lf 16980484301) (lf 16980484301))) (node (node (lf 9597722763) (lf 107215269789760) (lf 936838887815708708) (lf 9597722763)) (node (lf 64325255864371) (lf 954868683783176256) (lf 64325255864371) (lf 64325255864371)) (node (lf 52232641372183) (lf 7822230229749414133804) (lf 52232641372183) (lf 52232641372183)) (node (lf 1135041812513980628) (lf 936833944174329870) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 115460667555987) (lf 107213658636328) (lf 1153056758496673872) (lf 115460667555987)) (node (lf 8389140541) (lf 9371720694350722990108) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 9298167915131978907694) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 140748495216676) (lf 3187075) (lf 3187075))) (node (node (lf 95119098552453) (lf 13087719478) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 8264898036627138740254) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 116561118134336) (lf 16443613413) (lf 16443613413)) (node (lf 3277107) (lf 1107994370387132486) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1062958370958917640) (lf 1204363)) (node (lf 95119232770189) (lf 810740301567524904) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 7822230227550390878248) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584176538181550126) (lf 138004547862536) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112709673787531) (lf 138549405024380) (lf 1044926379994841126) (lf 112709673787531)) (node (lf 1499191) (lf 1179726) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 7527172396562072010796) (lf 1745097) (lf 1745097)) (node (lf 140204310323383) (lf 10402332692) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286299) (lf 810742495423397932) (lf 1286299) (lf 1286299)) (node (lf 9298023808193998979228) (lf 7822230220953321111580) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305041) (lf 8265060178308352278580) (lf 15101305041) (lf 15101305041)) (node (lf 3260681) (lf 1130537658029604902) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120682653817520134) (lf 109962102161480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 95668115193886) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 123158724870216) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 140754334384208) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 7674728317161321299980) (lf 4630814725)) (node (lf 7449468967) (lf 900814493138354220) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 9298059825442386935848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15906709713) (lf 738675560435449868) (lf 15906709713) (lf 15906709713))) (node (node (lf 7527046286980775231620) (lf 107212853329948) (lf 140751447654456) (lf 7527046286980775231620)) (node (lf 1107989974220161190) (lf 7084261378811794538524) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728667) (lf 8265105209906579554348) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 107762541953046) (lf 2072701) (lf 2072701))) (node (node (lf 14966579343) (lf 1135001672419213347) (lf 14966579343) (lf 14966579343)) (node (lf 12819226783) (lf 8265006121918684200988) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 9371810780636921724982) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277079) (lf 138004682096696) (lf 3277079) (lf 3277079))) (node (node (lf 8486322024707295297670) (lf 639043) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 9371765731446508404766) (lf 15638012103) (lf 15638012103)) (node (lf 13282128667113555558440) (lf 14362001486) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457357) (lf 1108015261108060268) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208351879) (lf 107212988088350) (lf 1153052356020912142) (lf 11208351879)) (node (lf 167130062766124) (lf 900818891184865332) (lf 167130062766124) (lf 167130062766124)) (node (lf 64327135158341) (lf 123156577386536) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 1098963530625744908) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911367) (lf 918841536971112478) (lf 9076861041537218084932) (lf 96217938911367)) (node (lf 2056381) (lf 756690504540028956) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 8265006131814288850990) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902398014) (lf 90170355810340) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1008911880251736208) (lf 1135002774548742190) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1613893) (lf 1144000075715428380) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 109964048269376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 1107993270875504708) (lf 3260709) (lf 3260709))) (node (node (lf 57728185999397) (lf 17046986878) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 9371864810638310735902) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478797) (lf 16844546056) (lf 68726792478797) (lf 68726792478797)) (node (lf 3539287) (lf 882782497342062600) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 286739) (lf 3211625) (lf 108856349229064) (lf 286739)) (node (lf 15771984011) (lf 783713206245113886) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898083468) (lf 7527046293573482151976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 10402332680) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7453250302387237781643) (lf 112163273441356) (lf 7674737337554715590692) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 918844284810657864) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 7084369473998944649260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041811574325428) (lf 1062934733740933134) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 46732801187861) (lf 11275624488) (lf 9076897092324469669996) (lf 46732801187861)) (node (lf 4094009373) (lf 7379481341585722294300) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 8264961099116549947444) (lf 17114587295) (lf 17114587295)) (node (lf 3260675) (lf 882796796832153638) (lf 3260675) (lf 3260675))) (node (node (lf 125905424130181) (lf 107215269249088) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687948871) (lf 7084324430306089467934) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547813) (lf 9371909865326282195008) (lf 16443547813) (lf 16443547813)) (node (lf 3211577) (lf 140754334302278) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597587) (lf 3178869) (lf 1062963868517138440) (lf 1597587)) (node (lf 130304812884109) (lf 918826692624613416) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523156041) (lf 9371756729744811786280) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911023) (lf 138005084798984) (lf 16040911023) (lf 16040911023))) (node (node (lf 112709673787525) (lf 734173611149213724) (lf 1153030367398641702) (lf 112709673787525)) (node (lf 31339772698647) (lf 1135023663994601556) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 9371846803936382615596) (lf 761939) (lf 761939)) (node (lf 1144050111280365750) (lf 108862053597204) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1286173) (lf 878307491996762156) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 9371756723147742019612) (lf 8523358271) (lf 8523358271)) (node (lf 1843409) (lf 1008905279020580916) (lf 1843409) (lf 1843409)) (node (lf 3195149) (lf 140754334040102) (lf 3195149) (lf 3195149))) (node (node (lf 127005338443943) (lf 13423370312) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 7527082316872943042590) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 13690847308) (lf 15638257831) (lf 15638257831)) (node (lf 3293509) (lf 1130534363923857512) (lf 3293509) (lf 3293509)))) (node (node (node (lf 107763146522757) (lf 3359103) (lf 9076861010750892507148) (lf 107763146522757)) (node (lf 131403384938639) (lf 11543904300) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 8265060171711282511912) (lf 5704933395) (lf 5704933395)) (node (lf 140753462198504) (lf 85221546852364) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 43432789794827) (lf 13087506460) (lf 140753461166136) (lf 43432789794827)) (node (lf 35737953542185) (lf 7822131141761518780444) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 138550008840236) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675216444) (lf 114359611818006) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12953313437) (lf 864786796906020910) (lf 12953313437) (lf 12953313437)) (node (lf 4362592313) (lf 7527172387765978988572) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 112162400469046) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 17181925432) (lf 3440925) (lf 3440925))) (node (node (lf 22542605918217) (lf 963886881576763476) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077641) (lf 7822284265248361283614) (lf 15638077641) (lf 15638077641)) (node (lf 15638257833) (lf 16912449614) (lf 15638257833) (lf 15638257833)) (node (lf 3178833) (lf 140754334613612) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188972292462395396) (lf 94568939913260) (lf 1108015258624950292) (lf 1188972292462395396)) (node (lf 3691421747) (lf 1135006071808557108) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 139649252048936) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 140754333827084) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 783713206245908618) (lf 10603749406) (lf 8560226107782356140102) (lf 783713206245908618)) (node (lf 2056383) (lf 9297915703657241051164) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 900815588220796974) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099734106334) (lf 891802896575283236) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 417827) (lf 878307492533633076) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 117658213859356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 7896125303430559924288) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 140750642700356) (lf 3227943) (lf 3227943))) (node (node (lf 7046766601) (lf 1144052856904466556) (lf 7046766601) (lf 7046766601)) (node (lf 59928551661581) (lf 1144001175227056158) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 108862054031430) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473755) (lf 140747017928712) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 891820483057057800) (lf 1138821)) (node (lf 7315234859) (lf 918821195066474526) (lf 7315234859) (lf 7315234859)) (node (lf 61029271347279) (lf 6641611585233067819048) (lf 61029271347279) (lf 61029271347279)) (node (lf 1957999) (lf 108862053597192) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888517) (lf 116557896908835) (lf 8781587017975575740452) (lf 24740957888517)) (node (lf 134702322573477) (lf 1135017066924834888) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553951430) (lf 7379562415175108132908) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975162455) (lf 1098963530759962638) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47832446984211) (lf 1144006672784883747) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559213) (lf 95667980976156) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 8265006135112823734324) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3416479) (lf 936839992360697894) (lf 3416479) (lf 3416479))) (node (node (lf 6641602578041397330052) (lf 12885450816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 7822194193255813709854) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 138551351017536) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 1130533262801600592) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 140753058463752) (lf 1409359877)) (node (lf 1062952877763674252) (lf 1008898685172187176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513254010252525640) (lf 8264961092519480180776) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1144045712696983726) (lf 17180876808) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049477) (lf 774708756574732316) (lf 9076861025044543668262) (lf 95118293049477)) (node (lf 65424633159703) (lf 16912613500) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 112161729380396) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 129752774836244) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164998020038606868) (lf 918828892922937388) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341871) (lf 7822239228152575868956) (lf 8523341871) (lf 8523341871)) (node (lf 876645) (lf 9371954894725486215220) (lf 876645) (lf 876645)) (node (lf 3211535) (lf 138001997414456) (lf 3211535) (lf 3211535))) (node (node (lf 100617059360903) (lf 1008918477656555596) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 98966650126366) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 9371900864724097204300) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 1130538761970434152) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 7674584203072756809742) (lf 2617319431)) (node (lf 1071961176664260750) (lf 864786795630952494) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 1008898681950814248) (lf 14430150867) (lf 14430150867)) (node (lf 140753327947984) (lf 1130512367516958732) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 9961448981879698046982) (lf 756694358199435294) (lf 8707755023276515573828) (lf 9961448981879698046982)) (node (lf 1007677) (lf 9297870667660967264284) (lf 1007677) (lf 1007677)) (node (lf 6510321693) (lf 7379517380278345973806) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131196) (lf 138004547862550) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12953313425) (lf 918829986595848227) (lf 12953313425) (lf 12953313425)) (node (lf 565315) (lf 7822338307344378200092) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 116560447045686) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 1130517868833275972) (lf 3359007) (lf 3359007))) (node (node (lf 7046766631) (lf 14362632278) (lf 7046766631) (lf 7046766631)) (node (lf 7181295691) (lf 9371810767442782191646) (lf 7181295691) (lf 7181295691)) (node (lf 7449976939) (lf 9371954912317672259668) (lf 7449976939) (lf 7449976939)) (node (lf 3195219) (lf 1130538762373087342) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1188989886728839174) (lf 95667175841838) (lf 140753058463766) (lf 1188989886728839174)) (node (lf 16308936883) (lf 918834389206007862) (lf 16308936883) (lf 16308936883)) (node (lf 16443416787) (lf 7527055302971760164908) (lf 16443416787) (lf 16443416787)) (node (lf 13724904574675183108148) (lf 747682759824424974) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114908697059469) (lf 1144003926154002462) (lf 9076861042636729712710) (lf 114908697059469)) (node (lf 1400987) (lf 6715389547731715719196) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 8265060175009817395246) (lf 6510338127) (lf 6510338127)) (node (lf 9408965512754617893054) (lf 1044925283906158628) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1466531) (lf 13087703092) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 139648446742556) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 9371864829330008408128) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 1044943975603830854) (lf 3391789) (lf 3391789))) (node (node (lf 127554691580068) (lf 783712106733486108) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912724082885) (lf 117658348077086) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 85221546491912) (lf 15906726093) (lf 15906726093)) (node (lf 3375457) (lf 90163711868936) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 91263223513096) (lf 90117)) (node (lf 1400875) (lf 918820095554846748) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 138549069316126) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 16844488712) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033271307) (lf 100066498052150) (lf 8560036937906308562980) (lf 5033271307)) (node (lf 1482805) (lf 900825488254632000) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7379508371979579588652) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 1130511268139532302) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 819747494782369827) (lf 9076861048134287851600) (lf 1543675923)) (node (lf 4362575925) (lf 7822194192156302082076) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 116559910174766) (lf 6376054815) (lf 6376054815)) (node (lf 17249050817) (lf 1130537657895387172) (lf 17249050817) (lf 17249050817))) (node (node (lf 88255274414891845003001860) (lf 900827140072210486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 7379454321087469649950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 1135012667535769664) (lf 16443580645) (lf 16443580645)) (node (lf 3326257) (lf 1130534361642156102) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1204359) (lf 3342701) (lf 140750642249736) (lf 1204359)) (node (lf 7315234829) (lf 1144001176435408926) (lf 7315234829) (lf 7315234829)) (node (lf 61029271330887) (lf 95668786282536) (lf 61029271330887) (lf 61029271330887)) (node (lf 13503584176538450182190) (lf 127553751547912) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9887797121270128132100) (lf 1335440) (lf 9076861023945032040484) (lf 9887797121270128132100)) (node (lf 134152566751396) (lf 1135019265948090444) (lf 134152566751396) (lf 134152566751396)) (node (lf 1761481) (lf 105564659515436) (lf 1761481) (lf 1761481)) (node (lf 140204310421687) (lf 90170355646484) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269787) (lf 783720897659125804) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 7379508363183486566428) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 900818886755680308) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 1130533259983028262) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 1144021520621748288) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 783713201815928862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 9371864833728054919240) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 1107999867945271376) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 1153011673955860492) (lf 4630618117)) (node (lf 3154468879) (lf 810742500590780460) (lf 3154468879) (lf 3154468879)) (node (lf 123709085524113) (lf 7822320299542938452008) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040927441) (lf 137998104690700) (lf 16040927441) (lf 16040927441))) (node (node (lf 7526974222789667537028) (lf 878307490923020316) (lf 1044943972181000248) (lf 7526974222789667537028)) (node (lf 135252682399922) (lf 6420178592157042720796) (lf 135252682399922) (lf 135252682399922)) (node (lf 1826971) (lf 8265096202707324796972) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 90170355646486) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613777399830) (lf 1008913530458210348) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 7379562406379015110684) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 864791189248278582) (lf 843843) (lf 843843)) (node (lf 3277077) (lf 129752774836280) (lf 3277077) (lf 3277077))) (node (node (lf 8486322024707362447522) (lf 1144026468625399884) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595147973) (lf 8264961087021922041886) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621353597059760200) (lf 138552156323916) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3162443) (lf 1099008061853302892) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617434119) (lf 89620667826204) (lf 1153035863346249742) (lf 2617434119)) (node (lf 4362444841) (lf 1144009972528431150) (lf 4362444841) (lf 4362444841)) (node (lf 16309182611) (lf 9298113868637915480104) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 1130533258238197772) (lf 16577896691) (lf 16577896691))) (node (node (lf 96216999387271) (lf 819744752982736926) (lf 8781587035567761784900) (lf 96216999387271)) (node (lf 1548467) (lf 6715371533333206204444) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 7527136368864564609070) (lf 6241755165) (lf 6241755165)) (node (lf 69826975227999) (lf 17181925398) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1581201) (lf 11677319203) (lf 1581201) (lf 1581201)) (node (lf 1630403) (lf 954848888547295260) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 139650191573046) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 1071964473856475204) (lf 3178789) (lf 3178789))) (node (node (lf 2751766537) (lf 16912769148) (lf 2751766537) (lf 2751766537)) (node (lf 15772246155) (lf 7822338308443889827870) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 139653010145376) (lf 15772246187) (lf 15772246187)) (node (lf 3359063) (lf 140754334679156) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548871) (lf 3309923) (lf 1044926379994693640) (lf 548871)) (node (lf 15772000427) (lf 1144000076923781148) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 6641602578033813061672) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 137999715434504) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624254603) (lf 109960827043875) (lf 1044925280483213348) (lf 13624254603)) (node (lf 31339638464533) (lf 12886081600) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 98967589650476) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 1130517865209397262) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29139004465171) (lf 954870334661230632) (lf 9076861061328427384936) (lf 29139004465171)) (node (lf 4094074925) (lf 6641611578635998052380) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 9371954891426951331886) (lf 17114603743) (lf 17114603743)) (node (lf 3195139) (lf 140754334023716) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 1144014371850010678) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 92369580261406) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 9298113881832055013440) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 1130538759688732742) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3309935) (lf 1071965570347876360) (lf 1335435)) (node (lf 130303739125925) (lf 819747500822282280) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 8264952085320225423400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718443) (lf 130852286480392) (lf 17114718443) (lf 17114718443))) (node (node (lf 95118293049483) (lf 138551552508028) (lf 140748628885542) (lf 95118293049483)) (node (lf 31339772796951) (lf 138548129792078) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843401) (lf 900814488709169196) (lf 1843401) (lf 1843401)) (node (lf 140204310192311) (lf 16844783636) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302683) (lf 878300894926897196) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 8264952078723155656732) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 112162266251316) (lf 1843421) (lf 1843421)) (node (lf 3293449) (lf 1107976778201088038) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120685952352403462) (lf 109964249645128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 9371729702649489375262) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 138551887888456) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 1062977065811017832) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 1153030365653811212) (lf 11074117765)) (node (lf 7449468943) (lf 918828891647868972) (lf 7449468943) (lf 7449468943)) (node (lf 1728595) (lf 9371846801737359360040) (lf 1728595) (lf 1728595)) (node (lf 17248919761) (lf 1130493675819008012) (lf 17248919761) (lf 17248919761))) (node (node (lf 7527046286980976582788) (lf 954870333855924252) (lf 140753058463800) (lf 7527046286980976582788)) (node (lf 35737953558581) (lf 7379409283991684235292) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 123156845821996) (lf 2056395) (lf 2056395)) (node (lf 68727329366109) (lf 138001863180310) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 999903581552459918) (lf 1135014320024813612) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325167) (lf 105563585773596) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 7896107283534492270646) (lf 1892581) (lf 1892581)) (node (lf 3326231) (lf 138005084799032) (lf 3326231) (lf 3326231))) (node (node (lf 1384489) (lf 1597518) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 7379562407478526738462) (lf 14027399365) (lf 14027399365)) (node (lf 1621353597059530792) (lf 1144031961552699470) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3490125) (lf 1108015258960576620) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355835527) (lf 92368640737315) (lf 936838887815544852) (lf 13355835527)) (node (lf 167130062766120) (lf 918833289694380084) (lf 167130062766120) (lf 167130062766120)) (node (lf 46734814781461) (lf 9298167911833444024360) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 1130537656284774412) (lf 16577880243) (lf 16577880243))) (node (node (lf 6420178585566483398790) (lf 107212987547678) (lf 1153051260133146692) (lf 6420178585566483398790)) (node (lf 1564851) (lf 7822176177757792567324) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 105564793733166) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544365527102) (lf 137999715598372) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 303139) (lf 1135014320159031342) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 116558702215196) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 9371846814931498893376) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1130538759554515012) (lf 3309861) (lf 3309861))) (node (node (lf 57727112224777) (lf 17046683715) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 963857187447881758) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 10402881544) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359067) (lf 891789696731021320) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3228009) (lf 114354578456584) (lf 548883)) (node (lf 8633859947400709554314) (lf 810734804009386014) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028331806795) (lf 774711500119310376) (lf 61028331806795) (lf 61028331806795)) (node (lf 130307497500845) (lf 16844783624) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1155085) (lf 9664315427) (lf 1153030367264423972) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 109960827093064) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134471) (lf 819749695416352812) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 1130533258372415502) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645083369476) (lf 11274838056) (lf 1153056760375722092) (lf 10182981059645083369476)) (node (lf 8389107757) (lf 7527055294175667142684) (lf 8389107757) (lf 8389107757)) (node (lf 1144037465621446814) (lf 100067638165556) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3293443) (lf 1130511269750145062) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499013) (lf 963875879145439267) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834057990151) (lf 7379472335485979164702) (lf 47834057990151) (lf 47834057990151)) (node (lf 15369543845) (lf 123158187999296) (lf 15369543845) (lf 15369543845)) (node (lf 3277113) (lf 1044949473161969744) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3195253) (lf 140751447654408) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 92368641048616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412365) (lf 7379517376979811090472) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718383) (lf 135250333057032) (lf 17114718383) (lf 17114718383))) (node (node (lf 95118293082253) (lf 878288799225069596) (lf 8707800042780114944038) (lf 95118293082253)) (node (lf 65424767508519) (lf 1144030863249358932) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 918828887218683948) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280234678) (lf 138002668584980) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 33537050976269) (lf 900814494413422636) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309023) (lf 7084369465202851627036) (lf 4228309023) (lf 4228309023)) (node (lf 2105569) (lf 12080234548) (lf 2105569) (lf 2105569)) (node (lf 3244301) (lf 107762541953080) (lf 3244301) (lf 3244301))) (node (node (lf 100616656707719) (lf 1144024269602144328) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 810734799580200990) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1135019264605536332) (lf 16577847527) (lf 16577847527)) (node (lf 3342661) (lf 1099005862830047336) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3383707) (lf 140747017977870) (lf 1105927)) (node (lf 855780147877691534) (lf 1135001673762045996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7718232147) (lf 112161460944936) (lf 7718232147) (lf 7718232147)) (node (lf 130857723298000) (lf 137998104985612) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 25840603750407) (lf 1135014318951071772) (lf 140753863868472) (lf 25840603750407)) (node (lf 1405154423445291048) (lf 7895918118056491204636) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6510321749) (lf 139649520484396) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050138345532) (lf 127553751547926) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1302673) (lf 878307492130979886) (lf 1302673) (lf 1302673)) (node (lf 1441187619047702584) (lf 900805692616146972) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 9371864823832450269238) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 891820488761327684) (lf 3473693) (lf 3473693))) (node (node (lf 57727112241189) (lf 14228414548) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249747652) (lf 7896071241543333707806) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241449) (lf 17046683726) (lf 15638241449) (lf 15638241449)) (node (lf 3211601) (lf 1099009161364930670) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188989884648439812) (lf 107213927612460) (lf 140753863868436) (lf 1188989884648439812)) (node (lf 92487031301390908245950482) (lf 1144013271063314484) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879364) (lf 9372080988917983051816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329300565) (lf 85221680775182) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 783713206245908614) (lf 13087522846) (lf 8707800060372300988486) (lf 783713206245908614)) (node (lf 1466539) (lf 9371702679952213475356) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 109962840309806) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106302) (lf 1130512369127571492) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351843) (lf 107214463942708) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 9371909845535072895004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 8265060184905422045248) (lf 7047258149) (lf 7047258149)) (node (lf 3260711) (lf 140754334285892) (lf 3260711) (lf 3260711))) (node (node (lf 57728185999369) (lf 711654512695427100) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947140) (lf 116558836432926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 127553751703656) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3490139) (lf 127550328307720) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 936856480001851400) (lf 1204357)) (node (lf 59926403964941) (lf 86871082909726) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806735) (lf 6715398561528040243240) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 108859906113544) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42333143932933) (lf 116561319952468) (lf 9002947946860493013028) (lf 42333143932933)) (node (lf 134702859460773) (lf 1144024266179592264) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101255893) (lf 864785691690139692) (lf 15101255893) (lf 15101255893)) (node (lf 69826975031351) (lf 1107970730014720014) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447049751) (lf 1144006675268616232) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980123837) (lf 9297942725255005323292) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818524) (lf 105565196386356) (lf 193520556818524) (lf 193520556818524)) (node (lf 3449251) (lf 1130517866820010022) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113757855906) (lf 13087801408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023044231) (lf 7895981169550786134046) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 139650862661696) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 1071971070926241872) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3277175) (lf 1108015258624950280) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 11275468840) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 100066832859176) (lf 14027432137) (lf 14027432137)) (node (lf 16040960233) (lf 17181925384) (lf 16040960233) (lf 16040960233))) (node (node (lf 112710479093893) (lf 878296495806578716) (lf 1153052357631524902) (lf 112710479093893)) (node (lf 135801968418983) (lf 17046831230) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 9371864818334892130348) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 138004547862548) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020038606860) (lf 918841537910636588) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 8264961085922410414108) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 138550545711156) (lf 942181) (lf 942181)) (node (lf 3244303) (lf 114359611818040) (lf 3244303) (lf 3244303))) (node (node (lf 127005875364007) (lf 1008918479804039244) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 9297969747952281223198) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 117661435084876) (lf 16577781927) (lf 16577781927)) (node (lf 3260743) (lf 140753058881640) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 1153012773601722382) (lf 4764803079)) (node (lf 1071961176664227982) (lf 900815592649981998) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 11274928168) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 936833944040112140) (lf 1990771) (lf 1990771))) (node (node (lf 9961593105863866925062) (lf 774708756708950046) (lf 8781541999571487998020) (lf 9961593105863866925062)) (node (lf 516123) (lf 9371657643955939688476) (lf 516123) (lf 516123)) (node (lf 6241820749) (lf 819750794927980590) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 130852286480406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286289) (lf 918829986596020270) (lf 1286289) (lf 1286289)) (node (lf 581699) (lf 8265060165114212745244) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 9298113876334496874550) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 1044942876092203076) (lf 3408159) (lf 3408159))) (node (node (lf 31338833174537) (lf 14362001475) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214667) (lf 7527172388865490616350) (lf 5302214667) (lf 5302214667)) (node (lf 7315742795) (lf 139652204838996) (lf 7315742795) (lf 7315742795)) (node (lf 3277139) (lf 140753461534830) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1188989886728839172) (lf 107214061830190) (lf 1108015258624950294) (lf 1188989886728839172)) (node (lf 12282388627) (lf 100065222443062) (lf 12282388627) (lf 12282388627)) (node (lf 14832804037) (lf 783720898397323308) (lf 14832804037) (lf 14832804037)) (node (lf 139104664576213) (lf 1130494775464869902) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14026940559) (lf 1144021518340046878) (lf 1153052359779008582) (lf 14026940559)) (node (lf 2056363) (lf 7084324429206577840156) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 112161863598126) (lf 8523620447) (lf 8523620447)) (node (lf 17249067261) (lf 1130531060825522212) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351717) (lf 1144013272338382900) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 9372080982320913285148) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 954868679756595264) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 1130531063107223622) (lf 3178801) (lf 3178801))) (node (node (lf 127554691580068) (lf 810733704497758236) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912724082829) (lf 9298122870339612098590) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 137998104625160) (lf 15906726061) (lf 15906726061)) (node (lf 3408225) (lf 891802890870751240) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 882796790993436680) (lf 155653)) (node (lf 3154485291) (lf 85771571281948) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 139648580960286) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 10402054152) (lf 15906676941) (lf 15906676941))) (node (node (lf 2885804043) (lf 107214598701110) (lf 8781397866791225835556) (lf 2885804043)) (node (lf 31339638579237) (lf 918839886764146752) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 7527082324569524437036) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664330421) (lf 891797947900542990) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5570207763) (lf 900827139132686376) (lf 1153051260938453072) (lf 5570207763)) (node (lf 4362575917) (lf 94568469331996) (lf 4362575917) (lf 4362575917)) (node (lf 8523604047) (lf 117659421818926) (lf 8523604047) (lf 8523604047)) (node (lf 1157564759124213952) (lf 1130538757407031332) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 88255274414894044026257412) (lf 12215148598) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 7822176178857304195102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1144019866924728384) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 1098987171132375110) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335431) (lf 3162479) (lf 936857579513495560) (lf 1335431)) (node (lf 59926403915789) (lf 774711504548495400) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104501263) (lf 7379508369780556333096) (lf 52232104501263) (lf 52232104501263)) (node (lf 13503516619794991923246) (lf 138004279394312) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887797121271134789636) (lf 1179715) (lf 882796790993584166) (lf 9887797121271134789636)) (node (lf 1098981675319574692) (lf 1144026465202847820) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101239497) (lf 9298023798844391161900) (lf 15101239497) (lf 15101239497)) (node (lf 135805995245751) (lf 137999715434516) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 237595) (lf 878297596391964716) (lf 237595) (lf 237595)) (node (lf 16980091053) (lf 7527082315773431414812) (lf 16980091053) (lf 16980091053)) (node (lf 15101321425) (lf 109963242962996) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 1071947981182058534) (lf 3211529) (lf 3211529))) (node (node (lf 88858040197222780681601030) (lf 918844280247222307) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 7822203200455068467230) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 13422411848) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 1130538760359821392) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 140746884055052) (lf 2483200005)) (node (lf 7449468971) (lf 819749699845537836) (lf 7449468971) (lf 7449468971)) (node (lf 14027399313) (lf 8265042157312772997160) (lf 14027399313) (lf 14027399313)) (node (lf 17248936145) (lf 85221546573836) (lf 17248936145) (lf 17248936145))) (node (node (lf 7527046280383705464964) (lf 900827138327379996) (lf 140750776483896) (lf 7527046280383705464964)) (node (lf 135252212596902) (lf 6641539521041959993372) (lf 135252212596902) (lf 135252212596902)) (node (lf 1728715) (lf 116559775957036) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 91269867290646) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399822) (lf 11543085091) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 864776895597117468) (lf 12819292319) (lf 12819292319)) (node (lf 843811) (lf 7822284278442500816950) (lf 843811) (lf 843811)) (node (lf 3162391) (lf 138004547862584) (lf 3162391) (lf 3162391))) (node (node (lf 8486285992611741450374) (lf 117660831105102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 100066161770526) (lf 14027399367) (lf 14027399367)) (node (lf 1621353597059760168) (lf 139651667968076) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3244363) (lf 1130537662727225452) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764917767) (lf 107212853870620) (lf 1153049057485979662) (lf 4764917767)) (node (lf 1369129474180087848) (lf 819754097892048948) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8929188018558074372242) (lf 8265105207707556298792) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 1071941932861472780) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938927759) (lf 864780749256523806) (lf 1153035866970128452) (lf 96217938927759)) (node (lf 1548459) (lf 7379454319987958022172) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 864786791201767470) (lf 8389369885) (lf 8389369885)) (node (lf 69826975227967) (lf 747687708499165220) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1843345) (lf 11678277678) (lf 1843345) (lf 1843345)) (node (lf 1663171) (lf 10469621788) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 9372080996614564446262) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 1130534361507938372) (lf 3195173) (lf 3195173))) (node (node (lf 7046766629) (lf 16912449603) (lf 7046766629) (lf 7046766629)) (node (lf 1053954476615417994) (lf 8265060166213724373022) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 9372081019704308629600) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424599) (lf 140753998143606) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 140748628738056) (lf 155659)) (node (lf 11745452171) (lf 756691608480841758) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 7084324435803647606824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 91269867290632) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476787339) (lf 109964250185800) (lf 140748494667812) (lf 11476787339)) (node (lf 64325255864357) (lf 1135012668878323776) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672326) (lf 9297969755648862617644) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135041812513849524) (lf 1044920335231418382) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46731190509587) (lf 1008898681950502947) (lf 1153056760107286632) (lf 46731190509587)) (node (lf 4094074909) (lf 6715398554930970476572) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 138550143057966) (lf 17114587351) (lf 17114587351)) (node (lf 3219847) (lf 91269867438118) (lf 3219847) (lf 3219847))) (node (node (lf 99517145063557) (lf 918841539252813888) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834058006599) (lf 9371702681051725103134) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 9371900858127027437632) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 140750777180230) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3342703) (lf 140750776483848) (lf 1597579)) (node (lf 130304812884133) (lf 864783497096069160) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929432590) (lf 98967321215016) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 138004682096648) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835723) (lf 139648916652158) (lf 7305793449980110340134) (lf 112711552835723)) (node (lf 65424767508531) (lf 139647641436238) (lf 65424767508531) (lf 65424767508531)) (node (lf 123159665344712) (lf 7822320301741961707564) (lf 123159665344712) (lf 123159665344712)) (node (lf 135805189939383) (lf 107762541953044) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269907) (lf 819749701120606252) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 98966515908636) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 9298077846437966217268) (lf 17248821469) (lf 17248821469)) (node (lf 3326217) (lf 1130538757541249062) (lf 3326217) (lf 3326217))) (node (node (lf 100617059377319) (lf 963880284506996808) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 6715425577628246376478) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 139651399532616) (lf 16577798375) (lf 16577798375)) (node (lf 3227973) (lf 1130533264412213352) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 8707800028486463782924) (lf 13221601413)) (node (lf 61026049777679) (lf 94567664304172) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 918826688195428392) (lf 5839167571) (lf 5839167571)) (node (lf 17248886993) (lf 747682759690207244) (lf 17248886993) (lf 17248886993))) (node (node (lf 1171471) (lf 10940022812) (lf 1108015258624950328) (lf 1171471)) (node (lf 31339772813353) (lf 7526983236581629083676) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 9298167914032467279916) (lf 1663131) (lf 1663131)) (node (lf 68727329366077) (lf 108862053597206) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1302685) (lf 1144008874291871788) (lf 1302685) (lf 1302685)) (node (lf 17114325151) (lf 9298023790048298139676) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 109963377180726) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 138005219033144) (lf 3375389) (lf 3375389))) (node (node (lf 2751782949) (lf 138551552344142) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035269) (lf 7527136360068471586846) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353596925313064) (lf 15033172046) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3359055) (lf 1130538762238869612) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 92369916657704) (lf 936857579513495572) (lf 13356032135)) (node (lf 167130062749736) (lf 98965710815284) (lf 167130062749736) (lf 167130062749736)) (node (lf 64327135158293) (lf 9371954888128416448552) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 1107970729880502284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 711647915559436422) (lf 1008895937332641822) (lf 1153052359644790852) (lf 711647915559436422)) (node (lf 1564843) (lf 8264898035527627112476) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 9371810776238875213870) (lf 14832803997) (lf 14832803997)) (node (lf 115457101795695841518534718) (lf 882795697320525860) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 819754099167117364) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 9298113862040845713436) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 918839882334961728) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 140750642249755) (lf 3162407) (lf 3162407))) (node (node (lf 3825541129) (lf 17047249022) (lf 3825541129) (lf 3825541129)) (node (lf 44535388872717) (lf 10603839518) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429645) (lf 85221547401228) (lf 68726792429645) (lf 68726792429645)) (node (lf 3391835) (lf 747675606019325960) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 127550328602632) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 864777999537930270) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 8264916056523206393896) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127393965) (lf 107762541953032) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 24740957888523) (lf 10939924558) (lf 8560226089090658467876) (lf 24740957888523)) (node (lf 93091568025198314593337380) (lf 954873081829687368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038151) (lf 8264961094718503436332) (lf 14967038151) (lf 14967038151)) (node (lf 69826975260759) (lf 1071941932995690510) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 30238650327059) (lf 1134999473395925027) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107741) (lf 783712102304301084) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 7527136372163099492404) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 891803996086911014) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 1008913531800387648) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 7527046288075924013086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 9298167925027583557696) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 1130531063778312272) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1089541) (lf 3309941) (lf 1099005860212703240) (lf 1089541)) (node (lf 1062952877763674276) (lf 954855489643642920) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 7527091329569755938856) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485231) (lf 138005219033096) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112710479126669) (lf 756694358065217564) (lf 1153035864956862502) (lf 112710479126669)) (node (lf 65424767508503) (lf 14362476630) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 7822338316140471222316) (lf 1827037) (lf 1827037)) (node (lf 1112522164304265398) (lf 127553751547924) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 51129237020685) (lf 900827139401121836) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341879) (lf 7527091322972686172188) (lf 8523341879) (lf 8523341879)) (node (lf 17248821457) (lf 117659824472116) (lf 17248821457) (lf 17248821457)) (node (lf 3293453) (lf 138001863180344) (lf 3293453) (lf 3293453))) (node (node (lf 127005875314855) (lf 112163272900684) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 7822230222052832739358) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 8265096220299510841420) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 1130537662458789992) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 140747017994254) (lf 1006706695)) (node (lf 1071961176664260774) (lf 1144008873016803372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839151123) (lf 9298077839840896450600) (lf 5839151123) (lf 5839151123)) (node (lf 140753462198480) (lf 882790748511567884) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 43432789794823) (lf 1144003926019784732) (lf 7674737355146901635140) (lf 43432789794823)) (node (lf 516157) (lf 8264852999531353325596) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 7527082325669036064814) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 138004279394326) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1581215) (lf 900815587817930787) (lf 1581215) (lf 1581215)) (node (lf 140750441922748) (lf 109961632350236) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 1008906378532208694) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 1130512371275055172) (lf 3490077) (lf 3490077))) (node (node (lf 3825541159) (lf 14227767363) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 8265006123018195828766) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 117661971955796) (lf 15638012073) (lf 15638012073)) (node (lf 3244369) (lf 1130537662861443182) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205152082650513412) (lf 95667175669795) (lf 936838887815544854) (lf 9740205152082650513412)) (node (lf 12282405043) (lf 864791193677463606) (lf 12282405043) (lf 12282405043)) (node (lf 12544200348022960848916) (lf 6641611587432091074604) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329169461) (lf 85221680791566) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 783713206178758790) (lf 1134996726899245086) (lf 1153035867104346182) (lf 783713206178758790)) (node (lf 1466523) (lf 6420241642551826022428) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 918829986730311726) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 936838887815544859) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 123155772080156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 112163071557696) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 936857584546742342) (lf 3309863) (lf 3309863))) (node (node (lf 128104447402149) (lf 756690508969213980) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344237589254090412032012) (lf 9298113863140357341214) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 129752774959212) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3539291) (lf 108856348950536) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1044942872669356040) (lf 1335429)) (node (lf 3020201997) (lf 954849992085504030) (lf 3020201997) (lf 3020201997)) (node (lf 61028197556295) (lf 7379481348182792060968) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438291535) (lf 138001997414408) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217805837) (lf 117660831580246) (lf 9076734923155465437220) (lf 42334217805837)) (node (lf 103366241173668) (lf 112159850348620) (lf 103366241173668) (lf 103366241173668)) (node (lf 14430150857) (lf 7822284272944942678060) (lf 14430150857) (lf 14430150857)) (node (lf 13798732086116386390070) (lf 1130538755930636302) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10256632915856606773254) (lf 1144021519011135528) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685058221) (lf 9371729701549977747484) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 9298023803242437673012) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3482023) (lf 1044926383417786406) (lf 3482023) (lf 3482023))) (node (node (lf 8412490009117514285188) (lf 1135012670153392192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575462789314) (lf 8264916051025648255006) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 9372081002112122585152) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 1130534362313244752) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3342711) (lf 140753461166088) (lf 4630585349)) (node (lf 1062952877763625100) (lf 1134999474738790440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724066449) (lf 8265006128515753967656) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248936173) (lf 698136016963354636) (lf 17248936173) (lf 17248936173))) (node (node (lf 112711552835717) (lf 783712100156727324) (lf 891820483057057848) (lf 112711552835717)) (node (lf 135802505322663) (lf 1144052853481914492) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 1008900880974069804) (lf 1810587) (lf 1810587)) (node (lf 1024123) (lf 130852286480404) (lf 1024123) (lf 1024123))) (node (node (lf 990895282651873420) (lf 94568939372588) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 100066027552796) (lf 12953575607) (lf 12953575607)) (node (lf 827459) (lf 139650057355316) (lf 827459) (lf 827459)) (node (lf 3326223) (lf 138002668585016) (lf 3326223) (lf 3326223))) (node (node (lf 127005338427527) (lf 13691805772) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101532530700077023240) (lf 9371756724247253647390) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15503777959) (lf 9371909871923351961676) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 140754334580840) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543626759) (lf 107213926793251) (lf 140747018272782) (lf 1543626759)) (node (lf 3154485289) (lf 918829991159496750) (lf 3154485289) (lf 3154485289)) (node (lf 14295916691) (lf 1144006672785195048) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 1044920335097200652) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961593105864873598986) (lf 878296495940796446) (lf 1153030369411907652) (lf 9961593105864873598986)) (node (lf 1007679) (lf 6346436651858344083484) (lf 1007679) (lf 1007679)) (node (lf 8389369941) (lf 8264961095818015064110) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 138004682096662) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1581213) (lf 918841538044854318) (lf 1581213) (lf 1581213)) (node (lf 614467) (lf 112160655638556) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 123157516910646) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 1130531062973005892) (lf 3473695) (lf 3473695))) (node (node (lf 57728185999399) (lf 14362894422) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 900806792127774750) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 9372081013107238862932) (lf 7449960523) (lf 7449960523)) (node (lf 3342675) (lf 140754334629998) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1138699) (lf 98965710602275) (lf 140753863868438) (lf 1138699)) (node (lf 16308953267) (lf 12214992950) (lf 16308953267) (lf 16308953267)) (node (lf 16443482325) (lf 95669054717996) (lf 16443482325) (lf 16443482325)) (node (lf 139104664576181) (lf 85221681070094) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14026940557) (lf 774711505823563816) (lf 1153055658313941062) (lf 14026940557)) (node (lf 2056347) (lf 7379472334386467536924) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 1008901980485697582) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002305) (lf 1062939682415673380) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 29140078370853) (lf 864791188308672547) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 6346436652957855711262) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 963875879145553984) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 1062958374113345606) (lf 3211569) (lf 3211569))) (node (node (lf 127554691580068) (lf 819740903752515612) (lf 127554691580068) (lf 127554691580068)) (node (lf 121510062301381) (lf 9371909846634584522782) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639757) (lf 85221680726024) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473761) (lf 936838887815544840) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 548869) (lf 3195235) (lf 891803990382395400) (lf 548869)) (node (lf 11745468587) (lf 10470162460) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 9372080983420424912926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 16844505096) (lf 15906676909) (lf 15906676909))) (node (node (lf 5033287691) (lf 105564056191040) (lf 1153012775078117412) (lf 5033287691)) (node (lf 31339638579221) (lf 105562780581952) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003799) (lf 810742496161595436) (lf 65426781003799) (lf 65426781003799)) (node (lf 134705544077493) (lf 1130512367651176462) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5570224147) (lf 918841537642201128) (lf 1153052360450097232) (lf 5570224147)) (node (lf 4362575901) (lf 9297933718055750565916) (lf 4362575901) (lf 4362575901)) (node (lf 6375989279) (lf 123156980039726) (lf 6375989279) (lf 6375989279)) (node (lf 3162371) (lf 140748495478820) (lf 3162371) (lf 3162371))) (node (node (lf 99517413531813) (lf 12214362166) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 7895963155152276619294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 8265096213702441074752) (lf 15638241445) (lf 15638241445)) (node (lf 3195187) (lf 1130537660177088582) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597575) (lf 3244399) (lf 1044943972181000200) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 783718703803252776) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028197523471) (lf 7527082322370501181480) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584176538449985582) (lf 129752774836232) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 95117487743115) (lf 1597584) (lf 936839987327336486) (lf 95117487743115)) (node (lf 134153036538020) (lf 117657408553038) (lf 134153036538020) (lf 134153036538020)) (node (lf 1843413) (lf 9371810775139363586092) (lf 1843413) (lf 1843413)) (node (lf 140204310323415) (lf 91269867290644) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 253979) (lf 810742494416699427) (lf 253979) (lf 253979)) (node (lf 16980091037) (lf 810733700068573212) (lf 16980091037) (lf 16980091037)) (node (lf 17248821471) (lf 7822338320538517733428) (lf 17248821471) (lf 17248821471)) (node (lf 3227913) (lf 1130534359494672422) (lf 3227913) (lf 3227913))) (node (node (lf 88859811084653856798556166) (lf 918844288233209928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 8264925058224903012382) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1135017065582280776) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 140751448268880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 7305793435686459179020) (lf 4630683653)) (node (lf 3154436111) (lf 864785696119324716) (lf 3154436111) (lf 3154436111)) (node (lf 15101206673) (lf 109962437656616) (lf 15101206673) (lf 15101206673)) (node (lf 17248919785) (lf 137998104707084) (lf 17248919785) (lf 17248919785))) (node (node (lf 7527046286980976582794) (lf 918841536836894748) (lf 1044949469739221048) (lf 7527046286980976582794)) (node (lf 135252682399910) (lf 6715326497336932417564) (lf 135252682399910) (lf 135252682399910)) (node (lf 2056403) (lf 9298113870836938735660) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 16844783638) (lf 2056427) (lf 2056427))) (node (node (lf 86441664369572064459407374) (lf 13087637548) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 7822284264148849655836) (lf 17114325175) (lf 17114325175)) (node (lf 942147) (lf 105565330604086) (lf 942147) (lf 942147)) (node (lf 3211543) (lf 130852286480440) (lf 3211543) (lf 3211543))) (node (node (lf 8486322021408760414342) (lf 123158389325902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035271) (lf 9297978755151535980574) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 1008922871206674510) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391821) (lf 1108015258624950299) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4765048839) (lf 89620802043934) (lf 9076861011850404134926) (lf 4765048839)) (node (lf 167128854790184) (lf 864790094165835828) (lf 167128854790184) (lf 167128854790184)) (node (lf 1744981) (lf 117659019165736) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 1130534357749841932) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911371) (lf 878307491057238046) (lf 1153049061109858372) (lf 96217938911371)) (node (lf 1548443) (lf 7527028272577902870556) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 7822284274044454305838) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529118) (lf 1130494776941264932) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1843393) (lf 13087653934) (lf 1843393) (lf 1843393)) (node (lf 1728707) (lf 1134992876326469660) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 7527172407557188288576) (lf 1597603) (lf 1597603)) (node (lf 3227941) (lf 1130537660042870852) (lf 3227941) (lf 3227941))) (node (node (lf 31338833158153) (lf 16913031292) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 112160789856286) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 139654889193596) (lf 1941613) (lf 1941613)) (node (lf 3490135) (lf 140754334695542) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3178857) (lf 107756703383560) (lf 286731)) (node (lf 15772016811) (lf 774706006990356510) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 7379472340983537303592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 137999849668616) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624270987) (lf 112159850332195) (lf 7674728330355460833316) (lf 13624270987)) (node (lf 64325255864341) (lf 1144019868133081152) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617996332616565440534) (lf 9371756731943835041836) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1103514964915290292) (lf 1130531059349127182) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509573) (lf 1008913530189774888) (lf 9076870070726705397868) (lf 46731190509573)) (node (lf 8389107765) (lf 7084333436405832597532) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 139649654702126) (lf 14967038111) (lf 14967038111)) (node (lf 3227907) (lf 137999849816102) (lf 3227907) (lf 3227907))) (node (node (lf 125906229469349) (lf 105558351282211) (lf 125906229469349) (lf 125906229469349)) (node (lf 43435608825863) (lf 6641602572536254922782) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443547845) (lf 117660629778496) (lf 16443547845) (lf 16443547845)) (node (lf 3178809) (lf 140750776918086) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1044949469739221000) (lf 1335443)) (node (lf 130303739076749) (lf 900812294115098664) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9297969753449839362088) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 134150821412872) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743109) (lf 139651064135806) (lf 7674728331454972461094) (lf 95117487743109)) (node (lf 34638441930775) (lf 14228258900) (lf 34638441930775) (lf 34638441930775)) (node (lf 778333) (lf 109962706092076) (lf 778333) (lf 778333)) (node (lf 1144050111280365782) (lf 138001863180308) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1269899) (lf 864785697394393132) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 9297969746852769595420) (lf 4362592287) (lf 4362592287)) (node (lf 17248821457) (lf 9371864822732938641460) (lf 17248821457) (lf 17248821457)) (node (lf 3178765) (lf 140748629696550) (lf 3178765) (lf 3178765))) (node (node (lf 96218610196615) (lf 13422362659) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 7084360459103108497438) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1008918473160114252) (lf 15638257863) (lf 15638257863)) (node (lf 3260741) (lf 1071984265065775208) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 1153035863212032012) (lf 13221798021)) (node (lf 96218744414351) (lf 954857688666898476) (lf 96218744414351) (lf 96218744414351)) (node (lf 7718215763) (lf 7822338313941447966760) (lf 7718215763) (lf 7718215763)) (node (lf 1153052362330144976) (lf 1130494775330652172) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 25840603750411) (lf 10469531676) (lf 140753326932024) (lf 25840603750411)) (node (lf 35737953558569) (lf 711654508266242076) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956932425629850) (lf 9371954890327439704108) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347548) (lf 138001997414422) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671595665) (lf 1144021519279570988) (lf 10671595665) (lf 10671595665)) (node (lf 1581121) (lf 9371810766343270563868) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 8265060179407863906358) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 17180876856) (lf 3391773) (lf 3391773))) (node (node (lf 31338833174565) (lf 139651063988302) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012101) (lf 864777995108745246) (lf 15638012101) (lf 15638012101)) (node (lf 15638257865) (lf 1144037459110920270) (lf 15638257865) (lf 15638257865)) (node (lf 3457359) (lf 140753327317100) (lf 3457359) (lf 3457359)))) (node (node (node (lf 108862792384647) (lf 94567664025635) (lf 140751447654420) (lf 108862792384647)) (node (lf 1466419) (lf 12080775220) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 138549740404776) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 140747891376140) (lf 2007157) (lf 2007157))) (node (node (lf 783705509597364358) (lf 1008913529518686238) (lf 1153055658179723332) (lf 783705509597364358)) (node (lf 1564827) (lf 92369446043676) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 7527172397661583638574) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 1130511269615927332) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 352291) (lf 864790095440904244) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 9371900838335818137628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 7822338327135587500096) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 140750642962500) (lf 3211559) (lf 3211559))) (node (node (lf 7046897705) (lf 1144052854756982908) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162573) (lf 1134993975838097438) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429613) (lf 16844546070) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440987) (lf 891790796242665480) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 17180327944) (lf 1106053)) (node (lf 3020251149) (lf 900806796556959774) (lf 3020251149) (lf 3020251149)) (node (lf 44535523106831) (lf 94569274638376) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298226494919463764140) (lf 138001863180296) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42333143932939) (lf 13087408206) (lf 8707800041680603316260) (lf 42333143932939)) (node (lf 93091568025198314593337364) (lf 13422952520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650887) (lf 100067101294636) (lf 16577650887) (lf 16577650887)) (node (lf 65428660084791) (lf 1130534357884059662) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 47830836371475) (lf 1134999476013858856) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559221) (lf 7822203199355556839452) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 864790089736650804) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326211) (lf 1130512369261789222) (lf 3326211) (lf 3326211))) (node (node (lf 125906229436549) (lf 12886237248) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 774706002561171486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 9371954901322555981888) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 1062963871671484496) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3211639) (lf 1108013059601661960) (lf 872488965)) (node (lf 1062944631225090188) (lf 963862688898400296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 7896026211044618059816) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 17181138952) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552868493) (lf 878294296783290396) (lf 1153049059096592422) (lf 112711552868493)) (node (lf 65424633258007) (lf 15033565280) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 8265060173910305767468) (lf 1810643) (lf 1810643)) (node (lf 1144050110474928310) (lf 138004279394324) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10478164980977407000588) (lf 918828887084204067) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 819740899323330588) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 123157382692916) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 108862053597240) (lf 3162383) (lf 3162383))) (node (node (lf 127004935774343) (lf 954875284275494988) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120437257) (lf 8264952079822667284510) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 116561923440716) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 1108013062084804712) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 3441023) (lf 6125057700878335901710) (lf 1543577607)) (node (lf 1071952929991475342) (lf 819750799357165614) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438002440724053245970) (lf 9371864816135868874792) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753462165712) (lf 891797947766325260) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 43433863667727) (lf 1144021518205829148) (lf 8560181070686570725444) (lf 43433863667727)) (node (lf 499739) (lf 86871887822876) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 98967723868206) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 129752774836246) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1843359) (lf 900827139535339566) (lf 1843359) (lf 1843359)) (node (lf 1597507) (lf 918820091125661724) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 12214452278) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 936856485035114564) (lf 3522845) (lf 3522845))) (node (node (lf 2751782921) (lf 14228676692) (lf 2751782921) (lf 2751782921)) (node (lf 5302231115) (lf 105563719991326) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 123159530176596) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162451) (lf 1108016360619688046) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740205152082650513412) (lf 95668451541038) (lf 140751447654422) (lf 9740205152082650513412)) (node (lf 12148170899) (lf 900819990696493110) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 6715398563727063498796) (lf 14295916741) (lf 14295916741)) (node (lf 13724936101522781798452) (lf 738675560569667598) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731956877) (lf 1135014319085289502) (lf 1153049061244076102) (lf 9731956877)) (node (lf 2056371) (lf 6641602571436743295004) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 7822338317239982850094) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099197104318) (lf 936838890701586468) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1400995) (lf 12080930868) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 138548935098396) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 9298077853035035983936) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 1130517868967493702) (lf 3326247) (lf 3326247))) (node (node (lf 11342758052) (lf 774704907478728732) (lf 11342758052) (lf 11342758052)) (node (lf 100344827939109294114947084) (lf 9371900839435329765406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484331) (lf 138005084799003) (lf 16980484331) (lf 16980484331)) (node (lf 3318163) (lf 127550328324104) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1062957271447273480) (lf 1597573)) (node (lf 7315234853) (lf 10604380190) (lf 7315234853) (lf 7315234853)) (node (lf 43435743043599) (lf 7527055300772736909352) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438291503) (lf 114359611817992) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887652997285959254020) (lf 123158389719136) (lf 1153035864822644772) (lf 9887652997285959254020)) (node (lf 1098981675319574692) (lf 954875280852942924) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761493) (lf 7896071249239915102252) (lf 1761493) (lf 1761493)) (node (lf 13798700558169410289718) (lf 140747891392526) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10256777031044682629126) (lf 783720896249823267) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685058205) (lf 6715425576528734748700) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818512) (lf 9371810779537410097204) (lf 193520556818512) (lf 193520556818512)) (node (lf 3514795) (lf 1130531060959739942) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 1135014321366990912) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963880284776317062) (lf 94568603549726) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 918844280381472840) (lf 7986864231) (lf 7986864231)) (node (lf 3375425) (lf 1098992668690514000) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 140753863868424) (lf 1409392645)) (node (lf 1433647) (lf 1144006673993547816) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 7527172394363048755240) (lf 14027432081) (lf 14027432081)) (node (lf 16040960209) (lf 1130481581190922252) (lf 16040960209) (lf 16040960209))) (node (node (lf 112711552966797) (lf 878297595318222876) (lf 1044942872669356088) (lf 112711552966797)) (node (lf 104465887019174) (lf 6198817663272125448220) (lf 104465887019174) (lf 104465887019174)) (node (lf 1827019) (lf 11543363628) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 138005084798996) (lf 1040507) (lf 1040507))) (node (node (lf 1302559) (lf 107213927071788) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 9297978754052024352796) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 9372080995515052818484) (lf 827427) (lf 827427)) (node (lf 3178773) (lf 127553751547960) (lf 3178773) (lf 3178773))) (node (node (lf 127005875298439) (lf 1135019264605519907) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614661) (lf 819741998834958366) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 123158993305676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342663) (lf 1071986464089030764) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 107214463729699) (lf 7305793436785970806798) (lf 2617368583)) (node (lf 4362461229) (lf 95667175931950) (lf 4362461229) (lf 4362461229)) (node (lf 16309215443) (lf 8265096200508301541416) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 1130531059214909452) (lf 7852679251) (lf 7852679251))) (node (node (lf 9961593105864873598982) (lf 783713199668355102) (lf 8560226106682844512324) (lf 9961593105864873598982)) (node (lf 94905178124558540946620442) (lf 6420223628153316507676) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820701) (lf 100067235512366) (lf 6241820701) (lf 6241820701)) (node (lf 9335178535360133824700) (lf 135250333057046) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843357) (lf 107214061289518) (lf 1843357) (lf 1843357)) (node (lf 680003) (lf 9298077833243826683932) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 9371954895824997842998) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 1062957274601717828) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241161) (lf 15033172035) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 109961766567966) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 123159664394326) (lf 16040960235) (lf 16040960235)) (node (lf 3375445) (lf 1130538762775740532) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1006739467) (lf 107214464483380) (lf 747687701855387684) (lf 1006739467)) (node (lf 16308920467) (lf 1135007171320184886) (lf 16308920467) (lf 16308920467)) (node (lf 16443416773) (lf 9297942734051098345516) (lf 16443416773) (lf 16443416773)) (node (lf 134706483601589) (lf 137998239203342) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114358941237388) (lf 878296496611885096) (lf 1153049061915164752) (lf 114358941237388)) (node (lf 9224227824150015983770) (lf 7527046286976412385308) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 11677581358) (lf 6376054863) (lf 6376054863)) (node (lf 17249067233) (lf 1130533259848810532) (lf 17249067233) (lf 17249067233))) (node (node (lf 88253503491431971867082756) (lf 864791194952532022) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 6641584558137745408030) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 1008911876090347584) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 1130533262130511942) (lf 3244337) (lf 3244337))) (node (node (lf 15570641062) (lf 864776900026302492) (lf 15570641062) (lf 15570641062)) (node (lf 130306155323589) (lf 123155906297886) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 137998238859272) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490145) (lf 1044925280483049480) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p36074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa6347846708fe0fa2244c16d0b5206a21f4c373211d01f603e909d00b649e403a872d0f3a1efc1ad8371a49e41d203ec07d0b4249d203ec05b24f201d439587f70f2a1cb43ce882d24ee420483a87bf2132422415482d30e4621043a2872510861c2c3d5835b1dee3bd490883990912121403e8c47079e12a4255908f18c231a41b884d307d212cc3f6884924e31fec28c407d8506422415481ad20d6040c147807d213626bc2c1866309521a3a03ec11d002a04fc03e80d101ea416284cc5b102ea072411f909f24e20d6c1cc84830d661b8437790990c4717643115279807241aa936c16d056206a4936876ca4ef16a40b6805b00f21cac3fb8775034e092493ad0990c82427a939c247034d49c62d08641213149be11f80f4a4db21043918078a4d71ef493381a6a4a7494c3bb478f85620a3c3c7923ea4d3005c013858f08fe0e1a933c7f70ee949863de92610b85499625f8406a4c7157431c52618fee205a92fc5c9072e4784407525d8492069a92dc28f02254966036917ca4af198c2c785688f77493c3dd8120a4ab0ae491f52538f3a20642e25251807600dc82047bba4721eea927c5a509160e62919d23300b6493640b8077058f1fdc39542c5858a0bac163524b8b06175a924c05d00fe00528eac16b23a9491e34482790d1948fe0b6923ea48b1dc439dc8390e75490e0b681db034e49069008076a47f167403181a8a47b0d8c1ce523b82421dcc91cc8290e9148de03583a0854f0634151c2a705c60a8a8b3c06d22cd48d624b839c9a3b48d468e8313190148d61848303060a3232348c4bb096a0d1c37a419982e6012c0cc468d8d22153c34652338b361722918c593034148be04480c0a45b198c345522b86860afa112c79d103106060b58041044a0602914c6632441489e04480c4a44b1b0c36087048d6f198c34746b38d66155c35b5223867e45ea11dc0ef0412022411d52218b661bbc358521f846a08f410480c2a43b0224061521b825e04a4061521988b619b2419c8431065485e04480eca42b05dc1048032a4270e5c3da8078a423016c8f8520f856606a2906c0250ad1482e2d4839786b60e5a904c35b00ce0e62903c27505fd481617382f90465480e0ba85b70ad148060798722a3ff01d43b2c76523fb210c39251fb90261dfe41c877ea3f3171c8fbc1a723eb03cc40751f390821dea8f8c35b072e01d43dac7b510821c8a8d7c023235d47be1dd83af1c3947b610382529d7f3d2c1458ebe908f15a43628669099d1c66423871923d71fec28d51e9860e0d4a8f3c4d70d9d47961ac8370a3c71d8c8f0c8410f69477e25e84cd081147761598c32a3b705ac0c051d78d8a475a8ecc3590ae20ed41b851d78cca133a8eac28b0ae601140c1478f85a61db4420878ea3a71a1436d51d18a1e052a065c511069a1bda063c0c70032032a8e7c127066e035c0a251cd8d0219ec2b451cb862617c436951c98ffe20043d146dd89de1b728e3c6c10db61b7433185890ad11c3600a870d0e1547162f083e4a387022c1fd80c4a383147437591bf90a21fe28dec34b0df146ee2c28380a373165c2e551b78ae606028dac3470de546ce24b83a2a36314540b451af805203b28d6c47708f6133a8d5c27d05fd46a6274840ca34f09d416051a5a3261e4237cc6c30df11e4e4148792a3470d840b9804f006546861e1918ea33f46642e4519d90861d02412c841104920d618b81688e2b1c5441a519b9d2e3a542675199a32620428cbc593009e0e128cac7f70f61464e4218764a3230f1c8c7c5af231902460978090873f0d8c1cf518d86c60e828c5c5b5230316f412a517d86c6460265ec4fd0a0e32f23acd17d0eb1462630c8258a30f1c743ae51858c960d52367c6bd0d9d460e36181c90b6e16ec37c51818b7a0e828bfc175039145f642987f8a2f7081c12c517986c60e928bbd1590a3945d61b185bd074945ce0ba85bd0391116622c8480a2e31eb4399c8390e651d0e3a181128f9b214c3e6516f90521d0a40fc839103d45b63318688a2d71b0436e516990861eaa8b3c5bd038d459600580010aee17d41b8881f10721eb23f1c8530fc510b630c842c8f9f1d3c3fd471d8e3a1f3a3bcc8490ef1458e3fc851ca2b3449c3fd47e790021f9a38dc71b0fc92b6e8ac8bd902ba2b6a8acc15522b145863d887f70ed5457e277840ea2bb0c648a2515b8f1a20fc3a85159829a2d3a379c6c30de5455e2e491558f56210c4085153825604bc076484b8f1a20fc4255151840e0952309c2070c26062c11a514f8a961ac28a6c71f1099452e04985e7228945264288844a28f05dc0bc82fea28b081c11c514385ca09528a0c6c1064a185436f48058d7a201289fd12d06a544f63d0874f90921d3a89dc187063a08ca3c5c8490f1544e61b28367099d44de2268490a26b02f40c9823aa26709d4898c207063a0bfa897c12509ca04e2896d1270f4144ae54980d7142d201627286d08f4b1d8c079c8410ed903c6078802101e51c8639087a48e131c244028548a25306340fe51279092211a892c79f2247214c3ac512190b21d7e400875e90a3214c428511f812608e288ec31d0469446e42888530f3d1d5627c84fd17d91c7e38f8754a233294404e8aa0a22f049426c83070271148609384fd065e050a28fc3df080d12be29084af0a3d44562f282f9099d) (ReplayFast.packedGroup 6 0x426e1b09196a11f13bc8a0507588020e1211ec2f305da0b020d4c59d02da20740d44237846e0b9411e47f389660b7c83a87f28fcb07643f250898b6a463277bc58b1ded42061a19132a0eb20043cd47778f3a1dda835c1ef0b8d41660ec816d237209248fb46ef8b661bba3f2c16d049247e23a5c69f250e1d2a248c4b30fca12427fec1dd00f620768fa85c88f6f1c343db48198b7248d23f7c4730ff61f8642487e08f1f00f403b437386b20dca3b9c16d03511cae0b687af049a49aa377c6ef0d5d1b562c486d4874b00e403b42bd82da4972002cffd000a0e941d382bd0ee607c4844872b092e427483a82b518764964162472b9ffa00141d283b9211e0e9c15e877303e241ac844836320ea1cac1d185b90b7a427416282b518751cae002806d24d242043c7909a874b3ff43b982bd20d600140f891c120ea00e400281f100ae01dc396879d10320e9484e881d188d0e9601c800503e2015c03b83630b721cac840806d07491f963f2883f0fdd207600281f110391cae002859d0e561fdc3ba917520b147062518c46a2eb01ac8bc509f8ae242462cb85c6a0b349cc82c42bda1223ff400283b303e20af4396879d103200142cd85ca857b016c00283b303e20af284ac06d22e9207600283c1211e15c41d385990b8d089639682250b8d1dce00285c104011db6112872c800b3ff440e81d7000a41d23a4d20100e10016002881d0572470484e43a180e2088c1cec72b04ce1fdc3c040a18b5e01f61b183a0800b028440e805902da41d484f806b20b2091c0d2876d0ee6210441487230e9201f440e8059212a02842d78363074e01c4002812109060e728e0d095014216bc1b191c100f9207684a80a10b5e0d8c03e83a7103a420291dc00d01b50e861d383a0a3830e9c91a509f814201f41d3918f2129207603683a08f5713ec8e040118b3e0042050c0a11ff90e1e2ec86248393210c40e40a1a11242440e48053070e01a483a87ab0142427284bc57b08e219e239bc8410e6d209e41c8826a083088c2bb83f12519201e02d8103100d22668f9826690fb03d411f8266900f0ae4245923b09111d060b6929083930724848470b8eee1e7441643e984460fc405141c983923ff41c3d0812112019c03e83a7212a0eb40fb908f0b0a175c2d6909d0f5641d20e4c1c900b63ff20e4d08920ea201c83a81c91ffa028682c90950b6205d4844835b00fa0e9c1d6927903da423c03883610b0a1c94421870b0e621d041f48387237601341f3906b208203fc081807f2492028c05088990446044484b887d0bf2495c151479790a61e5c16f41c9a11241d40e48807a13a1eac7fe40118bb21a7c41b883d10861e74403874b0a92004409047ab856a122c93c81ed20d6040c09080710e8b1d244148728839341d484a85b102ea422403e83a71ffa0eb493c81ed211e0d842c285d700e21c94395872310861fdc42087410f021d141f483870032013482087ab0552072411f909f252e099a3d5d07520d6040c84490950b6201f41d38121023a120c09f84ad0f56426c1518165051e29940d680ea87d3119c23f906b2136040c92d407da12a01f41f4806b20b23ff4036908100a6075c03c872b0fee1dd493985a324e90fa603e83e9212949ce0b681d724e51eee33186ae8f5f168421383968e87035c90843e99ffa424483a83e92112014c93c83cf094612a4847929924f242241ad80530b6241ac0818743213a122c15a87ba8e8741ac844929b0f561ebc84d8829051e11c43a1529ba0d61eac84d857b08e20dca3d5c5830cc61a3c34486b504ea0c8414e43e99ffa422484883e90f554a6684081db24ef01dc90084e68f57014c83a9299210216c41ad9279249601cc84d872510861eac2eb856b0b0a423c93b8372a533076c2d4926c89cf0ac424443e980a641d41ad81cb1ffa49e403b872d0f3a1efc927909d0e4621043a2872b0fee1dd439288430e821c2c3d59089004a009c835810307d2044c23384e707320e5408f85450b52005484080d100d24162273c1cb00a6120c256815702ca285c08d8a77091206cc84043e98b5a49e41ad8283051e426c2c1866307d21a2c2b485f709cd01f603e8ffca2cf05d48b352978446425a94ac361070d4a4e06d873b0f714a460d3826b23e747cc3b6528f90821d1277bc361009a3bda03dc16d00f54a362ec85f4a517040c09052898ab2156c019526786b60ae4927848924ce1ef2940c05b00ed49ee3d588430e4a01da8d9c3630b0201341e18ef7880a0e121b8c3630b5a0f248d942bda4f201da03ed09500fa4a041b842bb85760af417f4371a13e425c2bb908f06c20dc42d78ef686e314f4848805b09ce16b484e927900ea1cb43ce87bf06e1139e84b8577211e15d484d856b0a7a14dc02d836124f20f3c23f8075070e46ec396801d009a1e743df8399090612b4273840d07be495c93d407da50201f2943c79d10791ec642188070a91071e0ba81c68e2b1c543d852858e4a01ca941c5af078616142eb528183da4222907c16d00b201ee2d3920e80f301e4000807aa4ff0924312527d86b200f41b9407da12a427c03e527b86e242721f4c66307d149de238906a8dab198c36a8688a13f191c84f407da12a1e5403e51fd8e9e1d6a84cc20f05fd3bde1e183a09deb47f43d547958b5e0d8c1e483a080fb425c84a807d2121)) (q (ReplayFast.packedGroup 6 0xaf6006806b0142443c96b903b20e200e4038872301e609ac85c872523260034970910300d63f347e482bd21d24b8c82883512146012c14243518afe4b3c86642bd80d64682142c1f5257509ae2d182bc801b419c00690cc844f0484241917881bb1c8c038400da0760034042c03920e1003697490512076443c02a92d725fa1c8c8f08085001a43e2042d2bd0f5d003e14692f2801b443c7e58fc725ae092c81d92e900aa4bf43928723104a1c9c3bf83c70e6e037406d800f001a02148c9826704d6189c18283510a121ba442a88590ef21e1c3af8227050a050c0c182ab0a7609ca313c6270a8218a21e3d10f08364bec1e39102a5d340ec887824b00aa4b5c01b807f25fa1c8c39b80db0836109c97d92e922054bf6038903aa5f740ec02a92d7221e109c87c918f00da01c485c87230b4603cc40052f9858e01c297bc3e725eb15fc8f252e18b5e4b82979c57d030548de2bf9236a5e3168401b92ef882a4842976c3df0bc94bae13a82c2a34b469416952e9878e43e23b4c76902254af681d92bd075a013487452e7879e175a972c0752402069a971d03b25b61e5487c52e1878e471296fc3c307094b762de81c4a5b7168402d8037082a4b663da8396a57b40ec1d383b1075a4af296ac05525a94b5e86681ed20754b563d787b58f6a01ca969c3af0b8d455e8ab91e4a5a3010410e91daa59f011c1458182a59b018c1588772a59716440cf52c984ea0d0c16151fb84ce47ec2e652c78a964632962c54b03394b0e18e9144a58302dc20552bf8b0e067295ed10321d2161440452bb8b62161c95cc1c7038a067c840819ca56f164c0cf52b585da08e2959c59303391da68b78768a3eb16748fa44118b3a077c0d3440b881612e420850838b52019c124841521054ac63068652a55f09442db917ea0b3094482c5233a466474a956c34505854aae231866b02114aa6081811ca54f1fe428d52a5867a0d52951c04307da48d2950c51b0f8a1fea91ac4390fa61f448b491e124694a4e03087af04964a4a40ac27505391fae2dd81c48d3f1a7c3f58814a53f09f48dd40df841e15a206ec0df00120372930d261072d4a761258624a537092c52f44e783aa139a8b8c57700fe010c11180a322e2479294cc3eb23b14a5e2b685c2a52316d48bc518380be460a8fad1f524154a1e33186eea4f3177c3ff52758ade17228e9c04323a549ce2bd8372a4db15c43f2526b848e069a387c70f01b5499e2c28384a0eb41d484581d920fd497629b91e48e1f1cec387525b898a10222e6c5cd0a6e172a3dbc7b7072d28e651984351471495e35a86af068a493e288814aa49304f40b4524587c20242921cef11de6133a91bc3ed23c948d68f28537072d48ce8aa91f8a3eb47d48fc5231a3f215c4023881122d20dca90cc59b072d482e02f82470b3a069a8fcc5710b8d47de2da83a2a3ab085c1438786a3a70fb48ec5083a106465a8e8c56f0b99472e2c58384a36f0d0c1605183a39e16a41239082a22b036c92281a6a1071efc3bb81a6a0eb07bc0ea9082a0b316dc0e24ffda2de0052429c5bd07452126067870c9087136428d484180b2490a41fc3b3246520ee0ed926c8fcb16743f248398ada41aa417c59d20b120a62ce8ffc8e571684395480d82ea460a405c6c7222920261b090749003016493947ff86c2495a3fbc06724cd1fd61ad924e89cf019c27347f182d646da3f6c6bd23951e9e36091d28273049409c4145824e05120c2c16b030905fe0b5817e830705ac0c1413b824a04ea09bc125026d0db61ac836c86df0d641b7437586b20dd20a3c127028d050e0938142835705b40d541a582da06921ccc35b0731069e0b681a68ddb1afc37646e98d7e1ba2373c6bf0dcd1b4635e86d0872b0d6c1ca46d38d7a1b4a375c6bf0dd51d863d387608eaf1e9c3ab47cb90021ffa3cec8010f951c5e3ce87168f071e743c1473d8f3a1cf2396c79d0e591c4e3fb87128f7b1fdc3de47358fee1cd23e4c82f0f911f0641787c08f1b20fc3c647c590921f123c3c8490f0d1f1e42487c68faf214c3eb479990521e62388c8290e211fae414883a87bb20e41ee47d590721f523e1c8430f8509ce42182728e63210c398479b90821e6a3c4c8410f111e1642087848e0f21043834549901a15223eec80b0a911f6e404854889671fd425947d98fe212ca3ebc7eb09651f163f684b288af1f7422b47c38fb2115a3cdc7d708ad1e663ed845687bb1f141ee47898f860f7216fc79b05bd1e1e3cc82de84e71e1c13947858f0a09ca388c78904e5005638880148e1f1c3c00a47078e0e0052389c71300291c5e38b8014a39f16a40338417072d1ebe03087ae8913019c24451c586c648da8e0c173246146ee3629218830315e40c0519780ce482a8bac12b23a145ce1b291c48dbb1b0436e51418a0e473a0f4c1e923a944ce1b091ba821304b4084466d8d8a19b2109c17704251bc636186f08deb1b0c37a46f78d861bda0e2c1750389070e0ba81c287cb0d941f2413d825204f20d0c1730341067e0b9819e833705cc0cd419d82e606720e0c17503810e0e1b0838287130d841c445e58d8e179236dc6c10db51b6636086d88daf1b0436b43a386c60e8a140c179050111961b38464829704ac0a546df8d821b7a402c31510090e161b0838487030d841c040cb8d86032a84ec06d22e5) (q (ReplayFast.packedGroup 6 0x16340cd5349833616442c686dea68f0c9c8b5534589c21fb2425c67510950fde1eb83f6a68706e491553418e261f7299fc6a30d524cf630385fb0ad14cee19886e8a6730c3c33a86d0a66f061c13b829c814f02bc0535335840e0d2c12c5333830e0a72053c0a700654cc613a82a0a65f12fc206532d8b164a52995c69305891e763ce83f290970c3c42586d0a65316dc0e153278c660d2c12a806904b14c9642886ea88bb11740845323862a1394990c5e70da54c7e0c3829ea63b19bc150531b87ae10aa98cc06900654c5e305916aa62b1f2c28b53138c1a4c4605b8238a30f461c215530f86761ba4986d12102894c1e2dc923ca5af024c2f38238a34b1884375484b90960a5a885c2f3046943e619f825888f311e426747c98d361ba23a9c7c90ea51f9e3f388588f3b1e7442650a38d260b0a83dc1ad04a541c62c3819aa0a315fc968503b83c24b422e5c00f051a46921a8c05500e1021698392ce801b428c006407d8b52069a006d03b06a2021487c910b001a16d4828806b00fa40ec838803925ae0b1c40b907a810b40ec04285caa61701a495745cba076442c1d992d7058e205c885903b0766166c2e552d7a5ae01dc81d5309807647fc9715307a19a1daa982c06b21114c0e2519178a5cf161c973527388e249ca41fc03d107d1f668b4805902da00f42b8870d06e647941ed84db08561c743ec53018b260f2c314505980d2416297fc0d925fb045438652fb8e5a01e2954c225221d42e6025819c90931c8c94780f30e4a05b496682b10206150c0d288492551419e145817ea0a341c4851905122153f362c98fcca0a3414485c903b03be00e483380550e92482a851d0a300194ba60f1857d052201c43b28182a20707d40cf507ba07607c42e64383809a0e0a828d03b20a2072c88192e921f20ecc83d52e9801a16dc036807d039641ee97781cb20f54b8e2b992d0a2e7164c02783888117022c8b95113878a4632881d10300194146833800d20a2440e88590a38c82444a828d03b001a16dc02a81f125d24144851803b257643e48c683a721d34bbc03a5051801a40ec0f892e30096013c82890e9077201e4392911322d219148e99102a5c700342db81c5047e40ec0f892e321f246341d392f380f24bbe16388170b994ba681d8055001a01b487c83b30b3601e439191e1072e105c881864522254b8e0f883b30b3601e439382c70efe205c13385c7042a15ac0ce52bd8efe099a95dc59b076600ec2b98fcaa4bf15742a6868ea22315cc2cb919f25a1443e01b805500e9040602c826a801b444416388170202443c006910b0b2e172e96b85caa223040496b907b80f240ea7e6c04f25293f1e01b85971f951da603b872523264b42080c00d221641ec08090a30ae63f1a080d03b20f6015c0809051074e003488583bb22060ecc87c83b921d200dc96b8fcd1f92426c1fc83fd0a7201c41cf872301e61da27e3c10120a240ec01b92d700ae01c481d800d22160ee487483b321f20eec88183a70202414401b92d71f9a3f243928723232603cc0c187691f8e444429c83f9231a152c2aa838500320f92888c3fd08f60e042c79071052244423b4c00d2216443c81d806d00d61da27e3d03b001a442c1d990f9074e0e7a3b4d0b9257a419a29cc4950926133a080c00d22164b5c81d8101074e0eec1d983b9220643e4874804d0802497c84d83830ad6163c8518467222200ec838907b0522040c1e3c7690305040681d8351001a442c08090a30ae64aec887859725ae3f2c81d411f87ce4792080d2bb25ae40ec080906700aa01dc0809067078e43e4887800d2216165c96b8723058e209440b91f90b8e43a429c856b253a497c20d91028203012c0b992bb078e43e41b1800d22164b5c81d808900d600cc08080f7242e04fc97180770e4603cc9478fc70906047c83d52e386a240ea7e3c06b207603bc8bc823f0b7a3f1a95ec24d08214aee1e390f9001a40ec01d803d214643a42c9865324bf0efc31451f18b8e468640b90cd858e01e21e3d10f001a442c2cb92d720760f1c866808524214336213841520ce03e488150838ae23f2e92685c69f8f104485c47798ae2189a1e3d03b010a0f1c8748fc70ef2440a7e3d03b00b6443c006910b0b2e4b5c20a91f08ef30f2c29884010891108e2cb841524bd0f1e81d805b25ae49ec006910b0ae240ec02d8093221e165c96b8fc71f9601dc39191e1072e0e6420e8423082a189a15ec585079a18a2006c00d25ae443c81d8fcd1f920af487c805b078e4af41d6905121d200dc83887790e4a1c8c8c980f304d642e403491a1214608740bf828b21991de681d9051006e01c21e3d10f057a43e42d0903b00b64b5c1e390e90b0a1de485c82492106069c8818775079a0b1c3148075006e41423bcc3c721d2443c15e90f90b4240ec02d800d25ae3f347e480692342428c3bc803b25de440a8d0c04f05091de62c283cd0c52414481d90a3007601d43929193043a05fc866828b20e118a60268808878f443c15e90f90b4240ec02d800d25ae3f1c7e5803d242201d420e8423082a1c94391910322d2464c07991e1251e09ac1cc90b9078e428c2bf92d10c4f0dcc8f284db089a0fdc3e487d8878f01a42d8903b00b63f347e4828503ea00640e39071055241ec081811d027e03ec07642bda0760af41a8c05720f5) (ReplayFast.packedGroup 6 0x3d6c2cb8957234220e24abc2ef05ea0e9c1d98f53213a214c49ac49705852496111812907e215dc8208c7915fe32144108249232a47941ba81111d4e38040fa83b91d6922fe0e5812f025a468c01a8e551bf215dc41f8e4d03ea4e6c72e483f825e04ac12485a300b2069c3ba82c701ea15861a88e3c83230b9c17c8239099a04b417784bd025e064449a817302f6468c2b08033081e0d8c49288bf044620fc7328e551cae39349d08255049239742ea8df9075a255a45fc363097a133420782f902520bbc7308fbf1ebe3df49d182551e4209244ae809d117d4e8e2d08043039607d47138fab075a016c841492585ce0be411c8935025e04b40b98033097a13348d1840f03220bbc49c93a31cc23efc7af83ed10e63e5c9d8892501f609629d8c24b01f63a429d1c2e705f208e425e84cd025e04b449a91a3081e05cc019817b03220bbc41f8255276124d60c882e705f208e409682ef025e24d49cf8939277a096412a817500660d849d193ad01f621ca9d1ce611dfa4e8c0f18e26a77b4e7c096812f124a4ef49d88fbf1dfa09247908175006615640e281cb27454ec6492812f025603d4096812f277205d4019836127614ef6492812f025639949ddc24b01ea38f29cfd3bb273e398249ac19105ce0be411c84cd025a0bbc25e812f081e0d84019817504aa24f49dc8925277624d473053bb843a088c77e53b9a772092c1238f24a773133426184bd099239e44b5c249233524f6097812b01e924d67268e3d1c92091c10f89248ac304b4097893c8323158417382f9047224d4266812d097a04bc0c8821f044639240b991a30066103c72a83630aa2395c0ce81cb12d64eb472d83a9134e4ede2ea83d292d7088c1b18e57025e04b410f8e492346395425e84cd081e393417c82ef276e094c71e896b048e17c44ae53b780ce16a46fc803d075a4ed24b5ce4d05f20b9c17784bd04a638f4123864522d625aa9dac12f025603d411f92e4927b06740b985510065064617382f9047224d42b08191097a1334207893d22a624e407d93aca7670cbc1a94939825a04bc49c893b00654eb69d683ef07d639529d6ce5b07e23d5a49ec2f9025a0bbc097812b04a624949d88033127a236c9d68938a76304ac49f893b11ba4eb606b8e8107e238f20c8c2e705f208e449a812d025e0d848d18033275a4ebc0c888fca75f4ebc0e681e31c194ebe77281d71c114eb617382f9047204bc09683610066154c49a84cd097a0e1420693af275a07940e686431e394ebe097812d23463b949d5812f025a0d8401991a305de4e3c73b824712494eb6097812d06c200cc47e91a30c8607ea9d5c0fb22a5158617382f9047224d4266812d097a04bc7308f21275a00cc0b985530ab63bf410e81cd11fa4ebc7af93b11efa06441c2840d27561dbc8c992e3274d06462b0855b0aca04b40978190a76346341e181faa75f0b9c17c82391e4205cc77e81cd1cc2087447e84cd097a0da4828840f0ec624e407983ed1f2e4eac7be919103f54eae097812b0b52019c9d553ad85ce0be411c89351e423984097812b06c20d8c7af8f7d008616a403393af1dfa08742bf81cd23b64eb43b153af9e420d8c7be80670b520d847af80430aa204bc095819d0396389c1d680750e464eb607993aba4d6467e0d3926f1d2124d6266812d097a04bc0ba803306c20d8c2a8840f126a39847af8f7d0086467c77e819d039607d47138fab0772016c9d4c59b2105467e1b08f5f0086087449d83ed1f2e467c9d3c6431f554e8e1b08f5f0afe010c1b18f7d1c4e0eb49d1519f86c63df41b08f5f075607943f8876b058e4a047134935897a13341b0840f06c620fc10f8579127624d472a8e5700924e9c72e859b075607948cf87f0a74f12f42668361081e087c49d89351caa0fac9d2c6431cb524d61b083f107de24d47ab53a380b61da249ac3610c8a3dba41fc55106c60d8441f822312760fc41f78f571dda3d4c439819d03ea38547ad83b3088a24d241fce551cae39242bb819d039607d46fc883f1cb94e867328e610ada0b9c17c8239025a0bbc0978e4d04aa0924492821f1c9205cc8d180331caa0d8c72b806707561f92492c12d025e24944908032a73f087c724539da73607c46fc539b8b2e47c6097812d234639546fc83b923e11e9e27583210f4d4e6604e813aa72f06b40ff41918baa07ec0b98033032215a2302c5f90c0a15a21fbc43309aa027409d875307ed4e5626b913f0da54e4e0d885bea7231b1c2f084cea71f05dc0ba8252a71b13ec35f812509b21f129c5c20d04b10fde26a83f6a713180c2fb8568a70f19f43418568a70b46fc28d53838aae152c34753818c12103a9bfc1ad245607fc179864104a94df63e7851aa6f71f3c28e53798b1e4a5405dc0bb02794dde0a293758eb2146a5ecc4fb09fa2f629b9d0df205e0eb4878537187520edc808536f876e0ed481c536da1ca408c1dd90e6a6d706b412b534789e64d1a9b4c06b093145de0d781f684b706cc0fb425784b60bb412b47ed89aa45dc3f653678c12101a9b2c44d0fad4d8e0d682c48dff1bfc9adc63326b54d8635582c2a6bf06b49aec23d04a94d6e1a586f6a6b316440ce53578b76070a9aac46102114d4e18d916aa69b142419d869b26994d4619d85090dd54d3e2c6819ca69b046c3769121028d46260669188a697)))) (q (q (ReplayFast.packedGroup 6 0x3922494c05b025e04ac07a82511c9a075c2d493b48e6b09b40c8803505ce0be411c8735125232f402d8df11f963a3449e823f04a23c740eb85a9034e4ed43b783ad23263d6c0c0804f1df13f2e02d856d03e20ecc2cd8fca9be3016c01a8df122e23d6c0278ef903c6060497c876aa2e30eb432d4df18ada07c41d9859b255132f601a8cbd04463de40f88df10e4a1df4133823f127a0d447424df18ada133409684c3097a132409791692326060492191a31ea60fc41dc91e4997b133425e85b5231a0e9c1df840f197a4eac1118e8107e211145254cbd8cb63d6c0f88cbba5de443a494c7350446064401a892907de4eb47c9804f03e2001497187670ed61dfc1638267047e24f41a88e889253133425e840d0e6a088c13682e705f208e4525892901fd32e602c859d276924a6066822302562e540948aff025e19642998cb7197a03d426c93770c660cec65d4783874e0eec9828f788e6b09b40c880350e6a15e40f192d10ed60b1c65c892903c615e4968876b058e1d9c3998223006a37c41d380710012015405183ef0f0537c60f1857925a21dac16387670e66088c3b4910f0012028c1f793ad1d123dd41e193049973190c136492980b601c241fc0a3001201c23c1ce89260a3dd239ac26d04460b9c17c8239099a04b425e812f0e6a468c20787831971208e0948aff022220862548cb4901749ec8f247838c864eb239ac6411e0d196e1f8917087430e9c2eb426d874220fc0f68e511e8e12f426681910986132440582f905de09b412a83a1107e078c0f881ed1252103c12c8035003a007c17382390446196c8f8873507e24eb49708f528e6b16c4799822302562e540948aff024615dc820882110461cd48ca878306ea479429a83a7231a37c28f8cf5b07e2292c07d86528cb7196c7ad857720820fc41d69165904246548f2465b8b420d6c11185d90b623ba479985870aee41041f88569103624dc32d87089253013c774483f8742064441f836907d20784708483f9bf2088c6f582e705f208e40c882ef04da09647158035099a048c09484bd0256103c70a857720820fc4410882315fe2e5439a91950f060dd429ac4df019a08fc05182691966020c19783070a0e05143ad874f0f8a11ac09c43a184da08fc0c883a11c5614d46fc4561a3261df229ac22304ce1df40e49193208206041f4ce15009e38221d0c2f905de09b412a8259047e064401a83a1273e14d42bc91db257a1d9a1d0c2f905de09b412a825903220b9c11c84cd025a12f409791a3081e04bc09691a3047e00d41f4856112520e8441f495784ce4be43c0483f9caa0eb441f4929825e04b48d180750e4a1c9c8b4877f04ce088c72a8e410aee49cc8f28e69275a4e7472e81f50b62187e1e8924a8ac308fc7328f6304460fc460881f51f5e0ee48fd43e9825e04b48d180090ac201e439287310c3e39941f48f628c3f015c2ec8e451d92088c1f891648ac3016c1d3883f0c3e15847c0483f874e158472b461f8446099c3be81c920823d4c2b0c5bd238914d601a84cd098612f4264939f0c3e099c3c082c700f201c41d3805b125109b641f826d0a6a382417382f9047206444ab939f025e04ac8f887270efe3f1c2b053a189fa4dda8f8c03500e2015c7614929a38a490a30fc5950b7a16c47788ef900b615b41d98fca8ac303d473b45359c12072c9d781f1038a16c477c426d907e09b40e593af03c607940e285b11c4509b62bc856105ce0be411c8191107e255c2ec939f025e04ac0c08767103e1dfc2fa8fc707de09b470f80eb1bf909b62b082e705f208e40c8883f12ae17649cf857903021d9c40f85f507de1dfc7e3876b04ce09b4124861f058e04bc095853501ea3a2229ac12f025603d41a78191006a04a4095892902d214d474f4929888a01c402d917d1d09187e097812b1cf23c64075c0fb01d5158617382f90472064441f8957273e12f426184cd0992202c01a8e491bf215e40f191db0ec603cc8f88561020239322b0c5d91c9215e401a81e323b61d9c40f85f5232620443b582c70ec64a3c0b5801d003e4e8472e85b122fe187c72a93ad06b21584384865b0ba615a22b0c5a11cae4b842b0461f9ca239240b5801d003e0b9c17a85851c820a742b4828b0cb624a463a87090b3e187c73686a3191d4e862cb85c7074e0ecc72b8853213a3904722848305524e6e02b928aa3e30b9c17c8239025e04ac9dd8c089f8f092c1334957a73e3c047158fc71cca00d40f18a2503021d9c3b58733058e255c07d83511d29255e73284cd097a255a7e3ce65006a072c0c0876b058e31e47154957881a3e6c1f7895698f3072c26684c3097a1324097812b06a224924abc4cd098612f4264812f025631e45ca80a3019e249607a919a907f0b9c17c8239099a04b425e812f2346103c41f8f631cca0fc41118cb8917f16c40e2483f897a1334097812d2346103c0c8803505ce0be411c88bf124a39546fc8577107e39340e285950b6239740f891f0907f075c41f4925825e04ac111892507e231e44ab80f52771255e63c84c305de07142dd86f9197618846594925844638544928f11038a16f42d88f531eb6016c1d9856d03e23f1a492c24903ae302245fc12f025a468c01a81cb031a22fc11189251c2a255c78891f38492168c02c826723e6069a4abc1cb025e04b48d181f51e66) (ReplayFast.packedGroup 6 0x3b4a968c1cb03ae4b7478e40eb813e4e7465c82f905de3de496880eaa51307b479f40eb813e4e747118cb91f5e3974097812b25123d6c1d68cbd01d63a32944ce5d014204b4097858b23460ffc9d183cb25114e8e75a8ef900b600dc9748fb2a73b192405052fb9c9a3c9478a8cbd1cf14b8e01b803d1ca94b469d58258a4a33c047788fd38b424842751c43d22a533563d281a6997318fc0504c79807600dc7244b9583c641424acc3a7075a42247bc473381e62004746409f8142027c31f873290430e9c844876b07720ecc968476b9c320eac70a47338142027c2ef8821074e0be409682e705ea1324097895b06c2162c8d182330ed637e47048e1f043a01040f292e3075e1d9c70c87330b6a4c148fb8dfd01fe125c136887107ce15a41c086170cf619b23b5c12f025a20844ad91a3013e0e9c0f883bb0766396c92880051eea4b8c982876b1d120b1c1a8409f904204b4097809f12b2468c4adc95b07720eec7ab495b9c3e0ed470a4959813e20842e089591bf238ac7048e1f043a079497183af0ece38643bf8267047e092470685bd040207124acc1f10776396c928800525c61dac163891f8a6a3b4204fc821074e028417c82e725f608cc65c83b90766027c7248e551cae00ec2c583ff07024604720847f1c7a39a402a92e8813f07c417c82e705de0bd401b93032302096404f8f011ec60874971858b07fe0e043b58ebd08fe0b1c7e982a518f215861488c0a813f46040f8809f1dda1584740409fa30207c417382f50b160ffc1c0847f054a027c7518e730ac3087497185611f8d027e17c82ef2302096401b81f10b8204a404f821d1cee01fc02a824b1246027466a891f25f1248e95d8ade923f0274085895912b61c3204fc03703e24e743989193172a39dc03f80550496027c48f892318ea042c386539d806e1c943be85351f8e39d2981c1f1099a130c25e84c924863e042b992e30b2e464c40885c4997332e405052fb9042028465c812f025a468c05083b90c963dba8c0c2f905de04bc09580f52302471297cc72500e14bbe84f87af1d014b469548f52a57745f40fd528988fe0e028fdc23f1279466602b8ecc90434664410519f8aba185a8ccc1f125e5420e01e9082a223392472b8f2b80b64aea410c0a1104232e63258e3690433cac65c8e2b0b2e208470a8df91c3e48cc0ec8e0d207716f4981918c9e5732e471588211bf217040508e19197a37f4795864b05ce04a4177812b01f614c47c2c35502d13cae70c8e2b1c2a37e426684bd1c3e10241e983ed082a367a65ec07f084e4a4a65cc79301412e560f292e2904337e4050812d025e208249bc379006520868d18e0903ca444471587938c7a38da3c4c7890b6e16cc79547899fae16ec792473580b60e62394c5df2405187e7c48f8d0daa3e120c8c58b0321176e0c9823287d3162c1e5819187fe0e120c0c12d025e4a22080c5b10bad02860c08e2703020b9c17c823903220fa47af8e61006a02847d581f10772176c30f8f7d0e6a3efc84f8729101e16f407981011e411cd649e825119723c82394c59724663e5c1e291c48c3f0ee40f8812f0256016c2cd8075058e03d49da88171e42427c1288fbe8bb7060417382f9047206441f48f5f006a39840508fab077207c42b88e91221e1c9439182c722d203cc40b91d324163e5c79085c70b32166c7e48f7d092e0f1442940a18142066e0f68f4281433d7c0508efd0b0e176c391872901e61e4c30f87351efa1e2479081f50b62066c0e382831e860aa41694789825e04ac2d48801233d1cd62c385af07920dc42eb800d03ea3c8403d8f428c3f015c76b40a183c641443b582c70c3e3eac0508f7d00b60eb403a461f83c641443b582c70772443c03a91111d2201647df893d04a23c82050c1e320a21dac8ca82c70142443c91b8e9125c23e5a1f4c035009e4e7c77e8e271d72078c1f485db9dae14d602b807087d3078c392919320ce3d0a1bac2e702520bd457f8cb502220a74642426d80fe028a0c0c2e705f208e40c8826d0c3e37e41118035099a12f41ba840d1c3e0fbc52580ff0a6a0fa470a818119524c1470c83af1c460f3e3208e36830315e41e783c11c4638640f2859b25a646640c0453584460fbc0958b9502522bfc6f58123025e15dc2ed83a723ca1eb4399877f01ea14d441045db99524c141d48e1886eb187c17382f9047206441368deb1bf2088c01a84cd024604a425e812b085e1cd41b483590aee0fc4207893715fe2e5429893ab196e37f427e84d90a3201fc32d87f901460e9c397873321121eb470c837520761c1c22887d70bb6107c3c44735832209b430f8df9006a0fa470a816b197a0f2c8448e1906b640ec9d58dfd00fe1cd281dc0651c0937c60f286431c4532f62bc903b1c211cd670087630e0e040c702461f84da064401a87350c3e395c2da8df11cba15b40f891fb197a1dac8c682c7074e01e28fdc1f1006a04b409791a323f64aa62da9112a3f739541dc8e5b253247c697d87b29be309b439a86411cdd187e39a826d032200d46f88e3d1f9639742d591710c3e0ec49d2461f806a3f2c72e805b00ea1c943919169232603cc8f8861f03ea39342d4926aa3e339242bc8cbc8c3f00d4096812f23463954720857723ca49cc9d6861f1cd145c60f68e509be300d49d58e5b076224a265ed39f23b6)) (q (ReplayFast.packedGroup 6 0x4741bc8227086203ac04f808101060284266812d098612f4264812f234618ec136837b24863e040f1821d055e43343c0437b899a130c25e84c9025e04ac02d8415082e3c048cd81e3043a03d403a823f073909b61368e5686f304b40978c7923464b8a113c11d0102089c72b83b101d6028404f808306f2168495d437980b64b62113c09f01d6020404180a507da0de408e8f530762028431d822686f303ac04f80810106028417c812d05ce04bc8d182330c8e04bc09691a3197e087478340098752010c21c92a30fa6002439880a2814b029408ec081013e03ac9d18082814b028404f80eb0102020c266812d098612f4264812f014a0ec41db8e571ea6468c92181e3043a047415783758c763e02157c12f02563f1c133926f1d09047601b877d0f021cc4163883e814b03ac050809f0102020c096812f014a395c02d811d03c639248d192e31caa18ec91a826d882a399208ec05b025a04bc08e8e4923464b8c72a80750e4a1c9c8b487d523ca0abc29b8e65242205fe20b89291c79047602d80a1007601d439387d5055e4aea052c09f01d6020404180a1006e04740f18b95014a3d4c31d92f11ec5029607580a5023a078c17382f902f608cc1368081025205fc57f8a4b127232a407f837b196a0dd42098eb082ff0d8417382f902f608cc075809f0102020c096812f02fe00cc2ea893282ff0b9c17c817b0466078c01b80eb010204a41bc837f14922bf465680ff08263ac408880790eca05fa209c1e3006e04bc095805b25e21da403a85370e4a464c0bf80f5276a04447538ebd035a4aba136c12d025e23f460888ff181e24dc8ef411d81d6027c04080830142133426184bd09920474921826d03da3ba2136d2f104d10476052803701d6028404f80810106133409684bd025e468c204811d0832072c0fa8f1500b201d439287230e6203cc136826b08251066097812d02e604a41108c11187e2b9c483803303263ac461381110952313a110c1ed1e6d047601b805b0f6a016c26680eb097a04bc09691a30812029401b809f0102020c050811d03da01d497887250e4e1cc43bf826d0442104e0fa84128443133407584bd081204bc0958a3110fa03fa08ec037023a0882209c63b099a0be426182ef097a1324097812b04aa2492113d2db1ec5088602d812f025a468c01b8f330442075c786822725090abe20a8438844f45a439891e504da14dc73e839720b210547a34221825e04b48d18f3302e604a403a8c1115ce241c392803322d2064c1b78ea90222309a08ec05b039607d478691cf0b524ed473e40a581d6028404f80810106029439387d5023a18ec7a38439082a3cda08ec0a50e4603cc392821d006e03ac050809f0102020c0f68221044e4bc408e82698c763c0208ed2f106b645a401b84cd025a04a426184bd099204bc8d184090c763d8c8f285370a7e484420b919b1d7a4ed479281f50239089e8b4821d099a04b409484bd025e3bc48d184091ea618ec1ac91e51f0214fc1358f1503ea3ac408ecae7012a0472110c0810441029604080a50443016c8cc40a5806e01ca041c4cd025a04a425e812f1cba388c7c98f79006e0ec41ad805b0106029410e8ef9234610241e98f5b16a2269404a8eb5250a04768b4870d021a0dba052ce5d1c463e4c7bc808300b60ec401b84cd025a04a425e812f014a3be40b991a308120f4c7ad8b511952269c01981931d6a348408880731dea0dba052c08300b60ec401b812f0256078c97880750ed23ebc39285370e6209b474693b501ea094478e408380b60ec401b812d025e04ac1f68f5b23463be40f1821d00ea1da439385370efe484420b887d1d19020604f87830f2a388c0408e5d025e04b48d18ef9043a078c1b1817500663ad401a8ed30a6a1c948c990671e7d020604f80eb0f2a3e4c9d58faf1c4637cc72e812f025a0d8c3c18175006600d42de81231eb60edc1f68eb50102088410b8ed300ae020c03987250e4e45a43ea836f08723cfc237846b0832104c15782ab0fe5020e02b810300e61c8c94782268103027c3c187951cba388c0758f931eb60edc1f6812f025a0d8c0ba8033006a2e5477c80831d6a133425e84091be6048c6548823190a06340404083825e04b41b1817500663ad46f98035024608540c48081a5ba459c11f82a91da6015c08180730e4a1c8c39391690e624a3c3bf91e506de028c0528121023a09a429d853f08de11ac0888083010204cc281832f0f0a1fca5cac3b719722e529d5c0a1013e1e549d2c63d1f754e8e050939d8c8e38da968c1d703da3c3295dc63b1cc948de03a920104d547ee78c83b71e2145f602c874904d545867cd83b71ec51e0e3ca87829973458491b4783871603ac04f82f9025a0b9c0978e5d1c463e4c78e803703ae016465c8faf22fa3d6c8d182331df207ec10e8a2501fe1e0c3b48537276945f602c81d7006e0fb41db80750e4a1c8c8b480f323ca14dc40081a723f63a3265cc05903ae00dc096812f049209ac3b887750efe0b1c1338075043a0edc77c91a31eb503ae075809f273a388c72e8cb91f5e0be409682e705de04bc1e2918104b23a3412592d122fa468c1198ef9043a4aec604517d813e4e7471180eb05f232e417783c5230209649688e5d1d1a3ebc75a8f5b274645f478e53a386b201fc02a803702da09ac3b7870d0206) (q (ReplayFast.packedGroup 6 0x27a037c39d0e7201e40378e9080f3389c39c8f21073a3df42d48053109204cc730812b03ae01e439180f3034e08fc49bc0f701e101be066806e873b014c42487391e4204cc730804b085e133409484bd025e01ac7138e91126e3d7c203803d0192085412381d7073a01d249bc06b1c4e014c76b88490e723c8449b8fab0b3a20ec7a149379dae3a4479082f905de0bd41e182531e860afc12382b119b1212639c8f210266398402583a7126e014c71383b107760edc7be8fab1ebe3b5c03592691d223ae401c8957039614d44248f4292af161c17382f50542067a49bc1331cc2012c0b9812d025e468c49b80328e731ce4713493786c63d7c1d48f7c8e731ce4096812f07620edc7be8f5f00da468a39cc73900a601a40368e911c4e3df420b893712ae16c49738e911c4e3df47af803d25aa3efc3208fce92af389c7d581f11efa3eac2cd8e27082e484401c8eb8927b07cc03c4937839607d47d5859b24251ce60998e61009605cc217812d025e468c01983631efa1ce47488417135624dc0fa83d2926f04bc096817302663984025803306c63df474884171212066c713473982663984097804b085e12f4266812d2346101c07b921a8267024c39c8e91126e389c39c8e91085e024c0508059034601ac0994939895245ca49bcf2100d2020239cce27019a10bc26684bd0126103417c82e7025224dc040823901fe01b439c8f7c926f3c840eb8093126e10bc26684bd081a0ec41dd83b71efa3eac7af858525be005c050493780fe01547908ed7006e443c3918247125124ce12685a308364452494c16d0e6e03cc0d381a501b2150c08a8706924b12ac250923c91ff091c52e4739882e1ce246fc509028922f6035893c913301a407a45c38b8645548e948939f3609ac78c487da2fa3c5241fc4e5062a1b4a411c6470fe7075c79747b782361a6c76f47b5a2821e1689283528f071cc43c0c41b082e3e023bec06d25b91d9627286d28e732814526809d15391cc626684c3097a1324744919b082a3a122b0c129025605a2273c4e70c7a0b9c09482ef02563e1229fc12b141a133417c84c305de12f426482591466289c06b8e8923364ee420a806d1d09139e040863d0c76005c25584a7145e4cb44ad8fba88df0b9c177846f06aa28b2237c1290256104e1a7816882830b9c17c8239010201b403580530c7e05049dc803712ad0f3e8888e5c828302040298e4d026a3992099cf211dae3df47a18f970b520ec441d40418102014c00b82f905ce37e40208dfd00d204cc0a082391c4e088c1e78e0d05f20bbc71582550492104c0e5813482834e740994135849222641354133810201046fe806b1c3201a470685a91c0a37e40128e2303b204cc1248e2b026a387c1d787f7246638cc70a85b30282177c3ff8e2f0ade4b4c40780f309ce38420a0c081008237f471181351c3e01a470681d91bf2133417c82e7097a08e4713840d04460fbc0ff8c10826b02040208dfd1bf204cc11f8140826737f40348e2303fe01a470681d900a601ac70c85a9034e1dc43bf81351c4e005c0994141825603ec07841338282099a020c0810082386403682ef019a0be41298e0d048e04cc7028e0d05de0bd470882bf03aa0ac460d44199ffa044a209d2bf275e3022099c081008238640368e0d048e0bbc06682f904a637e41738133082608e47138223148203fc3268e36882704cc04080411c3201b4706824705de033417c82530c7619247158e1f01fe106c52f41358446099a099c0810082386403681fe80830334040812b08de381409a81b30082387c07f8413082e07d450d8a7b1c46046c1d78aa709462a4a020c1350266092c715835b1bf201fc040801705f20b9c17a80410832164c1f483cb24d208e415081a0808302047028df900a638247008041043a05ac0e581030e0e1d8c8338e10826b04cc1258e2b1bf20be4173812b026a08cc704821d082637c428ccb7d01ae304a209cdf91c12087417382f90466033470f80ff082e293209ac133049638ac0408e0506b637e403f80cd00a604d4711859b1c02040c01f84131c3e03fc20b83af11261eda209c133049638ac1c58df90a7e104a09ac081002e0be417392bf0c7608e2099c13505f20334177813304b2020423781af0a3214fe6fc8081002e0be417382f507d20f2c93482391c4e38047178223256638241528df10ac114666fc813305f203341778259026a10661c584139c2a18fc3218e271c461dac32d4141842a104a09ac08108de04cc0dc8e0506b637e403f80cd00a604ac70f80ff082e286c4498a7b01b6045439c870d007e3802099c0cd0266387c07f8418826710bc0408e0506b637e403f8deb00a614c47008103007e04cc386873901b6109c71586451c6d04ce0918129025605bc0b888bd12c2237c099813509fa14640a0853b8f2e1fe2237c38b019a01bc0404419882e297a209c21d269e38221bdc59b23f10de61d783b51ea50abe72e821d1df102960528e5480130fb4004426d899a130c25e84c91cae08749214227882e39da0bfc3a91eb503ae4fa8a31013a2892052c21d1dd9027e20b824712bd020e1468c0a810303ac04f80810106029405086471f4d04760eb85a92421029608e8379014a027c0758081010602841138431055e0dec1f68e5702fe09b21bdcf53082a18ec7b142af814a) (ReplayFast.packedGroup 6 0x88674683b91d01070e2b786631d310506040801700de16340ce821505de01ac17c806d04a606040e193b9144e050407f41d387fe426a0e1c08100d606960c0806f0c7e03fc273418180de06040cd81810396010471180dd03ca38220cdc1f12511060631d81cb03020374020819b03da3d1a0cdc1cb03020374020808125a201b4110819b03a601a40e184270349074e2d685810741070e0f68e7c834b16840e5818101ba01048b880370102014c96c419b8c8e06040e580dd0082066c2d887f2833706040e580dd0102010417782f50586208c17c82ef00d2070c31d825881bb012c06e4181a73a078c3238f0682ff48ec09041198e2a425a03cc0791f2503762c6822f03390286201921a80f305fc7bc406f9c4e04647be805b01ba3d7c0508efd009201e41d3806f1f2e0f447d581eb00ee028477e807900de3e5c1e88fab03d604647be859b01ba3d7c2bf83a7044904660378f97078a01e2050c119002e012c050411980f201bc7cb811907a23eaa08cce2700f201bc7cb8119078a3df208cc1f10b3603747af803d0ae201e41d381810232443c90882c7084e205c1a88fbe8233024c03c80dd00b6166c7af803d06b20e9c0378df502463a4403a921101021c9439182c700d203cc8f088171dae3c8439a909f247e121427f81190fb1060602d80dd1ebe00f403c83a700de3e5c094812f025639840c08e9101f2030c75183e700d247940788f210f5208fc4d2418181ba3d7c03c83a700de37d4091805b007a01d490887250e46109420f916923c2189c39a40dd80de3e5c1e5807980de3e5c03c801703023d7c0d2819b1e420374748806b1efa389c76b83b31f560af42c292691cc24a5475c8fc303a600dc23381031dfa07442be8291078d037606e8ed683a70af417c82e705ea08e415091c081bb06047af8079002e01bc7cb80dd1c4e00ec01b8efd1cc2164c40440dd83a6072c0cd8f2103023d7c03c8053002e01bc7cb8e270a8a398403f824701b9151615e88090b2607ea0e9c1d31c4d037649480dc83a703340cd8f2103023d7c03c801700de3e5c17c82e705de094c0eb8247144e03f411c92b3273e30220cdc1a503023d7c03c8053002e01bc7cb82e705ea01b47be8e2707663eac15e858524d239841c28eb91f8600dc0e98f43054210fc0cd828f1451074e0fa92e91df906960c08f5f00f2005c0378f9705f20b9c09581a51c4e074c034806d1d223df476b884901fa08e47308037221e01fc392872323c21d0c0d7854517422e4c12f816317951d0e60792b3273d15161ad8053036606bc445870d0a8a1d0c4aa488b822a045c66c80d70729212603c81d300da3df41ad8ed700d23a4471381a503023d7c029806f1f2e04ac4b08e61006e443c03f8a17111628bc39281b30e1a045453b41d39c4e06047af807900de3e5c4248e9101f601ac4b08ed71cc200dc0e9484990923b5a4d2c0f3034d21267908e27034a01e4029806f1f2e212407e8e61048e00dc887807f12521c8a424ce27034a06047af807900a601bc7cb812b12c2398401b910f00fe1c8c8958928834b389c0f88fab03023d7c03c801700de3e5c15e819b83960be4173823903c64afc77e41819c4e066c03c81a51c4e00f40348e9100da3df40c0805300de3e5c03a872323c21ebc7df88490b364e9a424c079034a01b47be80691d220604713803d00a601d439191e10f5e3efc163881706a301bc7cb864323f23eaa0d2c18100f2389c01e81a51dae074e7908e271efa075c02992771e8506967908e2703ae00f40c0807900a601bc7cb82f905de01ac74882531dae091c03a8a5b0e4603f4494807f1cc1060671383ad007a3df403c8ed7004e005c4ab8f2100d63a440298f43013f075c12382b106a248040d24079814201bc7cb80fd00f23eac0378f9712c23d7c2b888491efa42247df809f006a012c7138efd077207ac0c091e507ce257a0c0c06f1f2e25847af91691022427a04fc0791f5601bc7cb88491efa42247df859706c625847af8571025a04a409781810182255c01991c5042a3c840b98e911dfa017c126804903a6027a4b0c04d0802486a424c0791f5601bc7cb895f08023d7c1d5806f1f2e257c2008f5f07ce01e47d58e270ae207c401e884923c9257e17c82e7025204bc06180c7009608d2424c03d00b649ea03cc0a100de3e5c03c91911efa03f48a98e91084e190c7df4133875a0e5a03cc06f1f2e389c8c88f7d01020af47af83ad01fa2a4a037c0791d22389c02a806f1dfa00ec0f1895f00ea1c943918f43232647840078fc302663df420b92110f5e0e542d28fbf09063f249438fce826701bc77e8e270076078c03c8e9100aa257c03a872301e604cc73082f9109201341b082ef12ae3c8412981f72416091c60e83c31f55257e03c8e9100aa01bc77e803b02663984424804d074e0eec7d58585252a3ae423f92e91f85255e096812f02ea01b4019484980de3bf47af857f1c4e0edc4248eb9010a3d0a424c06f1dfa079c7a147398afe01241ced1ff23b5027e66a91da80f301bc0998e61085e0be4173823501ee133409484bd025e031c060804d080d01be0998e61025a04bc0b9804b0e723c84424806f234600cc7af83631efa019c2d480791c4e00f40eb93b480f304cc730812f009604b4037817300660d8c7be87391e420be41778e9104a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d477c87250e4608bc8b480f3019249ac1f3925c87ff0d8c1d080a5025a04bc1ff8ef9083f05cc025803287ff02941d083fe879f0e8405283bf1eb6107c1b1895700960f3c77c441f877e3d6c01e818100de04a40978f7900b60ffc77c822f0096032406083e7080601d47c9872522d2479407b85371d1a105c90843ff877e3d6c1e7ceb50afe06040428f3e823f0efc7ad857f007a0604094812f00ea1ce4392821522d2047c06443bf830201bc0968129025e0d842c5804d080a0e240648215045e3be401d83cf1e3a05d44ab80331ef2014c03480751d1a3b4c3928723232647848ed87af0fea15f47d78fb70f120efa1e7c03b00b201d4392919323b615f423f8fb2878f01643f243a1830246840c085cc857b03dc0959216855f15c42ce85c684db1fc48f1839683f7085406441c3880610147ab4141899a04a426184bd099204bc92181411ea5051e094812f1d0239dc0a0c405024708bc06440eb80b2005c01a93b481b307fc06e40a5830201bc040801700a6029406c806901d6048c0a08e4d1e2a3c9401b92f100ea3c64163881707d20af20a0c1810102036403480eb00de02940918141028e069601b80391c81051e0408053030201d439180f30822092404080530b3a3b6c41d8f46828302040298e5d1e3a3ebc01b92368247020400b81a502460abc7bc41238766070a075c06f0bbe186404080d900d2029402980170c7e18f413683c71f1a048c11f80e30c660e840c0808100a6029406c80691f1a153c0758e5d1c9a05042cd84110cc603cc734880f24e903ae04080d900d2033405280530302133409484bd006e01d439287230e4e47843bf80eb028e10241e98a91140202741334147810203640348181028e07fc51741478102036403481ff0102005c0c0806f033a18348b984a508dd03ae1ad808100a606040378129025648140fd8a25141a03ac5198a2f10d627d451f80950a0e477c304837706761c341b48a3d146a0434272845108ea1f7c8918851028e1fd437643c78102036403480a5004a009c0c0806f025218142b4858b0b1a181c1e981a503f60f3c5728c0f013a30fa136c06f0c7e06042d9826d1ef2395c78a8ecd1eea3e2401b83bb24824952136c18100de050401b826d055e3c7476987f71f6d09b61d990e8828339747228e4d1cda0ecc3fb412380de18f404080d900d202940298f8d024600dc72e8e451c9a0ecc2cd883b1ca1048e0408053014a0364034806f0c7a3e3400b8123055e3c7476985a910763cfa091c55700de18f42ef808100a6060426182ef0766166c03a82c7102e18e42e386f50ade198c7f040d9814a0204029818100de03640918f791d0a395c03f81c3221e1c8c39b814101b6092c1368f8082830504136c06f0c7a3e320e9d12b145e06bc52d41c38776070c7ba41419cae3a1403787811eea05040e1c3a70772074c7a94141830232ea091c06f01b202940408053002e06040a083b30b3609b4091803700ea484439182c723c2205c1ff81c30e623a541f492ee8387014c73a87f51d36166c037858d004e060430c85df078e480c0e192d287ff02040378417084e0f1c768863f1db50f1e02980250fea0f1c1ff81a30f12166c0c0806f1eae3e6c7d185df0ffe49d47cf43ff802e01bc1f4863f1ec50f1e2cd818123f1048e2cd83b300de048c6f68e3d078e1c94391916923c20e5c1cc841f084a105c72d83e925c61de472a43c7927a3942136c3b30102014c0c0806f04da00dc71e8e4d0e56460c732863f1cb509b604083b300a6060403784cd098612f426480750e4603cc1368e7904d6466c31e8e9e84db0ecc0408053030201d439180f30b3606041d99211082e01bc90592fb0c7e3c62113c57123c905060378e8d1cba020400b82af197a4e947d740d9814a0204029818100de0be4177812b240a31e40d280750e4a1c8c8c991e1044e0d6c0a0823f04a606e40d780d91df239747468ed302d61da410e807f0e1a14dc5be8117073103661ad808100a6060463c80750e461cdc8f0859b073209b473b8e491d8601fc06c81170236240c383426d83023caa113cf7904da1fc4778414181020504029818118f201bc05281a500ea1c8c8f083c70b3648441138f2b06a1089e0c0806f0c7e3cac1138004878f02040fd81b700a6060463c806f014a069403a872323c21c948c980251df239747468ed320a21da465e87f51eb615f47d78fb7077f49e47d941a58102005c0d283a187660abe15783b11f2506967bc8e5707763dd431f9302828348140528081002e0604037812b02820694157826d1d0a146460442af87660eb41f48f5a834b06040528c79034a13342618141240a02040298129097a132403a872323c20abc1df83a106a2490a1dfca2715be302460e8443087a0c4461083f7183d0e86902808100a604ac1e79309043a146474643519cee1ebc78042af98f2304c928821d079d08862139210828302040c0822100dd0296040818100de01b4035814103f60294110c0ff09ce14fa052c08100da05040fd82ef00d60be41298053002e0604037863f055e029478e8ee51c9a088478842af877e0642052c08100a602947d78f011cca3d8c110c3b92611029663c92050102014c1358775058e01d4110824d181202941dc82ae8283020403681ff02810af678e8f25213e3c42112c3bf03a5) (ReplayFast.packedGroup 6 0x3e041d683b11ec60fa47cd409f810a0e9c01a807100de0be417783630b5e255c04f808100a601ac129863b03f603fc91e93b914be048c43a887903020bbc17a84970592295c0c1876f0ee21cec0a084cd098612f42648e6523363b6c01b8190828316bc0c081290256168c3a0834f124a05a2091cf191cf2106c792409f810a0e9c038809f00a6463a04fc09f023f01ac15e409f80de01c431d8363006a255c04283a700de3bdc038809f030201bc001803d023a3c447ab8e8112663d8a04fc363006a255c9dc82ef05f2094c04283a700de3bdc17a809f23f6458440c82c9028e0edc7408ec91ed2106c050c2b919b5027e0378035023d021603780710c92028401a8071030201bc095809f024605041df8ef100760ffc7c081c31ea60214029805508ea3a120e1c175030201bc0968129025e0d8420280330192014c034821500ea3a14393824b257905060508123013e00d40378181025204bc78a8059038605ec1178141019200f479b83e700ea1c94391916901e60dbc8f2807b08ce15ec30f41c38246028478a805900de01c40c08ef1007601d439180f30441021601d80750e4a45a4094812f0e72021497a4123813e070c15e8363006a255c091805900aa39e2091c363006a255c097812d038600cc0b9809f00e201bc8d981810c76048a0e1c09f00e201bc8d98363006a255c0c08129025e014c035863b2772048c11780c907ce070c01e80750e4a1c8c8b480f323ca14dc32381a71e5d070e7648f111ec63ccc2d1883a8247070c0918f57112600f492041c3825204bc7808f6300761ce403a82150e4a03248b492f6824704a40978123042a03241f381c304d61dc43ba87d5058e10e403a841b007a3a020e1cee51e2200ec93d92f4824704d477287391e21027e04f8181006a028404081c300a601bc0388e57006e01d439180f3024601a478a822184d60dd2091c2f905de3a1407f863b1f021e0c12c929a813f060401a80a10102070c0918053004e01bc038858105f20bbc4ab806b25be094c07f92e300ea1c941108e4d1c8a38f404f8e5084430bd417782bf025608847888ec51cf20d641f6807f111e286497e8a7884430d441108ec904d239d21a8cf331cfa09a61f688fe84430bbc17a82b1013e0afc74083ed14f1070e02980271eea396c4ab806b006e3c640a3ced11d12027c79d412387ce0204013803500de01c417c82ef028e048c4ab806b04a603fc52d863b2771048e0408053014201c40c0812300dd051e8ef83e70102014c0508071030201bc1e181239cae00dc03a87230e4e03cc3ea863b00a63e0413584391e2a01a43c140a180e2048c050803700de191c737412380de01c401a80a1023a00ec01e8003024600147768405243603dc0a38417252609a2091c06f00e200d4050803d030204a4097822f077e0324060840503863c448c180f71d01047601d803d025204bc05292e31dda100c09140a180b600d4038818100de04a4097811d07fe08840528403014203e40648215045e01d439191e106a21ce474087af1ec508861ff811d00b60e2c01a8071030201bc11083bf079a01d439191e106a20f3c39887830f5e3e6a1e7c05b030201d4392916900de04a4097921108de168410a80c907ce101497a8f62879b04ac0348474877f07d406e422185f20bbc0958255126e08841c592110e621e0c1e78f1883a7009c906411d80de01c431d811c832301fc97f411d832206040378071023a074c2d086471fb5074e26684c3097a132490881d32336105c1e88f9a83a7105421383d11d11047602d80750e4603cc0408069023a074c20a826b07a23c620e9c05b00ea1c8c040806903a508862d085a91e49064602d818100ea1c8c079808100e201bc31d81fb032201a4449842503a703cc7928edb0b524b347a341918716020409580ff0322074c3988a9283f701bc324807083230e2c97d93b900f9047608e92110b423c92052c3cd032102161f381fa806b005c040804b009a00d4038818100de02941ff83bf0886021402d84850442139c03b80eb0e4647841a844e79ec64b547404221806a3af41108e72890b3d1c73e82218b420882075d1ff01d502167a98eb11de23cdc2bf808488eb03dc90b446f8e4a1c8c8c991e1072e14dc2d091db1e01110e00b82bd0101109620a8fd287ff01c431d806e879f01640d180750e4603cc8f0826b1126473c7c043bf802e0204026864907430e841d683b71ee90e867a983b11ead060e13581a70b4e3f5a075c57f259d036600b918e814b01c400b879480e3060403782f902520bbc05280d9074e3bdc07583b307760ee44ad81c31ea60e8400b8035009620847568eed1ec6460412c85731d020154125892300e245f439287231e22464c9478853213a060c24182a90216048476443a186c606040378129025e255c05080c91e2203e410a822f0b3a3a04776880100761e943f840eb81b2029403783a71dee06047ad83b71f2603ac08fc0fd014103ae1d68f79007a0e9c17c82ef002e256475a8faf23023a3412c805500e245f43918f1d251e214c84e848305524a2c76940d9814a06041d083bf1eb600f41e78f1d07fe3de406c85a900b201d407587330e4503661d083cf1e3a0164052806f023e036477c43ff87420f3c78e8059014a0efc7ad803d030201bc094812f07fe005c035811f1d1a)) (q (ReplayFast.packedGroup 6 0x4ac0e182ff049e03626f6c18d053937ae1a5863704aa34862dd885299b706b40e147c98642061c30587c88dbb182436e4cd98a0a469266ac81910b532ee89081429973428c2084cb5896e13142074cad84ee117263cc1791245304e31980ca95230cc45484c11a6a2462446f4c09a24e4c825cac09316fb1b4c8a6818295cf449c3a784e503061b4c04985e725852b9625a932e954f449c3a7831d09ca100c0c186d305e64b5a548c845109e240e1df8818817f02fc4814a5fa24e1b4a52dc12d04ee44c251ac4e5062a28d409c493781d224da524c193054528d68a68804935331a41678d5c934b10ec958496183264872114c2290539256e34482a092b317549cb495786ee102a4aac4712461250e196832f174d2036406806901b1250617982e505f2037a49bc0e7006524ce17982e5054124a613c866c823304642d349259282250c2b4492384ee00ca48fc31d2262451c13c8568920713c409e483b8d5220ea47fc255111e096206fd14701be0bfa45ec32f06562f0a449c04b245d222e196888a911f01a40e3488b8656337243ec1d30ad200b4077487984f20bfa43ac54f0a961ad23b3c81f0ecd21ae17f9147041615a2334c195046d0e260268388842719a42b4408d811a084a429c511069a1be2424c6370ad120ee351856890470a1411b482184164bb240ec32b227d20663908352901318cc2ea86529003140c0a247f7865e05123fac323017e08e23f9c63525d91fc619180bf22891f7e1a282fe8fb3061c3e4c1a905391f0e10585e48f2b17543ca47ab8236140c0a147a5831e08023cdc18f0ad11e6613a92ac8f2b061c1004793863a06543c4c20704691e0e31686310ad11da60f187688f030ea495147798d7e1eaa177c33f05dd1dc6184939487ef0c441fb4423875e108a3b5c59b25a51d0e1da92328787163c1e1474189ee44da0a0c597252d01e60a080788267016c099473b868e4d8239cc0390a691cce27793808e631424987472b863e0a820f5c1eb1e551c9e1af879a8e2b0d7c3cc471186be1f0a22bc35f08ad189e0b8871084e705c413943dd86ba0f72237c31108dd10462848410879b0cd41e64183862a060a03ec06700f9187e26e93388b4f011c93945998b0e440a2a2c1d9241514fe03287f4870f109c2d0824b070d146602792b289cf01b44294485809e4702237c4e32731110e2718353227a4e6220fd09b1dee08ca20cc24b26a1104619d86e88807449c98e880487ff0c8434282a0879f06b491543cd8a021f221e1c38109e24de21dfc509224621440a182b50dd10e8627d851a86f30dd42b486c504f244c21bac1b10c6245421b7c4f710850d4603f803f08310bbe8a18354857b146c136d1bf0dd109a61a1907a844314441a686f483f70f5c26d84b283870d1415f41a985e60b8c0c38234834b095412c80892631064618e818722164c7a0c1c4e50275060617682e1028f183411c41238c2a1b7208fc34b0c661bca08ec187054503661a6924e814b162439440a180b2104204fc5ad0bad0216096812f083d01be24b86b280c720740d34041856206a201ac035030202141d3809f078238541e48e2306c6018c4ab80411c02012c704806f1c56427c4089193028d01be01a879300dd018e1e08e150792388c1d38e0d0b3a47d48fc8dfd101e03cc45e823f034e018c7024085806a021402080f7006a01bc04f8085014a388c0918e1f1c0a0d8c17c82ef05ea37f431d8e2b04b2106c125918f103201b471982c901423832052c035010a01040378ef7023a03f44ad4085823a00d4020806f1dee027c0428e23014a256a042c04101b2021208ec0350082027c037811d1c46047c06c8dfd0082029470f836305f20bbc4ab8e0d04a6091c31d8e2b083633c208ec03500de010477b8e15013e0d8c0c0818312ae047470680f723ea37f20c1c571002e060c408909f0b8e38ac2cc91f7092e38ca08ec0350082021403740a585ce04a4177812b0149027e01a806f05ce04a4177812b0082027c052c53101fa46140b4409f806a029404f806f00823bdc3b58e150ae238642cd81811c3e4b4c408880f23c204740c1d19300963804704814783d2384208ec035008201bc0a38053072e105c08e4147828e105c15e8dfc828f04b409789a9135600ca0a0c3791eea0eac7ab409f813e00d4711412381fa0102052c3a7013e00d403780a5008238647118e0d00ce048c22289610c7e38549368e2a8247029401a8e0d013e386402083a7030201bc1e98e1f009a460c08ec08501ee37f2052c3a7013e00d40c0806f0252010470c8e230b36047422289610806021470a80c7009647e410a8e091022464c052411d9c4638642cd8175074e0604037812d025204bc1e98e1f06c2013420280330192014c0348215045e37f47008e09082e011413640f181ee0302052c0490afe476a04fc06f0c8e00d471b4085825204bc06080718c1a030a01ac06f05f204b4177812f00e200d404283a7013e02940ba863b024619241d083611dee00cc034825901fe03c412587311551029603780710c7601bc01a8085013e048c1d38181014a0e8477b808100a605043ba82c7034a04720a0c26b11260ec478a411d923e0ec429a8ecc81e304ac0788a5f0f061cc42138f74814b021404f806f00e200d40528123030204740a083ad10f905068be8f108247) (q (ReplayFast.packedGroup 6 0x3aa672b8ea89cf339e480581d903de400a805ce792016075480a51c189de101a72bc2771cad467e2a7919e9caf0bdc13c8e56a37f13c420351bb82521c1491284f3099d283e8dd8a0ea2c305cc8b051bb93e611bc50c51b3886e2a828d2c18d00a1466643b825f10e146465e68b9108de2b22058c0b10065462613a8347057d461613b8108946327d42378a30a3071a1c14f518189ae136426a8b5ea2fb19fc8dd447d89ae1354551447988fa11e2435c31d10d52db626b84d909a62db28b9cd75194611bc5a551719a8e1eac6c7516182ea07da8adc74f08dd162e2c583808713162c1c4514397ae450c5c5512d868e1a8c7fe5125860e0c141848b06981b046c52e47598eb2050a52ec4fd26ea050a50aca11142929660348e6c9497297412f8a4a944b289452c4923a28e248c17f4a5994b244948968c0ca2a7155c2a58688a29f491c151514ba24e4d12508ca0f04be28428a4c4fd065e3f2e28e8759028900de01b8fcaa2870b3c5e251378f0a0512897c8e911ba4d1447b512d84ba28b2895c4fd065e4dda520c2a10cc6256e751895a944b28945208263144d123627b848c944b097c1308a24a24b09745234c1190a2448c1038343182144567b191fd0f553006198832f1801066628c934b0332102a832c4eb239a1b6a149c11105263d8a3b2c3150e9e449c0c1876501264192888d1490da5443e0da81fea207164434540eb807a03aa7d5c1ad047a09a200cc0191f5543a600c801701d9008e0cf80230a9e0a02109d1390426133a35bc6b70de943361688d92a17306340fb50a98cd60a02851c17d18792b56092812715a902fe19180be9ef30d0c7bc429784e20a5a84ec3090da5211e2dc8846a1330ccc19d8d5e8feb18343fa50978aae498a091c32502453b2601580251d9141ee19282fea0eb3d0c3ad506f831608da734c5d31cd10a5e18682971ec5023e04783e4805300a401180eea0cf0c641aa50658bce08da828c0bd0465401619286151e5e423a7bac33f06323dd27ddcd931f7635727fec27d05810a5613882949fc306b41a1915099ab0cc466a4fdb9f9e1baa78ccf191ab9201e819906f216a442487a880720ed09fe362827f05fd3f5e891885118213f4e7b1914d0c3d3f3e18a8fce9d133a242fa4fcf90aa216c40ccf4310313f260b9817503f10a5e08882969f8f062405e82369f8703bc0a54fbf84f60b0a7ddc2cb1a6d3ede10d87968e670d841b28f0d0e653ece21d85d50cb1389e1a38e269f5f16bc2b44f698cde3da27d5c01701dd3e8e1a291749f3f237c0668f979f2e09a27cdc2551f2f0bcc1e74f43862a3d0a7c9c27b079d3e260dc82529f0b09ec17f4f818096161c0cf4f7d9d9a45127bcd12310a232e41798c109eeb081c7a388550eb630427b4c17b0529255e21d89569ec70c3426f81110271212e272811110953d7e3d08f5b86560d4a7a3c31509ca1d3c8938f4698230cec60847ab86661eaa7a3c18322961b4a3c6c74f02711d4602792b685271d443c682929e871d3c893912f051e201279fc5830d153cee049840a9e6f080c3cb4f33867e0d5214bd15b052d3cbe11c823500964b2a792d0751e4a3cae0f281e320293c960f090749e43012c14e4f1d8df6304a78cc69b1bbd3c563428f151df1212631a88488293052489c89369e2b03741514f118042005c0624f0d805a007c0604f07866a0efc3a64f018a120cec0a14efda42e3ad277cc3210d0a13ac36f4ef186760efa46fc33b11bd3bb6274840f098a1202774c5870b060a8a2aec619019a095a2aac55d0aaa1ad276fc19705453b6e2dd86b48bf3194432b85f90891335666a86ea9daf05dc0ba82549da70c7c7538e329da34d4419d850926193b3612c825500d2485a764c0ed271d3b1614e8ea303393b0e0d882569d7b1b1c84c42b7866a142420882b7028521e636288789d73012c1514eb584b2094c2db81c6817713c418f80ba9d63198c8a786889d5b0c7c6f64ea985423a8c8eb8688937326e44dd80329d4f3a8c85c829c9973214465c4ea3853a164415047df84ea1f7a3cdc72b054609e43cd4e9f8ebe0b7a376c8590dd93a6e27786090dbd3a6689688049d2b16ec3584e4586823912046c08d05fd38363158e0c9d23182c3c44e658b563992746d13d06a53a2640f88129d0b0bcc14c82349d030cfc38183549cfb0c7434186110db139e60f681f103ae42a273bc1d5200939d618a912e9ce705a4711c31d017d384681c81e52001066e0cd8e2303de3842737c3ab2049394619d8e5095cf0c545734e6d84ea0afa5bec31509ca2df2038c07104652e5670981ef1c4906a60c3831d053a139418a82f3035244ec2f38b949cd317442b44e658b5a1be2730cf511f7a07cc71d41c58b7601a40e24e5d9fe241940f9905c9cb716b43584e5788ca133a65dc50306760f3408d8cba9cab42ac80681e7210d2a9e18a8aa69ca3081c1299151019a186472088de9c9b16c412a4e49a6524d5c3794e458e020d52720d12126a137e61a58df89c7b0d2489847938c0e1e4a71bc3490c6637ac47f4e3389da04f2717c4e107de1b4a406c511069a2032715c3090da1389e35586f89c3f09d41e74e158d261042706c5f925d9382628c82a29c0b1a4c30c86ec9c03061c11b4dfd8c6e46f26fcc6370c6a247a6fac18f054537ce30682369be3109c4e341c38686) (ReplayFast.packedGroup 6 0x1b48dc85691c2e15ac2c685910316063c7148e310b9a20440e49169079638b49548e21080e0fac1b683e90be619d469543e98d82370c33a85eb19090f2e30c91130ca500de3228e3a80031efc4c181f5006e38942cd8e130796385c0008e2107d21ef440b88391c52192c71d43e9806e381c3df898303ea00dc712859b00ca14fc1cc8e3509064bda000c98303ea00dc71285710f7e166c0e5876b0e8620444078dfb22d247842118e2d07d24004000858d1c510fa62db86c70d86105c31c82511bfd00062cd86c70d82486480080011c520fa41134423930607d401b8e250ae2072c3b5880f23c220448b4859b0e8637ec3df86c70d8210542119001000238a4976822687d308bc1f443cb8f7e260c0fa80371c4a072c8dc85bb1c6a173440791e10a7e381a01cc2e905ee0f2c01c47bf930607d401b8e2507160ba417b83a7075647bc70b8e2100731efc7e640378716260c0fa82e905ee00dc01c83a707624a747e68f950f7f11fc15092de8073260c0fa803700b6420c3df872d254600e475b5083806e260c0fa9083237216ec97f5083930607d401b805b1eba00f4951872323c2420c97fcfb90a7e3b5297ec6c70d8616dc31c82511d1e105c7ca92f58c8a3ef2841c6c70d8a1b0c2dd92f70d62120c0d687350b4218e47d843e987ce185a01bc1cb0766173401b83b3009f205c163893c806f260c84186c70d8a164c1b09203009e0ecc2cd805b03963d242e6880f23c20e5c20a8f3d26020fa472980371e89420e1d9859b00b6072c97a90831e69493601e924ca5eb4bd41d9870b80b61c2a97ac3b30b36016c0e592fd25ea1cd297ec7bf0e5a01dc01c8eaea5eb260c1d98ecb09061b14361853f25ea3daa97dd1a124e94bde36286c325eb16ec35752f18756169a977c571077249f2976c3e70b1a4ba611786168a8b151413592e8a5bf4b7c24252e99f3a3ddc9828e8aa5bf013c17d82e925bd4b9e2b6856f1f8a3e841128f868edb171c3b69208a5c71b1c17d82f10d8616d498282530c714b7e98083e9047147ce8dc85b51f6208548f952dd876e3ddc96dc64d1f214b663268e3a9f5f1b1c36283631f5d4b5e36384cb05fa130425d8f6b1eaa0d8c4235253a4a6483a96ad2631f994b4e23f86889dc33c6c7898f17044a3c8a414c05910511e3e1dc878e808301641b186c70d8a1b0c0b991b90ad215ac96992d50d72010477052d58d8a1b0c96a52d38d8a1b0c96992d58d723ee2969c6c50d860ee47b586b9892e1ae2968c3b307723d52967c56d0b89260e0ff85d113053cb67c889ad9ee60eb471d498382e60bdc17882bf03fe161c72d86c70d8a46e42b481ff06c60bdc17882bf0baa260c4d68f2d1c6a3e2c1d68f6a9e5b262415982b91d8d26b67078f17075a3c4a4c1c4c1098e0d8c24c82f705e20afc3618983135a26cc34d8f4d1e5a0ac47704e5b8d8a1b0c72d52bd8d8e1b0c2da8638a5771b1c3628173237215a47ae85910b4e3ed28e8c5b30c7146e636386c502e60d842c98568855f46e478782af1e6946e61b186c70d8a05cc8e885690b2a16d48fc91b91ec94ade7e0909f1ec147462c68591256616748e88f28a56720e493a8fc4a55f18f47b9529d9ef63d741d68e24a4b7017c0ec824700c540061d483eb0aee0e5c00091e4834f106c0d34119851e046272ac4e924b61202031c59d00c51bb62848339228218843af86ec9bf30e848e48f5a8afb10fc3068654830b1b0c6fc4045808a15f40c2439d843e078c1ce470b807a07cc9d441cf9caa076c0e79000834f092c0ea85a3034e1c2c94e52ad8446028a951c1cb00ed482602c81d700e945962d49208a0830fc4021916520814a6e27d9241267509b627d826ca52f139428b915910094a4e26c8a06a517182437d86d6a5130c6c38186dca50f0d2c37945fd8bfa4bb2942c60f0d021b7a93cc0d7230d49de186813899b30ce415e4ca5860e32923f9c20f0fe50be619c8cd885cf0be401a85e705ce08e20d2ced7034948d61d49234a4e70d0c9bf4e8d860e3a3213fc12d04fd48ee27d923b0a353386198832d06563382937c3130da149b6188813a971b13ec27e8b8ca4d709d415090a585c20b0a652c31119493a36746813a9cef39dc85281d7201d39de0f68e7697fb13ec27e84f717f9498e23f82a0a4bb13ec27e8a22a29b45349a252518e9e060c049831d04720bcc201511f8806060c179911ea3d30cbc8f4524f8d7e1e1a060c021002e03023acc7590a39491e2de8568880b0cec3bc4389880a0e22108c2110bc9404680783ab2021490e0f881ed218742fc1d690c2a4834c5442c426d84da147291fc4fb07420cc491dd3250ff148de27d933aa46707340f19008a3ff05cc8ff4961863a08d44b08238a44f13cc36f521b86621de2909c2f304ea23fa652c3151949483618f8e32a217030c0c9910b1e4145f613c917c8fbf04ac3ef44438622110a905c60b1df14816448843711192e565ca81ed03e23d02900c307027547fe0bb8234a3fb163430b51fb9f9a102a8c2ceb9244d11862309184953f13542698a9ea3ef0cec9d051f5843e00128f1c21f043a41321c0d09b0702163c15151df8b06161c14f51b3a3662a5a8ebc5852529362e26b84d31b15474e52a8a6304be2a3a5acc4d909aa134c5ac4e85863a3a128e7c4d509a626da805c321270e1b7a15ec4fb0579)))) (q (q (ReplayFast.packedGroup 6 0x71478f44918c963ef21d2c3a50ae215b42a443a58592003435d86b91022203c40b916923c20b1c1d28f4b1bee3d9c0f78e310267166c01e927d07d21cd409991e5089a13fc1eb84db09210e9600686cd0dc63abc70b805b074901f68f080f30d8e1b143618905189615a42dd85b31e263d948cb862100f91b8e2c8800d0d8a1b04344846706e64bbc0238e028d73166c00686b90b8e1b362c8859b0592003436286c10d9a3d3479a8eab008e1a2423383730f52478437192f71d8e120c03283988dc73c3c0ef8e128d9b07cc0ee8e0f0b221b143608e350d971a2424f92f68d7300348358f4a8d3f3124621867518490b261648147000214fc7a086930716130417882f7098e3b5424c82c309160ad461b453f828e2e52164c69f028e2e542d2800d23f2203c8f0853f1d8e00043618c71001a0b243858e3a8593169400691f9101e478429f86b90dc610bc1ad864b0a5e1c2c00691f9102215c400086c505d21aec36086c305ee37a47149041059237ec718804b0b22067c701895b08ce48c235ccee30c8a3b7234fcf351ee6051c7ae85a5001a192c7b08839101e478429f8eca8593176432e87b102de05c448c890d122a1b9416445c59d263d84030857124c114ee7f18f7325e23b02164c6cb0d9a14ec28b414787a2051a15cc1db241d051e96c82b9059200042c38643001a1b1c17d86c505e205cc32685c5120a15a42d88255028e3cc22e2c64d0b8a16c433cc1d71e6117162c3800d0d8e1b140b9888d0ad10b26321864d1fb90ae607d80fd0c860bc417d8259001a0ae47338e3f0496109c67842b98002190c17882fb04b24b6400684cb05d2130425d84c70c9208e495f8017117e0ae48cd8f650cb63f0215cccbd1cf6075c0a3c249183900361d382b9028e426c00682c90c9a26b2164c2c907620eb47ac42c99c420ea470b400d874e051c84d800d0572387496e8f54828f0ae400683a7028e3f3416485458002132c25d840901ba101a0a3c2b900020ba417b81471f02498c15c8001028e037400684cb0976101c164c64d1e59051e00084cb0976051c28c84090c92103a0a3c2fb05d2051a15cc2b9001a0e9c00082e905ee4a7496a8750857300341d3800105621d447e682b105d20bdc93142b1a5a238741d58e16835747bc71083b31eed003615881ab0ad600347ae856b02e6164c29b8f1f000214640eb91f2801b06ac1d383bb059207c41b1838b00021b1c26582fd098212ec0b982b90a32164c3a891b921363f3410a8537108e0a0c2ca85b507ce119c34f800d1fb211fc7ea865d0cf220c40798225a4aa3b72006d1b90b2a171402c909b07ce000428c82151022203c0e480f3251a0e2c2a284c106c605cc25d86c709960bf42c98847044a003492a8ed88d3f3b8479385d91d124b3a15cc0010d723d9c15c8f1322ce01b427382a92112120c24b8f651ed6165c2e2865d0d3d0ae62ce80590b8a203c07987730552013c76582b91ed51ae61b1838b00021b1c26582fd09820bc425d82f702e6164429b884725ae0b0479a8f130be70acc61d42c983560e2c1d3856d05923d642a4cf610c963dca164cfcd08fe4b9a158c1ab0ad60e9c0008e251c2e146484d82b10ada183471442b182e606ac70b85930a6e383c260836309761b1c26582fd108e38d42b58e25074e3f3423391b90b2a00043a8828308fe38c432e8679106620440ec85c483570ac41dc8173035614dc70786c50d8e0d8c2b485b5098212ec26582fd108e38d400082f105ee381c16482b9049b38b470782fb05e209540ec83ca83570ac41dc83a70b2216342a5857106b20bc417b91c5258e014c0368e071c1e38a47188dff0b3a4b8c71685d9049a06ac71a82bf009d06ae0b6865d057215243bb81aa856315ac1588e248ad705cc2c38fae8797092460d42b1874e3d0400082f105ee3b5401c8f1f057e0ac40ed80011875013e36286c30b721ae201cd167126a139a000c983009e0e9c92c804f0002260c0fa8e1d1ef60eec1dc8f7700723d521b6c6451f21013e027800113060db40fa8f7b0796072c2e68817058e108e76783e980ae1e3a027c3cb06da072c02781cb130607d41b683cb0b7a0d8c01e8ed500ae01d4392916925763ada027c04f1d8e015c92685cc87970f2c1b6898303ea072c1f443cb879600044c181730b2614dc01c8f7687970db4000898303ea072c0b983cb0b2214dc9798f7a87970db44c181f5039605cc1e584230be616f429b91b90ad61dac2e38811102e45a416385eb127a3cd23b5cf5d1daa00f41f580571015046632e81188be7108c2f383cb06da00044c181f503963ce42f98f7a8bd700f494c442387960db40008983039605cc21185eb0b2614dc97d8f868bd7108c1e5836d039617ac2c68f450be7468495945eb88460f2c1b680011306072c36386c102e614dc7c38f5524ea00f43a188111cb245a48ec83e725d23dfa29bc6c70d8a0d8c92344238002260c0fa86c70d8a05cc7bd8fad06c616f429b43cb86da00044c181f50d8e1b140b9859523720f2c2118f7b1f5a0d8c29bc58d0ad1108e0e5898303ea00041b68595237205cc1e586c70d8a165c211858d0ad20d8c7c1863d1f21108e0278f448797072c1e583e99e6a3d74027c04f0b990f2e29b803d07d647c48f2436d8002260c0fa81cb0d8e132c36284bb02e6389470e83630b7a) (ReplayFast.packedGroup 6 0x1da03ec1d903b501ce1f48ed880c300340b98061256e163429b82ae80c3203c07983630d8e132c17e84c1097605cc0308fc10b1a14dc4238f27044a3f62030c80f01e60184032c3c524b10186030864b1e4609240508e2880c33cc412480a11c75011e0018f770ad63e5479e81ef008e3e847ac800d0b9a20448b485a71d65011e0018f770ad63e541b18f590d8e132c36282fd098212ec0b985910a6e211c2b485951f4a3c6c2b88f3d03ba494c71040098d8e1b048fe4003800601940238f3d03da3882001c133008e0034000800900c218ec320807307d6000c75090590cf238ea039c6411fa10186099800100c20fac1f680731f5a037472f4073801204cc03083ed000201cc06e863d1ce101ce004813300c207142cd83eb008e003413284170b89018600480650a8a0034000807300c2037472f8141038a38fa030c0090266011c006800100fa3eb40a380038aee018420b8439246a1f4c3e88003039245a48f087372002036c2a0825d0be901f60048047001a0714132841700fa1ee43ea843884cb07c46ff41c5808e000482c81c503b707c470741c583b2011a0a0c38b028101ce0998009008e00340008073038a051e74790591e3e07547a0407380c2105c3c0400982660034000800900e63f0406e8e67028e3ec40e2c59b0ae2170a0a3c6471fb901ce0048133001a15dc1f58e2d00b600f48f287b30e5a01ca0a0c417038900260328545026605040a38133082a000406e80650a8a1b1c360858d0c2e0854004804703b60fb40f78e5283b710540328545071600340e2c3d31b3d00260048e5e828f01942a281330ca6050620a86c70d8a05cc2c38141139615a20a0c4150b62161c00686c705f61b1417881730b9e051c1f583ed02823c8c12a824919e1050600081c4826704cc7ae81411ec2191c7b9414180ca3d640a08f65082a05047b285a1001a076c41587bd072e016c70b41418282000482c8f13008e075479a41db82663d742c380650a8a003400086c70d8a05cc0a381db0b2a16ac2d88f651e26176493f41db8d8e1b14360856903a627342f48f730c823d942d08625047e092445f8f12828f367c4da8264828304cc7ae80651eb200347418417028e05043dc414780c21b143618397072a16542d284830d5e3daa0a0c827070e3d943208f728267011c0f78f3480fb018420b9218808f0194023838b001a00040b9807d1ec216340a0813307a5050695781411eb101f603280470a8a003400086c70d8a1b0436181730bce051c7ae859b0ada171c40782c9120a312461f85f1181e194c1b9807d24063dac0ed8f1286e7003400084bb0d82131c2c8819509021a7c7b342c9828e01941c583d283b74784079835b02da12248b286970d361c2463985e918ad051e0238065001a00040b9858702663d6436386c5120a15a42d581419eca105462041339eb21b1c36285cf1ee615a43208f65082a2422023c0650a8a00040a082c9028e161c0a085770266011c032800d000205cc0ed837b08ce0dcc3d9872d250238821bdc6c50d821a220edc6c70d8a12ec26384811f42311c238890b04c9051e0a08133008e01942a2800d000212ec26381470b2212040ed859b06f625547d0437ba53245541bd41db9f2a3ed41f58471189d051e0a085770266011c032800d0d8a1b040ed859b0b8e48c4408846708e245a494c814683b705040328545071600340008f9507d60f4c61f41418266019400686c50d8205047cc858d03b63e542cd923108ce11c40a3c6891f41050609980650a8a003400083a5083a10940a083990af611c4621890b0922051c7d6449180021b1c362817301ba16341328e5e828300041f68c4f08e23f140a0863b1f6910962cd874302660e9420e859b001a25541cc441d8d8a1b042c88688874b01942a2800d00020e94000800d083a10cc62d441d988e129463443a5895230fa1ccc0011f8a03747354147801a00040a380dd1c52016c01e927b24f90b261f58c5284cb173c2b441db8c8e3ea20e2c0dd0c8e39c20a3c00d1bf6398c01e863b084a399a0a0cfd5082a3132099c0651d6604cc2a2800118a504ce00083eb07da3aec06e8e4280ef07c4714406580ca0714164800d00ee14fc71d856f0b3649d4408880f102e45a48f08f73058e1aec1f48def026501de03b81c500ca0b240a3800d000214bc2b7842f244a10ec1a78b950b36171c409877f0d821b0c6348c5318e231bc26b84fb0fda3364132407780ca0714164842f001a1aec36086c300ee14bc6d48dad1b5615bc2cd835b09ae13ec28b87f90ff6214489386e90dce0b5416d83390da617640a0880f104a189420e87d70cbe26bc3844077828e398403281c50ade166c337800d0b9220448b4853a80cb0b240a38fb91eba1b1417886c305ee076c2a586af0d62120c76a82bf1c4a0194006803d172a01dc39191e107320e542d092fd1f61076e16481471f7207147a08f5d0cde000436386c505d212ec17b84c702e60a842408eb7033e0a3c238801f185215a471285bb03b63c7a0e2c2c9028e0e947a08fb51f7207142488f1f03b63892248c6c10b221b1436541c5874a051c7da86c10b221b141648fb90d1212447d6910300023d7400684671d6e011c2bb83730f5a1dfc3d491e105d20bdc7de852f244a19141a78fb120821ebc72f8e8f1d4e0854132823f0492)) (q (ReplayFast.packedGroup 6 0x10fc43e886901b222ba032c44902a623a2021c0651fa610bc2af85590aa200c4013801f0ac60d84016889f12ea03f4040843f1372271c1eb80f90bce17c44928e01046e243c00080431ced03e6272879d107d0196217804506d601943fd84af113e10fc4dd4045808a278407c80638a6214cc291852b1f4e3ea489c404581f226c42728135008a018c4d883610ff61d3c8938183107e024c2f3843b08150116022816d0ff6076e3a7912703060fc441f416d81f226c4272813480c703e4257804513621fec032816c808b03e403184e513c201140c1874f0ff605ae0a3851c808b024c0ed80f900c62784022816a82db12a44db416b89ca0d844de89cb081613e42f3851d22b220fa022c1db01f2018c4f089b109ca049435e8551003e026c04e80971396251c0ee84f907ae14743fc87fb0fae1d3c3e391270eca39d41f98805033e17a4236865f0506449c41f85e7100a15d43a78e7501f2076c03189e11362139409286bd03ba08940228067a4a224fa022c36306c243547ab8f590abe15642a883570ac613e43eb8105008a001402190af02da019c2d49340808b04140b580450ec61c1c1c98726844b154400f819f0eca24aa0eec36306c24eda0edc9b1038b111445341358a3a13dc27c84a31389018e031836121ca3d647ab813481f326c425589e109ca071405087fb094603e20e2c1db0ff607120edc42f06c21d3c89381c9830620fc04985e7081626f20e2c4ab09ca278428d814789f2272a07cc0f90a3505061988352826b149c296913881f313e427b89c481430c543a791271c5e060a03ac9bd0866272a039c3ed07d62df2032c74f224e39d4238880480c714bc29483611ede3dcc292913880c315e41ce40558c9208da021c1750ad2074c00f92b880831a149984039844604d201bc315227e20fa006ce3505660932004c417082a3a5a001c05903ae04d2000c003001a0024000875109960bf417484c109761b0401b83771d5100de0018939001b0ba40018fcd08fe00043a882f70541002600184a3093e3f32001c003001201b481d40098012000c2b58043006e003401c856d00aa3c4c02c80410fca08fc95e8f6480ab00dc004800d0086000c2b580390bd645a440881f1055d00e67ae8f1f007a15dc1f5806123c90026001856b008600340048f611f5a00f42b880391e46077c2ce876c807300240b986c50d8e000c1b180391f8216d42b485911f8a010c7b0803d001a000482c80631d26015403a872522d2169c75d40398012000c2b58038801301cc001856b06c6010c01b842f0a8a003400086c502e603742c68009267a14dc2da806507da397c7338e4f0ae20f1a032c1730006163429b856b008600347ae80651e2601644174073800600dc217854500020bec178817300e63d84032858d0c3214dc03182551e26092460f4073800615ac1b18043006e10bc2a2800d0d8a05cc01e80731f5a1634004933d0a6e16542da8f1f1f6209240994073808600f40018037001a15c48ec87b322d21cb4408806300e64244050407380c601cc0214063800615ac1b18043006e10bc2a286c502e607c40eb8fad1e3e00242de933c8007010c01b842f0a8a000c00680011eaa018c7bd83d302823dfc06e8e5907da03e20a0c0031eaa018c7bd8037085e010c1e98545001a00041f580f983e230fa031c04300063d5401e8037001a03e47bf857707d647943d6881f00c6085494681411f05018e0018f55006e03e47bf83eb008600f4006857723ca1ea4079858700021b1c3628173257e007c2b485ad0b623e2c78b82b91e71010e001804300c505063208f9081f3000c2b586471f21018e00180631c3901de20d8e8680c700dc000817300c638947148e1701ba16340508dfb0a6e165c03b8e0e81430d8c01b80010d8e1b140b980dd0b1a14dc2b485950b6a399c793807783b21d0a032c3630d8e1b140b98f611eca16342da856880c700dc21785450002385c1f58b9518a5011e1f78223251900e630c8037085e194a01bc003006e00e471280438ad6387201cc037008e000c01c8f7b00064b6a01cc56b006e00e47ae803d008e00340328f411f623c7c2d18249108100e601b856b25ea011a01bc0a1008e00e401b8e2c80730284023803900060db47c1404183be016403140398142011c021856d078a01dc1e285c1001a000417882f71e9207cc07c8039057e3b747938c33056a010207cc5bd0b723c9c4148fd88143011c0a08597008615b400680f91c2e07c42e3880f01e602840328f128143092405040f9808e010c006856d208217045ca909f102e0b1c07c8dfb07d2391a07cc00d0b822e5484f880f104a011c0a085970086176400082fb05e203e40a386230c4a0f140e24147847e09243be8e0e81f3003484f8817058e204c3bf881122d2011c0a080430c32000436086c3007a089c07c8146838b1864310925904aa30720a3ca3d147e17c4519862104cd03e617d82f101f2482403a825900aa1df473d4141800600347aa8141213e205c16384231c39050600181ef1e71010e00180431efe192c7c840619dea4822021c00d00021b1c362817306c615ac0308f5d1f5a03742c68e5f0a6e15a40218f1f0b2a16d47d882491c4a04ce0eb805925c901861b186c70d8a05cc03085b50ad216343228fd080ef4964971406182e6018403e85370b1a) (q (ReplayFast.packedGroup 6 0xeac87f4529a6de4db221cc2b125390e9e21c86c1074d149e9bd846e8a4b0c44111813a8a4727c402188d6894b267c90d89f0892313ec27e88fa8913000417d82e9046911c61cb8779067621a205ac4f1016910e62688397025244e2212c4d909a6232a20ac36306c210549b983ab08470ecc80d441586c60d8486a80f921e103161b283610c8618ec8df407580ea105437d815b268e182c19386dd0189105603a841506ee229a20ac9bd074e10544e5435786960d5a20ec0cd085e452220ac43309f20fb420a89e711e6452428e80cd01ae1fec4b391270c664d1499a8946882b053403a43efa3920d4a1bdc37b02461cca1e3c4330a3901d61f6834f0a2a234406d84d9078e0fbc0b4912306f61fe403a43ef81b6234426c83ed069e14541e3816911e60fac1bd84fd065e051431989bd00ea033499a87fb22b6251a1e3c153078d05ae1eb92a080eb01d40b543ed914e058c4cd43eb939623cc8a0896687330e6445943e9a2461eaa1edc4d709aa267c1bd898c86830d041ab82e51c890f1e013802d0a220d3478e8fc2878b18cc9b543a789ae13544e043a589f213f447541db9156010c0ed439d825213c489c4399808623da0d3c1a713190e5e26c84d5118d0e56192860b0db10e1e192931686f710fc050c4ef01410316279801f005a031409e42af855e430c80a437786ca0d84278843f016b02d420443738aa2158c345868f06db13ac381860b26a50d5e319825885fb1c0c3d342c9864e04f2163c19d05450abe80883b3077242f20eec44503b90a1689e813884cb43941f8904e849b10cc3f642278be243aa0fdc3310579076e0ae886483931fec893861e834f10cc4c8416d829a239a078c75703f5036e468804313cd02861b2836126cd01ce4e19345129d018e19f91ec80bf20b439e80da808f03ec12b4045862e3912021c045000600e601c836306ca0d9c03185330a4614ac1d48f8d1f22133a01cc3610a66148c2958f731ede44e2001c0a1039601140988363000600e41db807307520ed481690270c82191c81590290aee010c7fd8049043e476c3b3928c808715dc2ec8363076e0ed41d490271c3a38640e58027003e0a1480393710b46010c7f78047103603cc9668ff4808f0d8c00f802d008e4a347f5821501e1010e02f81a68073000c021803913c103e61dc8e6e80730d8425787fb0e9e449c0ed81c8800702840e58043008a0d8c013801f06c2000c86a90e51eb23d5c07c901b00b60ecc86f86410c8e438c87089e1095e1fec3a78183012600e411190af104621ca07cc04306c2000c872836321aa011407c809301ee060c80d90610e9e0ecc3fd90df095e19046f890e281f30d8402180031eae3d64872836321aa02840e58045004e007c824901b00b60ecc86f86410c8e438c8708039044642bc1428237128d000e022836306c203e400190d7026b0eec80c400386c60d8407c90dd0086011427286412032191c86d80030126060c3a787fb02da227c21a813482db010c07c836106c6437480c86470c82436c00180f702d9000e1b0836321b23d4c7aa8027003e411c20583ef0446000c49d8823215905b607c836306c2437432090db0086139407f905f0126106c0b640f9808a0d841d89023008a0ebc1d88361203a011402183b109ca0d8432086472042105407c809302db060c3a787fb138e04d628d84fd11d6054c44b40f986c2407c2058fe907de26d2050c043008a02841d385590aa20d8c1b080f9203640941d5813481f30e9c2ac855106c603e41d483b50bae409a07cc3a70ab215441b1836120320ebc2eb901c8143010c02283a70ab215441b1836102da02843fd84af076e0ec41dd85d721ad028618a84e506c21d3c89380a1030620fc04985e70816241c448815302c623a44c684fd01f208963d187cb0a3505b6021831506c2243c44f815302c623bc4ca80f90f421d3c8938183107e179c0508093081626ea050c045074e15642a8836306c202840ed90d5076604d62eb937281f307b49d9404380862782051c275063a4cca032d14d08dd010e021842f06c2019405184af0ff61d3c8938183100a20fc049866f0bce3bb444d40a380ca01141d3844880cb10fc07e8043085e009c040831509ca054c0b1806509f214743fc87fb1006448c3a791270e4239d440280a3051e23cc9d9899a8147449c41f85e70e9e060c73a83150d921af405188e124a244ba051c74f024a0d5c8a080f9028a035405140f986760ccc19789a3130226344b889530d86420423789308147050c081835100cf05bc0b8878680cb0c54272835710c223ac4c884fd22920cbc28e87f90ff6200c891874f0e42148473a818306a601740818f4306a1010e2178fd3008612bc3fd874f224e20fc2f38065014610fc4da897308de019a051c89700cb10bc02184af0ff61d3c73a9127100a11b408687f91fa6139409286bd09f21f5c1eb83db00ca229c21784af0ff6449c41f85e70e9e060c73a803f09ca054c0b1822301260d5c051872f026a4b0c470885f01f225c209ac35711ba217449880f98e0e0354895406589ca10bc02184af0ff61d3c73a9127100a11b43fc86bd024a13e43eb83d700ca257421f887a80cb13942178045008612bc3fd874f1cea449c402846d0ff21af409284f90fae0f5c4289123074e159c2af85590aa2158c8a082f900ca) (ReplayFast.packedGroup 6 0x46ec0ee837720c501ce00188f28073134c28d4031803e27840ad8424803f12ac01c89b0800701cc00184a713c1000e28a837b13da036c360812b00e613ac89c850f07da0e6426c851506f6000c2b385590062007c2b1833107420af43fc86af1396053c42882f9068a0b0c4b382f30292096206dc14d01b50e660a688d080e705340a9886502a601cc44d889d029a054c0ab83a513c210941f68331057a0e843fc8851079a1fec3a786931ec622143cc887e84e709cc3cb4073873205340ab89e1084a054c1f6836306ce143c24c869300e61fe44289237074b15c44f0439982ae0dea039c0730a350e5e26c83a1239205821bdc07513c102d621780b5074d0dde001836321ea109c88343738c4248ea004c003001109963e783a083cb44ac125923a83b7473c212843d01690586183814082b30cf49754043867e454201ec16303b600f4016815d0c164a24381839506e60c640b1910b0085051e059823280874ad41aa403d82ce27840ae803d09ae13641cb928911a500f60b1815d02aa00f4217816713c22194434804309fa22ac43288730e66149c44840499fae458a01ec16302ce278403a8361007a057478680730816179c94480488267135c8fb407389f615ba024c8730ada22aa01ec16713c201cc1d380730ab215441bd85d706c2051c0ac90e1007a0014024857f06c643cc0399031075a016c3b4888d07b6413201ec003028e0564880836321e616841b090e106f607d4859903104920eb401e813282b30dec0b389e10abe15642a88363004e158c30b8647063601d40b081cb254a1ac40ac917f100d0586039837b0aa215642eb41478bce059c4f080030caa1c0c4f389bd128e051c3f6407382c60dec0b0870302ba007c03985510baa0674002801f005a0324827821d10e505860ae80da82b3000c2af85510caa3ccc18d861680e7059c4f081dd02ce278403a834f000607941bb80cd00e619542f3815d02b209948fb88d7139e270c1fb894e80e7059c4f08377019a0d3c0f280750e0605840ac8399074a01ca1edc0f706ed01ce9d0851b06761fec4f8912700e50dde00f802d06ee03fa1bdc0030abe154432b86530e06185a1bbc1610191076600091f4826b0bec29d4077875e04d2004c07700123e742138e8a80ef000c1b18f8300ee3dda0a7c98913da1a6c4ee40038006053a0d3c0010465000e001816513c105b683f81d71ff1053e00189e1007212ac44640038c32000c0ec814f034e0ddc448816d11110dde0a781d9000618641bd41e5872e05741ed41a7829e0764001861902c6056c0a9839724361014473414f800607941bb81d90c3205640a781a7072e48fa1bbc00306ee0e9e1d389b5086e26aa1d3c433086a269a1bbc1d9000601d428a861904ca0cec91d84d509a60e9c4db849d0a250996475843311d1079600181dd912210cc44b41d980ea12944d181d90e0611c20ecc0750006270c295841500ea000c4e183770ab21544013801f06c23ea47d3857103ba24742968265220a18ec87f81e503b2001495c90b48a5b01d425289a30006157c2ac801f005a0574064852d0c7115c603a88ae882b0ddc03a89b30006270c21b836306c210543208545a1ca43d41d69032894b01d400189c306ee1294320854506ee1294320836306c20f4a2a2c9b3086e1052252c0750006270c252852b8866273a252c57900ea000c4e184d506ee18642ac8551004e007c1b090e51f4e3ea428e87f90f9a273c1eb842b094a43fc29585711366496c85a88af03ba247495c8544894b01d400189c30af2135428e83770ff6449c3a7836121ca18ec88284a504ca0fc445780b32402235a2bcc0750adf13e44e7454983de148e0ea90b6894b270c039894f13e211bc9a388d688e30574291437780ea27b430c8003085e0ddc1bdc15502c605742384377800610bc03a8619137a266c0b689ec866b13ec373416d89aa486a062c3350ef1000e00183e706c60d941b0837b018a13c40b691bf081218f487290f521fe14ac2cd85710a92001406e81cb22ae00f4819416d86f60ddc001815d0c8a18fc9a380750c3222ac45784d70ef20cc419d816c86f71294050864506f5129603a85230006186425288d309ae1de4198833b1186055445943aba0460eac81644a58a4613640218779094a0cec0aa83988a9315c402481e522ad15160f2800480070d941b0842f0142000c20391bf081615249608545117613442b74577819a3b422b7c07511ae18644648435118a077445b8263118648ec19d8159116515162a4809309a201d430c81530a891526455804310c9000e2a480030c1a179c21780a100ea18642b78377115e22ac2bb8855224e135c369831310e515de30c935110d115be46b88d3117622cc26b831322224d422a4c0030c1a179c21780a100ea152405a88d711a622ec27d856d89ae0c4c2b5c7190da5152621780a10bce1834001886502a215ac45584d70a921b4a2b5c00310ca054403a884510a222bc30c84fb0dd60cc4444454986120c4c4984003885e028428a8549000601d430c89f109b248ec455833102b2267a2a4c4d9085e028403a86190a9227c447b833b2475152628a80028a8b04c41cc852326a2010c42a894b0e9e49b205ac36506c202d21d5c3ab20711506066853f812603fa29dc001046914b619f90668a570d8c1b090e521ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1914377849701d903ae007805300fa308a058cf350772384a041c2fb05e2094c00085c103f201f404181490162308c12380b51d0619141da8e8a81630bec1788253000217040fc807d0d821b0c73d8533184631bc6388c69067202c2041c2f705e20b0417d8253000217040fc807d05d20a7c6118c2d1876020c7878ee7051a3ca2041c00105ee0ba414f8247010639fa058c24b09ae48ea041c00105663c147ef8e9d051a091c60c408180a6003c2e0800103fa003c029807d188d015e26b84fb0ad5014e00785c1000208045ca80570102130417886c305ee01ec034814b00a5018663a8c8701ae2e3a02bc00f24b217040008b95040206ac8f7843900770184027852f00020ba436086c305ee0524325829f007630bc6188c0b1856015c27d84010fda309a040c04f001e49642e0800105f60ba417882f7172a080404181ab087214bc322864b029201849128259053e033407d803b0d821b0c605808100ae054420080c68107013c00785c1000208045ca82fb05e21b043618c49189614cc9128c4509ae13ec28d87f91fae05545c14081985e30c45bf8133185501ee3f582c3038101ce1658f5a80b33224594809d1a4d003e007804f00021b1c17d86c505d21b0402c8f3f0c9a191c11a807500b601cc01d800105f60ba411a8c25181602041db83b100f6087c77792831de501ee7b092831efd01d600191611cd101ce02d80011c26382c05880831c61016e000805b1c260784705405b8002078c0f68eea80b3000417482f700ea0a7a01dc00100763bac781828f1d4900ee75f828d05223aaa007c04f00023bec7a081e105d20bdc71282010076016c14f8fb5051a003c612876301e601640399259087101ce0008efb00c2302c10f821d029d016671280011df63d040f08f1f00b201ec1358fb91f6206dc322813480b700041008e251df63d040f0805b03463e540e292591e3e06dc0398fb880b7000477d8e251e8207847bd81d300b605247ae80eb1d6d068e17882f7034649640db82c0834700041008f4122ce06dc78f8fb90566068a0e9c1490871068e00082011df63d040f082fb05e2068c3228fb104aa0f2a0e2c3b702923d720dbc6c505e21b0c17b85b9057e1ac20a7ce5f1dee3eb20a4c6c50d82163c969413583563e5471283b11ef503b674583af1d0d036e78f8f17075e3c6a05ac4cb098212ec263824712d502c60008e0b043e38a2040c1d91f31015e000808100ae3bfa040c21f043a398a030c00105f60ba41198ef70269015e1118e4a80a72e0c6258c1d01423102027ce3b00a6015c7de8061009e00040f58f0a80c3000478580571f7a38ec030925903d63e42030c0571fce3ef47a880011e1638ec79882b90ede464c0f48ec080af014c02b8e5b1fcd015e7a8808100a6000417482f700ea0a7c68982b51dc5014e71d80531f7a02c40ba80b51f2214dc0008f0b1ea200ec0f382a90b963f8c2c78f73077216247e88ee300ae0182029c0b51f22014c17882f706e20b0a05ac003016205d47a880011e161b1c17d86c505d20bdc05a8fbd0b6215a42c185850b02477c7f189ad1fa208d4146821f190502d60008f0b03d638ea058c2f105ee0afa029c2f105ee014c15f80531ea200047858e3b03ce00ec36386c509820bc43618069036601b40df81b902963e440e980b11f7a0ecc2cd8c4b183a2e0c050921081633d440008f0b1c76079c17482f70b0616148ef8fe3135a0a3461240539ea200047858e3b03ce1b1c36284c1098e014c0368f911dc602c47f38499056a122c61b8d4b036e26b41d981d30b0a3ef2058c6c50d863a52029c0531fce02c4027c04f1f2102c67988f5100023c2c71d81e70b5202c43ba80b481633cc42d480531fce3d440008f0b1c76079c01d919501623f8c007876301e602d69668ee281631b043618eb124d2396c2338f7325de3ef2029cf5100023c2c71d81e700763cc4029874900f501d600086c505d21b0417b80748103000478586c50d820a0c1468f3f1fc501d614e8f3e80e70bc417b86930582477201ec0030686081c13a908114b604bc1738f21006629647c4403185e60b9414e4027800602a4058401f800616343944009800602140404003803e278403a800302b6229a001c031004e0024349807307da27b4198801f13c2000c24884250a361fe440191230e420fac46892c902c20efc4c44009893e0022018c00907da27b4198801f13c20af401e849f0061009e004849f004e27b400f89e107da26244eb897909a600b618182cb1bf1009e004849f004e00b2050c2f922424502016c3ed13da0cc400f89e113ae272c4b384d306e5009e004849f00e627b400f89e1000612444eb84d3004e146a004c00311e600241f689ed0662007c4f08003092200b499d873110ae216438d87cb13ba0af41b784af007a12c42468417016a232201ec9ed003e27841f6800309224cec42c87cb00120cc415e84af09ae10bc90280a1115500b600f89e107da229c016912b09b2056c468402d93da053c00f89e1001226c44e5843501ae12bc4b380279ef21fe2004c3ed13da0cc400f89e10d7e000c248836306c2071425180090952076c15e851b247601cc3fc812714ba44ac4e584210836109c3eb90d520da121c23589d08013000c00f8513112e00b4013800301da007c4f0803d06ca0d9c0048169073a) (ReplayFast.packedGroup 6 0x8c4122d161122d08c619688cd060e04942f3817502e61af441f8037108a213438f843d1cea25dc143828b0f2e090412290870c7a4212072c0350ab6154c0ba81770aca05e40b980e505fe000c1918977119a22a41bd82bf11050396006887704c20d94436402f893a00bc1bb888701ca23940ba817702e608c41cc8232846305cc0bb814711820efc2f3809304622df4748899c877f0394472817523fe0e661708e51077e26821bbc49d00e3058c0ae8070805f12740ba81730732228c072802f09220efc1bb9161122e2364234891b08e23f3c1f5402f82e605dc0a383f680570d2c17f402581ee08ca00ec01d004a00bc0158e8d093613644dc437b860e0dea1ccc17502ee05cc1cc8491077e22a4456830906621294433834904aa225430c85050dd621543b2814d10c50e660bb8173028e0e6418388cc873305cc0bb814701ca12c44588491077e23d420a837711f21d9447688550f4213ec99d84390d260e6447144b182e605dc0a383bf094a05cc25888d5276612443d0876513dd051e1918146896305d40b982cf03aa0784168898b1dce3b94840897a894b05d40b984a5080a0b840ea81e123fe3c943239086893b05d41d2892f22c223f41308871124203941df88db129a1274252840506860b3c4964405880a4eca24ec15b093912960ba817704aa094c30c85768833106446f449d860a0c1c45c449b89c63a320e6c17502e605b40e681e320050efe0ba8177077d12461928e9088eb1bec3059346859b0b344b782cf12d911ae31f8256877f0d2c1df4439862a0b3c1a9441789be08aa20ac417082a23344f1849b13a63f4c4bb4417873e0b840ab8438882b278c20b88cd08d6055c20a817302ca11c444a88772282219a238c7650eb511ae20b841508d6059443b446b84be05944384469920223f421ec31d073d10e618e81651d92466220bc55b0aca1abc20b81750589105e46689e9087205843cf8851082d10e64c282cf084b4584488441793b20f344c244158a161bfa202c79f224621441f544018612207436843f7a2c222d21f9c4d71c550fb674c835287970c1c1e543eb91be15749a843db89de4a2a1e5c4fd09b20d4c746879f0f46024c89187cb028a1474066842f01fd0efe3198254877b135c28d40e582ea05dc1a480e4875f13ec37542c989e60b221d3c8510f2e091437542498496092482d43a582c6228a1cfc17902e60a72072c0e504a501c618c801d02ee05cc015807123fd0e768e184ce873305d40bc91b686f70b2c3b28f5e86f31e840b04377865e0cc447c437184e2212a166c2cd05a225fa1b2c5d51f910d8627e85090a0e373a16ac5f705aa1bdc25a84bf22d60b942f242d585c20bb48b584b90bc90a5e09991b4843f1a9c10f422f85960a5a0c4c18903ed021631986f880db06b48d3404382c6010c1738361067e296c103831705ea3c84076835505420a740c38641010a01b40b9803d03363914638922902562e2c26184c9093228dc3db8a2a80870d8419f8a5b040e0c5c8a3887905aa010c88e8195009602c40764043867e0c5c1aa82d5045e0a8c10388790b12036c31e804302aa11d206dc25901b6094a16ac36121020cfc8988207062e451c52d8355258644ec11985e703260d940db8eb5019a03840a885331c8a1c0c3068ab706e213f41bb93a10a360b5419d83330ff6297c6b2437789a204f48c0437198061af426b875517ce30145f6851b07ae10cc02b87fb05ae0c543e3912725422b5c1f986cf241a11a45f94367943610cc50c4365862e0cfc96183550c7a010e9118069008501b6035806d04a50d8e1b1836503de07b47ff436586c6422c0f88ff886c707847954361862e0bde17b800105390d4612c8ed702a10086010801701850bc63c2814285d31af426e87c48587083c2fe42b98b0645b2158c4f700710a7e35386a100650a4626c83a0851f18543f8428589f6134c38c861e803f081c8bd8253228a007c119405f80be1892116c48b077908ae183828502c1087e28686f083f349e48a041eb845608b417f41e98b5a19ac01940a5814a177c33d861683bb01ac1cf41db8816121400241d99cea0d440c141d389fa1d620e2c6630d69000e001886a8383000c80541b7800631e20d5c0031245069600190648347000c424418580061e6a0a8c003126d053e00181848293000c48f40df8006037a09ac003128104ce001883a81e7000c99f40ed80060692075c00306f10216001808481b7000c39440a58006029205ac003267902c60018782814f000c9c4408380061812040c003270d01f600180a680df000c90a40538006480a027c003239900ee00191c68067000c2b4400f800600ca006c2f70d860bc4029800d009e0204007807d0b8200040fc81ab23de00ec158404f857e01ba006c04f0102003c02980b10106167403e800103564c1400683bb1e7a00147d2857324a5003600085c103f20bdc17882c1001a384a058c00100a6003c2e0808103f201f421780b11c1e0ee401d8f12816310bc0008053001e170404081f905ee0bc4160807d01b602d401d80b081b70004029800f0b8207e4217808100fa38d41dc803b1ed502d600085c103f201f42f940839e360eec707404f8102014c00785c1009e000417d86c505e207e4129808301d602d473d824b1e4e1914377849701b502d63628247016a)) (q (ReplayFast.packedGroup 6 0x81c095835106924b2c11883750cce02c41bb8032817302e40074579824215de91c80148ae718442ff80328ae30c64722456f86123d0c9d9456d8892194a2b5c2bb0cd63b6a2b4cf4302c1159e186813a8043008490b43f586d60fd22afc55f1a69159605a8f7c8ac7174c9cb455f8cea37522acc70126b514d627e85588a5714ac29a455d8c660d2c1038ecd2585156e3a7911e8ab313e45f545518d8a46aa2a3c109001d11a60ca8032800f001c234443d800e10f20ecc00703b1005600380148a87001c38b453d800e1c1a008c007002114de00387da8a6b001c3ee452d800e1ec2295c0070e25148e003870c86a30d24095860d063a081c3c992c310f2122405e80b114b60d42285c60d12ad131e103834902561b0c28880850c6637ac17f91510cd60aec35a44bb9e8e1fea1d2c0b50749123627d843307ae450406b8621230d006e00d8464878302c412c43a38866188490d435fa6fa11ba1aec0d722550ade19d86bf024e448c42882b70f2d0d6e10383432102394443c8489037602d21acc31b1d010b76272874d108a149441f42d989c60cec24d8f0724010b5e1768cb883cf1bec1c341b58b721542003c1b50a46131c26c812506be0d744e484f92542001c35e86fb13c9001e29184c709b20d7c1ae8125254206d4003835b0442142c7c7852b07824c1a009c74d0ff221140c18e2f0a39001e47880070a46131c26c852d0d7a2792003c007093e004a003c0070df606d2005c4a31f99001e0098483098e13f429184d906b614b428d850b0a560b7416c8f8f0ff63f9452e83c10e9e3f3409c8f090016001c7a78e3907ee079c3a28534836b15644f5401393b60d642338523098e136429682d909fa146c3fd874f02720b7452e87f90fc615642a38013000e0d7c2a1835b09761234349869d106e20f48ce872d022627ac4c3853713320b5c16882c5122614d40d981b51c3612a41d143598a46131c26c852d05b213f428d87fb0e9e04e43f087f90fc61b242ac854706be150c1ad89db0976123434e8837233a20cc1ac8f6313a90d6629184c709b2151c1ac8013000e0d7c29e81130cee11ca29bc4eb06b21bf429b847f1ee1156626384fb0a4613641af835d0d7e0494950455389d6013c36b4551a2f201ac06c453b8cde4cc229bc31b0dfa1b6a281c3070236140c17841e98c5607a21c4c32707860b241c48414843f18bc10f44c7898e277a297c6ab010914b61af835d024e13f4950452b892e3e3a294c34d22e9149e27c84288a47233c0ad88a485b71fec1de42d786be0d7428d82db0ff20b6416b87d68a170d641af835d1ee23db495042db86be0d7412082db05ba4a82282c6331fc113769a8841b11bd132e1ef8032898f0594452448f8a06123a261c2750e75130618493b289770d7c1ad848f8236123c3f487610f5512e60c585d3040112c67d19256884b19fc019441982a2052a114d20d063e08a476943ef954610cc55543b98a46432a1d2c20705c609ec11a91450096003a1cfc343035a3e6a166c2cd21ce0eb487b42cd87720ecc86e429f87de2b1214bd12310a21062146c34326bd097669b8dd70cea3782109c4fb09fa2fda0f5c60d22b9007e0669148803b007400f412d803a04b20e7c01d0519073600e82968383007414f403d803a00f2013c01d004d069600e81c0834700741094185803a06920bbc01d034505d600e818482a300740a84133803a04ca079c01d01e503ae00e80ea816b007405a40b1803a02c2053c01d014d020e00e808281030074040407d803a01f20b9c01d0ffd013e00e804e8077007401d4033803a00ca007c01d001d016e0f5819c803b00742588163039e05dc212817502e64ebc0e6805b228e0b341a1825c839f0e7c0bbc2e1074a05d421281731e4a073c0bb864104aa0972258c3a5110d073e212817502e6073c212817502e612c200ec01d08490976212825d003b098c00e425d884a254412e801c89674db429490ff077240ca258d0ab211a074480b44a590a24cac208449d83161e22238c193036d11a6081805d0e0d10f602e807f0e1d10e627083d709651056193922687fb160c2c086d687f30e1494a83fd07f211dc26743f782060ad409043ef95b2187c568412d825a01f417343bf866213ec7ed43b58ea2102a1ccc3430d8a45ec363820704a6014c3038488803f0d0c103825303721b04192801f00fa04b47c2401f864a1b041a1820705ce46ac00f428b8516056c51d41eb800207aa16ac12b1c7903e61da80f883d31bec16a417982f207a2042c34b01090106190804086f713bc942413585da04d21bbc601104103ae3c980ea86cb0c7c75341c38d86070a17ac2f51cad0bee1759212826b0bec09a428d8a1a0a7c37a428b89b22bba144c32704931bec36e42479ef22b7a122c4d7147a135c26c815b15e1090e10387f484830fbc28d414784f648aa072c3250c2a4c42038c0b71be5007624e8071003900be1249069048e42ea00ec02f093a05dc0b980e523fe08dc88e8301064a0c8c4cb89770126233420a8965065a098445180b7003a0914092809302ea05cc35e81830e9a1d5c427880505120a343cb8241048603dc82b40e5805e12744cb80e505c205dc0b982330126179c30588a302ee05cc0a388cd16fa25a4130824484631b0483d40e58bce182c07289650c1605cc0bb814704c2) (q (ReplayFast.packedGroup 6 0x28722e6c0350b9a0b9a374c0a115511b8e3fd855ba24e156a2f5c5eb03a900b6371801102aa00b2371c57100211b3653080d71551075e5309141155106f60de90ab03ae405a0dec1ed0379156e991855a8d63284c7b189f2883f426c20f823483c707c40f190a08c2718347d945a189f24c6a264d16b0db213ac9c14281840e488414085a109920bfa2d0c499094616822fbc1b9074a002417f4401840e184c0d780b104fe1002211c1bb084517ce3678be68b9b179c4af43a584fa06ec1d24159948205622d4c3330bbd169625a92648a93143471344698472194c10591d088471ab41624407830e00c489d43b989ae13645bb439b894611220eac5f303da0752002d2330009077e1dc8549202e077c855437780d207fa11dd1230ff2210a0eac1d5201106f60ea900c83270c3c1868b4c80230044545412381ae177a037c50f075501ae286935a805b287c0168aba8023004428a816900d61ac4103831d08c2143c1d5819320a201ba035c011252606f403586930dd101ae35880110a2a01bc3068529094606f424f81690a1e4a4c18e823b024616940358499096e13142d48fcd196a101c049842f095e1fec3a79201140d01ae251925900d6454c9258e7880d7496415082eb22ea01ac8c78549140e0e5c55d423b8d621454008816909460034037860d037a127c287856125261c14277908f0cfa1a0c1bb8499098a08ec93491c122be10bc04984af0ff21fec428874f24022aec50282f913f108ee211823b01de3f3423443778946183429c837707360f8407784228a3f0b3c66a4469815a457a211c461063a45d420082ed22690dde3068033231a0ddc00b86450a3d06f628a80110d6201bc24f81690a1e0c74261880d037a1b8c11884a30b9a14a421182f304f211a40e081951dd23c9451d4469863a214c3178469046908c61058e0c80df127c28a801102d21ac4230850f0ac20c7403782070f260d241d5823110f21a24524406f8a2a128c2248011252601bc34981fb157601bc008851509461ac400686fd02d101be008851509461ac41c08169252601bc3cc8ce123662abc55d82bd0d9a41dc86490e5056a17da366c31d0a2a1c143058ce1252612bc3fc87fb0e9e2aec35f82bd0d9a049418383972402024c11c82030f2e0ab453e46cda5261b345024529863a1f62037c6b10022145423081690a52214c00c921d0c5e01ba37ec1bd0ac205a418e8529069a1a84353801912c2487c179819500051bde53b843714f11bbe5528433155908ee18e829d04760bac8ba46e983f62aea037c1bd069a143c18e88530c5601ba372c33106562f22238c47104651b8e287834d0df61bd40658e7d0c56070236bc4ef03491b3e27c83d7086610a2366c9f90746280a358c4a30d622aa421a8a968d97285c21a8a1a8d77280421a8a048d7329a421a8a6c8d6329bc0088a07093e12bc3fd874f1ec62aba297c50d0a5d1a7e5e88baf1ec62b2234ec4d709b22d3234bc4d909a62d1a345cf631a2d19e61bf80bd081519de6c68d1f1ec62d3a32fc4d909a62daa118c325069208c424885950cbe45d233acd3f1bba3d8c5bd46259a7a18946ed466d9f9a08da335cf430ff5173624b85cc8a3f4a5428f466789b213545ae465f8096487232ecaaf0c773d8c50346259ec62de2311ce2b14fd18163fd88030e4215ba300c75b22461e7c2b745c58b8a2aca2ffcfd3157117864ff8f6314cd17165058a731fa62af22d1ca01152a29a47e98a988acb0b8495a437185960dc2200c5a3015a003a008c49f0022053420084c30bfa11d42d385c50a351006008814d064610047118a9f0aca17822fec4fd09f2286a2fbca7706d629e2200c01108ea169c200402b8d86081c01545c58b8a1fea05cc3230171100653e8a8b155e29bc2008ab88be7404c0eb90a68bd7193473c45e195162aa450f835d14c1177e27e8fca8b9b214c98280d88b9717fc92f84148b8f17840474597830e4472037c239046e06540c9803300de45d422f9368839f346c6cc86751b1106f61a685fb0c0e07040e7863d10a5004655d849f002100b62e58aa8802302fc54f8a8b002205340de802d14fa165c5308a9f07421fe442882f9155100b61d082a9005a29bc18185c8837b053405f8a9f07421fe400884f30b8e1f242c080bf1552287c0de85cb814229822e4c3310ff2240c40145b989f22ab2008c0bf08fa120c0a6925d0b72146c3fc87fb1006448c8938721143e2aec780805d10a24d4454580111571171e1918461017117168938ab90b8729bc30f8aae8b8310cc8a445b9a4ba146c3fc9123143e44ac46f8a8e8b530a7474282a28b47168c00745a789ae134c55845a5947e289c5168a33145e091431084352435108e4ad8a4108be126220cd37301f2108c86a43ab86921062166c2cd0755168e03792448b43496498291508adb117c33641bd90a24d4430c91230a2a182c1f581bd0946492c2b6459d830e45da2cdc4d509a636da039c30300e500b65dc802d178902e609e80ab0171165e1918129040e0d0c2a8860b092210542c8868e8b2b182c8a2401190a21044891852107e64274260865d0aea3bc4008458f9aee35bc30f8d148b03182c20a457f840e08ca200c2cb0cea10022b2c2070a1a0d2c31980850d421a9c2b2457b8266047a1bac1ad1ff908c684784910b220c9430491450096) (ReplayFast.packedGroup 6 0x378c5ba8bff1bae341c26d850909be49dc3a687d50fcb098c63447e387fa341a25bcd93096e36fa3eec25f1b2505ce572840b02e61bd23edc609087e1f4a3c0c6fb03d2088406585b30aa5013e37d81e90f02013a3ecc26304be30823eac33b2246214446f80cd26d638147d547d3804e1dd23e8c0a11afd1efe10b87968f6f0dfc204477786fe0fe23bac40b081a0dfc1f0800e8af304342bc4691869e189a31bcd5d0f56377a313c7b71a6d183e30786d68a53182c31b81530a521f3a27fc4b7045e1bc468386270c161bec0f48387072a12d469b80810c5e13fa313c6270f7a373c8a0875b0e9e138c1308093080e31b2313cd39014234c2117c4b70d22189c11786f08e1f1c3c5ff422f872a19bc1c384eb1aba08bc6eb462785061a447dd84b702b6189c31a47078f161e1c10187748c4f1bec4458303064a182c09f8b750936189c049879f0f4208dc11c874f0f1605ec1018f630e0e0adc6ae47079abe376414a84eb0cde17b2348c4b70e0e054c5ff838709d60e543bb87bf0d22342c1308c6c8eef0e1c2758283072a497c30587768d230a0c25c868f0cc61a446f147078e0e18d23e7cba704c22e22383c7070f7f341c3dec0a11b991c1e37d8de289eb0bac179827901b512de66584b70e0e18d4378809d09ea0b646ae47b985b2344227ac6f108de1d3489184f50f56378c3918dde89eb11bc3a69123065e357c37d84f504c630e227ad35b09ea0514066873306ae0b9401dc1e9023e4d6c25a803a8e0f12dc38387af99961bc40a98bff08de098c3a68c6922463e7a383c3fd1bc51bc60ad8b748c6f054c5db463582a62ffa27fc7af0de112de665847d84be341a027c1e90df6154c027860309fe029a10fc6fb043e12da108c1e90df611f434886a9042112f66948f631b690b5e8a08dae83d71c1c0f5419588c207aa0a7c2f305ad03b61928207046a45141a586c314b6065407686370c6a053c25e81a4831306b47c981890df91ede8668c688313038c0708189001d1dd6192877483d7081c0f547b3868e4baa2cec52325f107ae2ce81ea8f6337b40074627a7660d4c1968ba689ff04cc94f44db9a6e04446eb435586aa044a0b8c16f02e21e5a00ac627002910c627f936487eb136c1eb843107e91ebe2d6865086b70c741ad47ad852e1d323d4c17d208507760ee923c8f3b11bc7bc874c8f370c6474043fd8df60ff23c7c6fb0e1d1be609986f88f130b2c28144e389c6480236fc3430aa116d619286df1df23cba0eec1dd0b6a496412b478582060762015c129064600aa3c1c4d7213911f637d81e908fa1e062a5878084231a8c09980a704211e0631781cc8eff2c4c12f8afe8e1f032c317862b0442182c1ca83930aa6198c387868e8efb32642378b4287fb07a4319935b0af612d430183fd0ca11dde348870f02651dd611a8f690dbd1dce02580ec8e1f16442c1870e8abb0e442ae472d896a0212229c7ab19210e4e37d839503d2088406585b301010e46361834b14b6081c18e8357264e0384096807d0bb606aa091c43302450b56106872c830b06b4193826904ae1ccc1078184834f0c7410381a705a9026e1c9839108a6026a3b6c66f07e51dae2b582548ed310cc58a47678cae194c30587048ecb0f34563476399d6366c17c8d808ec30f345e2475989ee13e46e54621975218845f6475185ba0c2454882b7043220fa3a4c4490cad1d0e9b18a288e7b18f40d2473b831a0802152c08105491cd618385c88e6718c4761472d8686481a394c0e101c6003a03cc00100f11c9e57c9345167d1c9660880128e471bec035471b959e2fbc0328b9687c70f8c5a7401d803a03dc2ca4013862a135400945598a1a1562373c4fb24821b9a38cc43708662a4a38bc4370866369a38acabd268a29521e3c4f90f9e0f1a389c4f909f62fc2334c6070cd11c3e11b80fd0cb11c363438ede8e17020449447098e2a0052200cd0f080230122c6c4f9078d0e8e26a83a28a070ccc28144398d7a10e202dc58d00b50f1e26a83c68b4310cc2d0437586860dd2383c31d266d08a6179822883270c0c0c946e5865e1b922cac3250b291bfe0088ab48dfb081c134406d868601b21f6c30707d90bc619782f0814b1624052403d863a00f22fbd20b164917b6192860b0dbd17a6196832f1751168e1968331065e2eaa295c4d70a5512de37d81e9096d14ae1848240896f0c8423e8081096e1b6430180a7038224a2244c4d9060e090223ec32101021b6a200d1411ba50f8e2378ca68137060c41f809b012e17a42f6852a830b0614027863d08290d568b78014850313e427e8bce82470cdc0914243961a01cc585421186421a0c36c41eb80fa44ea0cfd24105f102f65428433150d02b61f1821080c741c4028402da24a064c68e4023994a04ea008c011063200b419f8355002200b419f820706321c040aa847d03d618340568489046a3b34320802300f2018c90b83771cf228fc7288a0c80f3081c2fb402382aa07ac103833f1d9a190432280bd0632183411a84890086008c8d7825103fe067c3a8854f0b4a0a02011c6410c8a07ac05e8319040e183411a84890486010c381833f00c610043a8802322ce0bfc1e9849f00f2168a23ec0110e0611f4016870102aa497419f820702ba2aec37e851d0ff23f5c50f46fd87de0d9c7ba8a068047008c75a46b18d62)))) (q (q (ReplayFast.packedGroup 6 0x2d146c1898f0e9e32942c846b789fa36048a091230ff22a2c0ad884316951a6617682e126261bfa0c3c2d7030e09ba31bc4690dfd061e31b8ab517a6098412f8b87030e2e6a31bc49f0c6d1a0626b84d915b118de31b8bd68ce318e42d586588c6f18dc21f82d3094611a2327c25f172d18de0088a108b7313642698ad085b71df46b342d384be2e7a139c5910e9e0b6a137c05f19ad086e18e85b8823b0cbc18484fd024e135c35e82b10a5629743fc87fb04c6046c08b912705a60fcc3c187910ce20864139410d89b20cbc27e87f90ff6448c3a78521028a445c900810f021a10f202fc11d00be0b5c5d48163062e057458c821b18fa1bfc27e84d704de146a10dc317043509be3fc87fb2246100c3d5827519bd086e18984fd024e135c35e851b0ff61d3c893840302761b4c13782750436295c1998786823b017c16b8ba919d60c2419784fd024e135c35e851b0a561fec3e5874f224e0fcc3c1866f023a2c642ee852518f9047618f872b266209bc66f82df059e0864611811d18f9177618e84fd0b73135c371851a8b2301743c2813880bf017c0b18a608aef13f489188511de214840a293511d1a08ac08a841b0b21017e16b85771752017c6864355807e0d5202fcceb1a0a017c26a84d319f60e4c681405f865e13f4093912b14ba017408d8cdf042201046878d030d7e0af491d844d0d324a8404385dd0842017a2bbc2d71752343427e8483093e087c4b18ceb1a06343c19784d3057a146c8958a5d0ff601743a78a6102b62c6424491172402040c1fb810f00fe15da2dac4d909a62c5a2bcc31124da025409c803f0af1164601f843c8a53108421844ff86421b72271d26f100a2bda16bc15305ad137e0da929110a5132e3fd82b085af055416b8a8a896f1bec3d343f986fa0fe223ec18f23050b5e0a982d688d302dc30691fb00e10e4e1908392882b097c5804187830e01c2202c25f160d0ed627d84f916d10e4e3428e9a85af0b5c53043738e9e449c292878285af29bc16b8379029a4a4c196839315520dcc55d438789f616e216bc14d15720b5c1bcc25f14a10b5e18e86ff05ae281a177c69b079a1f9c3a042d78ab61fec1b74295887e02dc30683b500e10a4e380863305dd053e35486a30106053a117c13504a9082627286bd05ba00dc7db8e8c833310fc0cc41f78b1219420bdd34b20e219420a7c40b23520df426540f184ba434a03ec6110d021052005c00b064a0e1c370860b00fa02dc8478071262610fc8a282ed04164b04078920b1c0202047e685cf134a11a430c85b7234e054c07f8e79019a128c61c8b89269a3192078c00b00fa01c4305843f016e0c949898209211e05ec337914525120e1c0ad80ff02a6033444c80f11f76364c5ba8161060e1e7c3d091230f16237c5db8295178503c617682f3057d01f60b18d9302a62ffc005807d029e1654049920b01e2128c3788dbf1bae37346d483f50ea6138a078c3870a12002c03e814f02b6054c56a85950126482c35f86f11b7e375c6e68ddf089a03c4271414f9b2601f423e815300161f243e7407d801601f42ca8093003a3eec0a9814f09d6364c0ad8ad517fe0e1c198815b045e07dc1c383310016182c35f830304e21c1c1bc86f0845f2cec24d8d4e829f002c03e8153003a3eec2ca8093092205ec6c98bff02b60e1c0a781f796561ee4694414f86061bc46eb8d5d04e20a4a03ec153029e364c03e84ff19f20984628407d82a6053c03e838703ee1d6c3a784b70c9e137a0a7cbd5045e2f9203ec00b029e0e1c0a9840503ee1d6c3af874f10b212dc70a807c83ef0e1c46f82d703ed01f6162827b00f9137e1c3841110b21d7c16b8d7f0dda33a216bc4ff05ae33e20a7c00b0c160c9411c800b0972082c25e81b3070e054c20284b7029e1d3225ec03300ea443a25bc15b096e13fc25e8b5a845f08bc5db41b389d619ec2f6407d836601f2202c40517a912de6c38d191ec62d22252c4eb0b69108e11b82390b220bb435b4387870e058c6c9438780160c943e88de3069e002c37d8387096a4d6c211847d89fe36fa211c00b0df61c3a202c34f00162f94117852883ef35fc06b8ce88017332c0a984b72512364c378863717fe002c3ea831108fa07dc19084b71d3619f43418609087e02c416186530dae17442d889a90809002e3ea81f7096e182477c8423001634040508dc6801707dc25b84230faa0c843048ef9087e137c00587d888470c8474d867d0d061824058842305861b5a005c27508c237b4252874d2402024c205800b05391296891814f094a237c0d980cd004e491400746378faa2ffc3de8f19082221643af86368f7b1f540fb87bd1a0e387c3f247d583ee0c8425b87d18492378a25bc163096d0a9619082fb05491bce01d85bb04ad105e3e88d9683ef332c69b816302a6364c0fb8fbb082e056c5ba8d5d17fe140c24f8dde8c9f127c78c45538c121bec0f482490aa60b8431786f30b5a193a0fbc15303ed1ebe27587da83ef105c027830b09d61f746c98bff1a0e378c3d78dbf0c1210fc0fb8691080a06e413d87d289b703849c541f7887e06b47c9939703ee1f4c2e98017034109ee13d845c882f058c69b81531b261f8c3ea8fbb02b62dd46eb8de309b6105a3f1c7dd0df61f543788d5d17fe375c683806b222a377a3eacd3702a61f740ad87e31b26) (ReplayFast.packedGroup 6 0x6bc235450f8ff61d3c3fc88510fba282c1e689fc8933036c2d785bd08bf0d24287917508c2127c0378eb122a6063425191c50932117c3448ee9040116f63ac8ab516da11ca2d7ca3b02aa29441318a8a8b4b10bc33784a908fe4a4c35d851b0ff6201c3a785e71e761f7229bcab50eb211ca0dec1bd038e16c424581ef03e2405a159c2b32212459c38641e1911e128c51d924b03bd036e19080db04ea48ac0dd87e6829735e41e68d4081b7052c0f08ab50d6613dc2d2853706923be434282a722fa0ffc301881105e6036a22cc4591569169619084ff1d36120430486830cfa02c421d864d058607749c986d683c30c8436083490a1e45d423083ab01d20a9c6f690b90cfa0bcc3e88e95036209442518075231e029c24c84c50bc9052e0aa814b03c202f417a8a3a8a7313dc9499385070d14de5ac847388b2146a0f0c1e1156a116425743e387c635e222cc7f910a22aec1c3c3cd14f907b63fc88510fd1052e0f08ab506420d2428a8e9b09020e4c304866f0cfa02c416186d703da10bc51d8aaf049e0da425685cf0295093e26982b1089a1fba0a5c5a507a6102c0a585bd11263c920f6c60906423a6c33e848101620b0c36b8515072613fc0f084ad147610ec12741e183c2128c8d981e109460e6c230806f018e127c1c08051032e0e1c0ea81ed202607c486341ed83de07b481741d58bae16c40ea439b8fb612bc3fd874f1462305a1c3c515073507861908e9b0692143c2778609090219f405882c3006607841c3444b9e4a1f6a1c3c6530b5a16c42d7825509320bcc2628ea70819093e32985b10bd507861908e9b0cfa13fc0aa842f0c9a07843498e951cf212bc3fc8851070e28b499d8a3e83c313fc326843b085e0c8474d867d090202c416180330cde1824277846100de0d248ba80cd093e143c3608155025612bc3fc87fb0f9a1d3c22c9167049e126417f82990896024c0268473252614dc157924303c207bc7ff4537940248045414473895e1fec3a78c17252649b44fa444b889612bc3fd87e1196a0da49498473155d116673c85bf071614e41ea852714650ace3599109216a43241598a7c85eb098c528401b86421b0417a84cf00363b121eec7271669021e093851b0ff2448c3fd833b24760af446f8f0100ce17642cf8695090e14dc9508421010e0f721bec63309d214348de86a10d4e020c3f981c10d0e0df422c460f89f2118c2978bbe8a6b1d3c27c91ea826f2ccc3f58c90815313649be81368123083407083e101520242231c4f70a6906ae0ff8201035e002439d81ff001e06dc0d581b11d7a04d4231870a8903152c2a6860e823307bc0f6901d206a3fcc08c9036818b3f5c0628b8088b713a41bf880f0902116c041478d8f1a1fea3acc4fb0eb120466568150901f0dfc75c8eec901b06bc0ff448ba21a43dc245907883c7078c70845ab84ae094c2d5813482eb1ccc18f847d04a6096431680530d0e05d2405c4872541201e3fd912723ce2ae223ec2f308fa04d23ffc3170c8243e412b82f3041e16c48ef80328d070c843048e9b09de1a0c33e80b10586194c2e881a48feb18cc318863d0dae1c123f8d29715311fae18884d902711c3683b848b21e91096150870d08491fa651583cd147d1f9e1a4812b1d7a020415047e383761eea366c6cd15551f6e28a87da8fbb060c9368a528fb728e451747d984a2348444747d181d2039c1a4812b04021f440ff47d5836244a23e8c24f031a06aa3e7c3171e651ef621f83210c123a6c341867d01620b0c12b86530b6202022edc207063a176a3dcc20d2489142e05b850a8d6f281c0328ab884771fec3a7846f173d061e0c381630d6e061c0ae8a0709fa08ec0eb46cd886a2a6235bc18705ae0b4e0b18a1e833f13ec21a819e830f0b4c13782d7030e1adc36684d502463722366cab50d9a2fec12f8b9b02b62b4c371858d17d51b3612f8b9b0f9209845c346b785a609bc0c382d717a613540918d7c830f0b4c0c38dba8c6f1b346c1455b96ae02845b042d385a61adc137855b0c6e1ef43dc84d5024613f426a8dd116ca1b8c130851d18b610dc3ca8da48f7b087c3dc87c909aa048c130833703ca31723dcc4d502461e0a387c4fd0a361fe414b91d28c6f18dc0ad83788ab70b4c35b826f030e1c3c3dc855a8f17097c659455b84de1e2c18e9181066e13f49d0851b01ae1fec6d9855b16ad1e2e3c5826e8f73087c3c3cdc5014236c2387c15b15411b365a28065193509ce18a84fd274209cc52e46b784de1adc169463782b61bfa169c2d704de061c31b870f0d9a1e1c1698ad70dc61e462c68bec8dc70c743714787830e0b5c5f347858f2a09845c5470f9806087c378cbe7180a0e8c5f646cd82b6004450a463785ae2f5a0c3c637030e09bc3788ab502b62ad46e491410f0e098430680b71c02319a31bc26f030e1bc438786cd0f0a1bfc21f84a3093e18da3c5c78722821e0a3c3c4fd22461fe412f884316091e1624f8740880b135c26c84048e832db4895825f01ae32fa366c70f093e056c2d386cd22551c3e10f83930e1e1df43a0478384be32fa3bec4d909a62dbc0508b628e83087c89580cd0e8210fc3a980b701fd1d4e12f912b01ae0cdc0f28cc08e8300441bc470f82b62aa40508aba8e0f35ec0508d8c8de3061c35b826e8ddb1a7419b84fd2742146c52e80d70ff6)) (q (ReplayFast.packedGroup 6 0x1d3c1888197002d005627e851b0ff61fe40938a5d2742019c3cb805d0029067628d819b8ff61d3c89381978a4a1b4a097c6331aea10fc3f98ae50ca6102c0428585026607048b8401796da2ae409784fd0a360c443fc832f2256098c0668017032e35847bc8f9718e5065e2e48de6802f0d2c319811906ae136c12b82f305ca24cc0188017035e256c332818d0a8d04be0b18d98823309d49d080cd25920d5c1728a4081d31c043e740dd8642014474091b081b7135c26c8b06818b01445cf40c180a246c205dc11b05e1027e12b841d0cad005e76280170541022e27e871280df04bc16a401b813e014428a80db02ee006c799815d0e06022c24f84a901d22ff455a86b303ba45f403782f312663b1433790e90ffe02ec060836f0d7612ba060c7f90ff6448c06086bb0d96100c3d58a7e81831ff43e0845f24860abc0f79037045a3fda05dca3d0fb64a5c4fa406f8a2a014406d8f330e060cfc05d806f1dd2190472685d680df003428a805101b63ccc0ae833f06c639e40cd82ff053201bc3188645038e030472a929305661fe43fd912310a21d3c0f98a0f08321eac53b406f91fe01bc12c40bb848a146c3fc8851147e0f347eb8b808117145402880db00363ccc381833f02ee027c05d84a301163ba432085d701ba454c499408b8a2a014406d833f02ba3ccc38180c506c639e428c808b05e624cc7628017a2a6005c0e3408b80a2037431886450c7a071c060840b0116287c3fc87fb1fae2a948938714818b2db40288b8d147a1f6c28d87f90ff628fc06282f30806281a062c05101ba186406240dd91fe09642a5915321d20b1a05dc01b0a2a014406d8f330e0605745b68177013e2ff42398ab481172a7c159401b8a2a01440b480bb05920d9413b827905e60bac78a84f30ac2036c0bb809f0036128c1c4808b268e180c05380dd0162462c12a85b103c60b34623408b9d9a18c4316873c803713cc232801b09fe3c4477e401b8a2a144c766801b27221fd404540bb8a2a01440b480db02ee027c05d8ed30452127c25480e905d609e408c8ee90bae02c472641198d6614543828197188e078c0f882990231065e0ee82cc8177145402880db02ee027c05d8ee9033a005c0cb84a30bae155c8a986310b62256c49982eb04a9065e28a8705156a1acc2568197079206f20cecec5033a453a05dc51500a2036c0b4809f02ee06dc25181d50e0a15840e28c471cf2078c0f881e1017618c40e3801726b2046205dc6570ca2112405d934e83c3290413c8e9483ab0f0c70441c5801a0b3425984950926112427880bb073a04f20dbc5150e0a2ad435981971cf207c48b381ef0915065e55a8bfd048a07b428d4177868609d49649343245606ec99888151d46198c000800901bd036e18f8834813f036c04f40e988fe382206dc3210df6047c01d85bb0b5a077c51d409f80a2145404f804502d1027e319834b063e027c06d83651d463b4c09e916d0e59036e17982fb1d9a48348a9409f8c660d2c99882a312660d5c47f806fa1d24b12028c153029a027c06c85110d8604ac06d81f700de1aac13a922b04a2032c07482a302ee1a1c23f8479102204cc1ef80c700a105de28a84ad0daa0ae40cb865281d3036c04f80d900de09d49158251019607dc0748ee90c8e04cc3f9817681d3027c03781d5053609d466d851901b6145406c922b04a20c0407481f70d56137c35481b70952204422d918108920acc32987fb0bce449c3698a99236610620dbc06f04ea336c28c809f01b2036c28a81f70d5603a426f84ad07a6065e21d817783c22a82037c09f01b607dc288834902ee01bc0cb82a70cc61ad473287d4832f07dc06c80e901ce05440db88112556290435a82e51bd501be24f806f054e45b415c87a482ef027c0bb80311c6d05de04f81f70a220d240bb822f1cca07140cb422f813e03643ec8e791475065e4998e3682ef027c06c87d903ee0d2403786a10d4e065c0bb822e8567146c25784f90e322a720fbc5110109075613a81c281b73c7404fc14d01b6055428a870503aa09d491581bb0f321a4c66d81f726620c0415987590d5e153c1c0809f09520f445b6851b0ff21fec42891270736145438286550c320cd455d439b8bce1b4c55e923715190e060ea80db02aa145438281f704ea336c151922b03761e6428c82b30d5e153c0ce838108b612a4224919f0cb10e0684a85150d5e1a4c5b684ad07a610bc21d919f0a2a1c1432886190dce2aea0f8d01703e2432a159c2a304ea48ac0dd8cdb0f320d2428a9175094601bc3528251032e175c2fc803283ef09d491581bb19b61e6433187bb0962128c24f8251249607dc8b641d581b607542049181018e14dc24f84a300de0e048d241f38dde0f3437b41e18d6e29420eac1e101b6055428a870508120a8c0f9844903aa0acc0cb806e83e74604251853683ab1454224839b2366432481981d503e643fa0f0c0db02aa14543828409069211641599175093e454c0f042b3956a1acc15985390ddd116628a842f089212bc251845888bf1fc4500440f9ab60f346ee44098b5e036c1a48409054e01bc35985bd195a45f41518811031e117c207880d001d117e0fa85aa80df1184037440f841a0f02204c49909d232b406d85af08be1d6455a847f0b4a12bc949850f0126469440883ab0f7212fc007840f0812) (q (ReplayFast.packedGroup 6 0x52e00d815b02c62d2c00d816309fa005c0d28ca30296366426c801b09fa063c00b414b89b2058c1c984b70a361fe43fd88510e9e11bc0a58d7083571d3c06e418f8a360194188816308ce0a0c3fc87fb22461d3c893813b02721b443698099012a19bc2f380e912660cec1998d411a9213a421f9327195a1f4a0bbc06d0d820c843d38ef9096e0ffc31e86470c061acc17584db035505d689182dc827b036c27e828308ce146c06d9125065e13f43fc87fb22461d3c290814519a204564a2859081d305140a1805d0206044c39f853d12fa046c4c940dda2461af4093814502e21642036c275035a3e4c9a190b9001e038410682688037037400d806d09ae2ae2036c4fd0a35006e08a832f01d2069455a8017003601b418f80dd09fa1fe43fd9123224e1eac0a280cd0e6604f41ab86b322fa05d4175872b0cde0fcc53f411581d2057406e84fd022a146c26b8d98822b03a40d28ab5003601b40ae87f922461eac6a340e980a2145420980510a2a05a406e81a5156a006c074811509ae13645bd8e1f19762cfa08ac0e9067e0c5c06e81a5156a06c408a801b09fa005c28e842f02ee211455c926f062619bc36982a3054224cc2f3818f04f202c432981d983ea09520bbd12302ee387c3d58d628363045400d87f90ff6448c89381a5156a1eac70f8d470036037400b80e902ee06c400d80dd002e0c5c0748177157a49bc3379331150106c626b8abc834b127c00b4177867e0c5c42891231fae0fac0d8813c822b037427e80db0a36037400d8283002e387c66887fb0e9e1fe489184fd08ce29141998143028a2c144a2805d022a0762036c31f00da000440a413d88fa19fc49940dd802e03749068685003637d41ff893305d609e41c99185078101be5e38c07079a2fea036c31f04ea3e4c03793431d5a003a00bc01702b601b408cc051143d01b600b815b00d903061998c0c80db005c0f0831f00a2145400d815d00da134409e859b0b4e0c7c12486090dba3a6c341867d0c8a0fec28982c32376069423291af0e6501b600b801b03c22ad418f8051018207bc08c84f102ee04f41a5863304923b341798933148219bc03684fd0a361fec8938622823307b40bb8a5103c22ad406081ef065e13f428d81190ff629e48a58a7e83db005c18f805103da05de0f08017156a03040f784fd063e146c3fc885102ee0e1c54041ef865e30320f6c2c9037a3c4490b41e183c2134c55741e18036387c52880c1060a0cbc27e851b2256297412080cd03c229f43fc832f024e0aac0ea8ab906ae1af479b41e19c3e0c143918a7d03ab172455d41c589a6293a0dbc15d1b15030600b815d1515005e06080c50182005c582809f86b213f419084d90a361fe489181c50c661bec39182110076047c2d685bb013e06da0e2c4fd09b2146c1ac8321038a328c0a381e1192d071627e84d90a361fec3a787f922460d642418ca32256148488b9201028e0174081803f00fe04843a389450a45051e18385c919a50306060814700a22b5a0a3c051018216e400b81d500a207bc0a38c0503da0a420a3c05103de0c84360860909023a6c33e80b1058602040e28bfd0a3607c43fd827506864d0c037881503761d3c160814724da1a4c8d1809303f6102c21f8a22838b0c8474d84810cfa02c4161808103de1c4c0e281f186b21b9424491430d0610fc50f41ef8642092439184630a3607b63fd874f08de2f9a0eac35917ad065e1698bd6821b13f428d81fb0ff22dcc1f48b40818303045b580c1021a0c1427e80170642134c01c912b0ff203340de8b790b923de459e410d802e0d645a540c1821a065c0608d591c3e098c63040c1832e043400b832109b207540608dda83ab18cc37d9287007616ec2d6809e838f136427e851b225607ec3fc87fb019a448c3a7846f03aa1eac6de410d832e005c11f8067038d030635f832f062213641ac84fd024e08fc2e4816f0a3a1d343cf842f24da4ecc0498217018203fc066873111be0ab474f40678d7e0cbc18884d909fa049c28d912b247629743fc87fb0b9201743a780670af214a408641c789b213f4190851b22561fec066874f08de06f40e341e184ea0d0c99892c90fc60afa0eaca810f7a354a0e3cabb0f7a37120dec6330df61bcc9434197802e065c1ac8d88832f065c00b833b09b20d6427e851b27421fec066874f15161ef48b94197802e065c26c835909fa0c8428d8a8f0ff61d3c93683e3037a024c3048481087e13bc74d80cd08161a0c206866f0cfa4e841b4851907be02c4199824f054a35246c881c58d5a4b220deca8f0f7a0f8a0cbc4d909fa0c8412480e90a361fec3a7846f1ae905be27e84d90b921474197857702de0ada00bc017018a005c5b681bd032e27dc584816315f644941d087f90b923de457c4197832e005c5b6823f0506067452881c182c6328a0dec197002e2db4582828301d208fc0ce8ca2836f114c64f419d865e0c5435e84fd024e146c8958a5d0ff61d3c8938067027204ec2c886d10da60434087807f0aea11b400382e910360f641eb85f4832f334400bc051002e2b5c0cb8b6d00a20c443aa819c832f005c0288c02802f2db400b8b77032e058c5a584fd0a361fec89383130da61af43fc9123024e0cbc895852b0a42098c10c80cd15de1e5c7cb82ab1679065e503801796da13f428d87fb224e) (ReplayFast.packedGroup 6 0x1fe40a587cd1502097c131834514c628fc4ac8cdb035a2ab47cb8a9b05e603341c6842d04a9056653d843514ed052e3fc880310a21c841e68073151d04761658208821b05340ac8153021a0554545410d82a6043408cc37914c10436086811902a604740a58f630e9e1e840398a7d05ea28ec35593628233054c00a8ab505621fec3a7811902aa178208cc153156a0ac43fd874f032e0b5c7b18118832f054c55a82b10ff6449c3a7811d002a065c7b18a6e832f27ec30f8f1d1411047608e815982a62aba08ec153021a04740ac84fb032e3d8c3a787fb0071065e0aa801514cd05660aa8a8e823b04342698153023a0b5c7b1874f0ff60e841a791d2823b04342698153023a2aec0ac84d3002a290c0fd81778d26098c3a1411d89a604740a5815984ca3d8a0a5c01514dd04de19886bf060e04943fc87fb100621443a78721246e04ec0b082ad0f7d047600a811d0e9e1e8409b8073150104de00a8a72823b3d8c539411993ee097c4fc410d82a6281a074c10d01d2044a08bd36313e9044e5a783cd1665043659883cd163d03a603989fc81a70f3488d8072819f0b2c59e40c58ed22c4a04ac25f04c22b72043c4b7043e12b2028c69b1679010608d82ee80371fec3a7825f2321005e02b85ef010d005600a8283002e0b5c02f801b143e058c12f8bd680370a0c028801580360104141801700be005426b809502b6294c12f8a8c812b005400d80410506005c02f84050d39005600d80410506005c02f8337030e13dc28d8a5d0ff6046c8938015063e056c04a825f151a29d429d926e812b29145238a530eda4cc200ac283002e061c27b851b0ff61d3c02f833714ba045c3fc93a101a6033c06b801b008200542338095066e0a0c5808ca501ba04e409d894906a9025612f86ec8037057400d81632525006e0b18283002e061c27b851b0ff6449c02f83372742035c18b801502ba0104233801b266219bc04a926f1555025652989f710de09ca00dc33714ba046c53f801b110209ca020c041050603140ad8095002e017c26c8b4b013f097c582404185060054062815b012a010400b805f066e119c0c384f709064e8428d8a5d019e1fe43fd811b22461d3c04f825f166604dc936809901d1027e00a80c502b6010404f8af8818b025414180170226017a04ac2fd002b0a0c00b82d7002a025456b80c517ae056c50840c58506005c16b8015018a025608c80950506005c0868015030e056c5b58b77160a04745a541198506005c02f809502270de4545409582c60a0c086834f012a06dc5b6410d802a0a0c00b82d700be0434089811902b62b2412f8ac08233044c0868283002e0b5c50a41138506005c16b810d002a0312086c0150506005c02f810d0226056c08c84d30d2e097c58141198506005c00a811302b6043402f83372742035c08c825f168904661418017002a044c0ad805f066e4e8406b8b0082270434141801700be044c269811904be2a2208cc1c502270a0c00b805f021a0cdc9d080d7149a097c543410d82c60574086928916b104361418095802e017c00a815d066e4e8406b8a0480370cdc52e811b13f90056141801705ae005402f809504be006c5eb4015802a0a0c00b805f066e136409893a101ae006c3a08d808037058c00d401582260aa408683110506005c02f8205066e006c26c818727420dbc52e80d7019e1fec08b874f24da097c04c81630422361435f82bd0d2a0052089c10d0506005c02f8337003613640c393a114ba035c08d825f02c6350a086c283002e017c00d84d9013e08440b187531945027e1418017030e017c19b84d914ba046c9d080d71925006e141801705ae006c50f40958506014600b82d7173d006e00d8283002e061c02f805104ea294412f8a8b062e056200dc283002e0b5c50f809504221364141801700be1c3c1418017030e02541088275067a006a04ac32102620a0c00b818705ae02541b787f90ff621443a787611446092450740958506005c02f818700a3136419b93a114ba035c08d8a7a80370dbc3fc8cb91575005e00d8051013e056c56b8095002e043418384d9003601440d28c0317f2066c1b74017813e04341a7801b002e0144020849f173e2f1419581770726450c2218be6821b006c0288196818b057456b409f8036046204ac0c50037006c0ad814b012a027c086806d04c62bba086c10d0296025419780170036056c24f8b7709ae2dc46068b3c821b052c04f80950036005c0ad849f072612dc0bb8667060a0cbc27e824114ba043413182b515c5027e04a801b02b62c1204ac14b065e0a0c00b812708ce1364183809f0226006c04a806d002e010404f81b1029504f63fd874f08de098c62a4095813e06940a5830709b20cbc00d8283002e049c2338095027a044c0d8413d802e006c0a581a5013e02541c984b709b20cbc27e851b091229740e387fb04c60ad43a7846f1869025618384d9065e049c233828302ee0254089c6bd05ba05c413940958506119c26c832f09fa146c8958a5d0ff6033402e874f222e48042378103007e024c04a811301fe1cfc21f89bf0a79027e0a580170036056c04f813c8363098c637414b8036056c0b18b4b002e006c0ad81630296010434e84fd0362070428d80170082006c0b18ca502b61a740cd41c182c601046cc41b18382006a0c7c38d0d9d))))) (q (q (q (ReplayFast.packedGroup 6 0x34ba00dc02716b2001404780ef0236009c002808f01de00545688acd003612bc15884370119006e56087fb0036449c561835700520a7a077cb59000a0564077821317c6146c401875708de2e62077cf630e9e1fec1488c04811f00545c78bb1158a023c12f806504de2eec04ac35700530b940de4027800a005401480270d2e10fc140851b0ff21fec891874f224e1a7c0778095087e2d1c5a2861f22822d3458781378c121bec3198654804f00a4013813709fa10fc086819b0ff21fec40181972246449c3908b0316024504039861f02a1066e27e865f0a35065e3fd8803224e1c84039825f02a205e630f8b6a82a32cf458c83fd16ed04de0148027000a16e409b811b82362e645cb85351ec5046e0a8811b0a3505463fd88030e9e1c847b1807304c6097c5e08b85078a2e9209bc43f0b7200545608acf09f2146c3fd8803224e1c8414f807304be18240f486fb07b62b1c56186590b0615ea08dc4f917d9023656984a31595009e04684fd087e0434046843f065e13f400a8b2915ee2c9c2698039225629743fd80d704c6449c137835715c218cc12b82f305ca3e5c0d7824901fe2c7c0138b2f02364d542af84e2811b001400a8ac5176a16e421f8bb309f202b401c4029800a005401481370d2e2f6428d87f90ff6448c428874f0cee0544046935111be106c5a28f631af505464289123002a2ebc9a888df0836345a09bc029085e04dc0bc84fd02a200a4217813702f2197c00cc32f09fa0c0c00a851b04821fe43fd82cb0e9e2de40f28b3d00322c620bcc0050b72056460283a10ff61d3c7b18bf282b3001456b4137800a023c27e80cb021b136408640cb865e13f400a8b2915ee2cc42698039060a17240f280cb0ff1023e00a8ac50b722e3c5de83a10662097c09b808f2475054626c851b0ff61d3c04a410d8a3602b63fd80838e9e020a014c43f095e1fec3a780ad00521a5c04a8b4a805312bc3fd874f087e00a426c80958a7e159a014c303095e200c390802927660b443fc807300c6025458c825f052e2c2204acf971679018e5798095048e2b8a014c4af10061c8403987fb000a16e4031802915822b1c12f8f97158502b600a84af0ff61d3c21f80ad0d2e03be5908c8101b314fc93640ad895e1fec3a78005015a0364074c4d90105036625787f9002a2bdc598830504be1724065c26f1ef22c7a056c4af002a2b142dc8b8f177a097c09b921b011f098c1378bad0c324dac5bf408d95923d8c5e840838a7e4802031c74f024a3d8c2b392771732045c5fb40299582098c55f40199ef21892002c155029a04ac08680e90d86144404180d90952054c002801900c600a405e87191495018e23d8477070a133c2a6808e8053054c041810d095203a41a685150892032c0029181093e2ad427b85170ff61d3c06c8063002a0ca4077812b0d8600a404686a3036a02b2077c2db19e6097c65740ad803210642a286470c8228942e98075034202b412d80ee80c7460427b85170ff21f3428a8449019a1444361812b0442214c30c8641260a171c03191ad0831018e6d285a11b4100160a6810d0952020c0a991b30106032c00a832901d20364073810d02a612a42888c130a2a07dc24f84490d8604ac031848508f611dc26783e50aaa178c93982bb000a28ea031c083019646040a980e9021a127c55a84f70a2e1fec89380c701b214540fb81b50952304c3198449019a00540ac865302f209ec939806302a105e68c084f70a2e200c39087fb0e9e00540bc819705b505e68c084f70a2e200c39087f90f9a00540cd818f154105668c08015005a179c32386d308322a62065c0e901b2020c28886c3021a04ac27581e90df61e0406582210c0616cc2e381a281070554086814d093e03a400a810d02a606940418179085e4a4c55a84f709521ae435d851b0ff6200c3a787210046024c0a78159033601cc21a8a8282f3020c00a815301d20434110885303ee18f432084a9085e13a406c8029003248bc3ba840b00d20ddc242844a810705e407481b1002a06941948153156a13dc1a685110d86043409580d9095200a400c8a07245e023435486a3029e020c0e083f91dd9070694985170ff6449c3378805157102362aa90a9011906de1bf83aa82f3005407481a5036218cc194834d0d8604ac0bc81c305e61daa0bcc153252603a455a84f70a2e1fec3a78015034a14440d88a07021a03643fc80230126200c39087cd019a12a4609832909d21b0c095819b0aaa21d491681b71caa12141bf84770756133c22e83d505e615ac0bc8527000a07f41c68a2e836f192c3bb8eec8363054c55a84f701d2214c30c822102a64a4c086801501b2145c06681f70ff2006431e86450f9a48bc8d481db07aa478c2158a4c834b03a408686090f01066e5438a6d00e629ea0cbca6900e629da0bbc74f22e503a6086815301d2127c55a40e9829a03a20a5cb4b0283034c59e40e981d2054c52840e981d2054c0868aa9086a12a454b40e9829605540a9929309ee005428e87f90ff6200c428874f0e420f340bb80e9024a1fac9368a8b022f0c2c35f833123aa0502074c01502a613dc949851d10061c843fc885113fe03a494d825f04c61a4c08b89f882ef4a4c16b8a6714ca05dc94d414b82aa054c949810d002a29cc0a5819709522a6a0cbc4351559052e54784f70a3a) (ReplayFast.packedGroup 6 0x1d343a781a524e1009e26c81250a3a1fec401874f0e42445c08b92008033020c01380c5003202546518d8103821fe43fd91230e9e45042378ce281333454091826e812b006404c8027012a05de0f781c102ee1fea0e0c58d1ae901666c084a91ad213640778cea8033009c6518019087e12a4062808309fa009c0e0805881b3005468d4099818a07840e18005004e2f6400c846703da036404c8ca281b3009c6c0409986220cec35f84d9024e036428e85df04da1de43fc87fb01aa0344210912302e21d3c9c68f0124da1984243810701321c220f7c6371ad9036626c842f034a1d3406c41ed87c635e41e38d8483c3070c00280271592076e5c88bcd08de1d3c3fd858d179d071e28d87f910a21d8a0e1c02700320314651843f000a2f6402c84a90383360421a8d68834b448c42884dc802f1afc00b41479ad610d46c2405989b20162062c0271695020e002802717ad016628e87fb0e9e0362013c019004e01640a381a5018a020c0e0825f09b2048c65f41c184de07040e1858d18f5070e40186050e4231fc039804f18ed0706237874f0ff6163467f408399f613640e08cb301de4504654875b088a020a0e0c25f19f503160d2814700b2009c00c877f09aa13f406281230829031626a8015018a2bd428e87ed10062c6c390804f0485069602c81a4828f00642548146837b13540918b18828f01640028027028e13640d184fd037a070428e858d086e078467841c18ff61d3c2378cbf19a60e8c63e41bd89b206840de878b19e906f60778cfa834333bc6d180a11b3d067621a8db0828f2b5c0e0813d09aa02b458c80a116a504f62ad8b12822b09bc0508b2681d313540914059804e006400a8059012a00b425480952302119c00280e9027a13f408a8147033a14742c684370e2e0194655419d8ff618143a7846f19a1051e2338095230203a4002813d022a13f428d86051b85045627e80151a56045428e858d086e348a08ac32f09fa00543fc87fb22461d3c290814508de0454646413d97ce1c6c11d858c81d30d5c17980952302001456b84fd038603a202cc05909520062033cd2b0b1a34ca030c11b15ae48043a787fb0f222f9a02cc02700c2016409e806709b20cbc27e851b0912051c1688c971f2e305a033c30709b20cbc27e81270a3612243fd826305961d3c88b920108de0a1c10b924f00cd04f600a8c8b1a5634f404e879d05b2344a02cc02700b20182074c01515ee2c94593824d165d0166333805880c3001408d806102b1036e21b80e880c31c4c00a80610a3a2fb4219843517b501863fd88030e9e1c8403080db173d03a621a8be081b71d3c9009117024a11bc08b8be880c32e3c2378bb0804f006409e80e90952009c21f855301b601840bfc4d909fa146c3fc8605224634348a08dd080c30014030410d81de34ca030c26f09b20054895825f00c1036e0de80ad09ae036c12f8b1a815b2c640778b64804f10fc2a984a9000a1a040bf80ad004e14740d08bec804f13e401340e9802a006421f813d0aa600b400280e909fa04340ce41c59a6610d4692419d86ae0bcc0ce83b903870cbc27e8241019e0b441e78aee81d310fc2a9868115ae03a43a787a10ff6146c0d8c4f90c1e01cc5d9413d803204f40d881c30952071c0ed81c483c3097c65541db81421e0a0e2c4d9038a074e0778dd2838f136400285a31a1e071c24f8d04838f1afc27e812719fe33cc21a921b2292074c94d84211015071612f8cb0838706c409e81b5963206d40e0cb0904be2c720decafd04be2c420dac0a1082906c609e81a5800a068e5cf825f1751068621a8ba104be2e4a0bfcac104be2b0a09ec43f027a13f4086801909522d540bf813c833b0054596417f80b200545968b65160a10d4257817f04c63e5c145405989fa005428d87f910062cb43908059160905fe3fc88030e4201cc0bf419b89fa2cc45938b1f086a065e2e4851c82ff016457c413d887e0014389810d02b1047621a8bde8237136426a8acc81df0cdc06b84350bbd032e8a0858d19c50176002801517a21a7c3a787fb050200e2014c30709b20cbc27e8f6302221d343a787ad0456448c428816f0ff60b4429081450dd61474158826700ba106c014877a817718048a0408f860e01cc0b7879e811b0c1c138811c80cf315c7cb8d5280c70b2c05d4059860a4ecc131807300c63e5c06740298e6e4a3c0bf40278c9e2e8a00cc005002a009c5ac801900522f5c27e851b0ff61d3c00d402980322d2a00dc01b193a3d8c640401b88de1fac6b781111a2900660138b59003613f4197851b0ff21fec40191230e9e449c3908029060601cc12082d1003201647b1856f00ce331412f846f19ed019e319809504ae331c09e81ad1ab5016602c8b1904be45045804059812a0f747cb8aee803300a41978b5909fa0c0c120851b0ff61d3c3e5812700323d8c09c813b050e331423782171b721afc16f401980522d6400c402996b213f428d87fb224e44ac0028015005201640338061002a08fc04a819d1919019e183851b0ff6449c3a7825f08de149413786d3012a34b202cc015164a2bdc9a2825f165e0254137402996b213f428d87fb0e9e44ac1978a5d00ba1fe4093801501960c1c244813902761d4c081803f00b201fc0148927190a323c64385230d7e07ec1eb874708620fda014c46f00ce)) (q (ReplayFast.packedGroup 6 0x4dc09e412f825e04de65d86bf065e049c0fd93a114ba146c91d84870ff24a846088421166d04be35f832f024e07ec52e8019090e05ac58a412382a62b5a08ec4d5230217dc5ac411b8236142c2dc411586721afc1d340ed963204545b240e181da2de45b2843709aa005c10383b501c2165408b80930a2e1fec3e383f516d5038621b84d5076a005c5bb8ad701c2163408ccb3d18221fe208bc60b094903b65ae80ed02c62d2a08ac48d15ad03b608a8b1909aa0984076411596222d4c56580e916a103b657480ef157d038e8c08b4d16be2b642e08b6681c30c240cb40cb8c1a01c402c80b72585031e5978b5f063a4c4a062c153158a045459840af8d860d2c0278a5b01da1ca42f3861109ea00d489840a7886e0672052c34326b9027e28381f8813b06e41d2405f887e11a201dc6fb0075016614a8198809f02bc2ed40278506017a002c2150009007e141818680330cb40f24017800a01645284005803e12a402c8a97000a009c26c805909fa007c00c804f002e2aa404e843501de147453082930ff215640d69123156a1eac53e409d8e0200545378a3b155205f40778a610ab218cc0ee8ab502f60e34849401780ca13f418884d9002e2aea027c059013a013c55c409d80b22ae401380590032007c0ae801506361c0c94484eb2692031c5378a3b22321ea2027c01900b2007c28a831b0e064a2427586db26a619ec05385d103fe02943a4402780b200640ae8a06800b01640028a1e803f009c00f8059149d007e00c815d004e016400f8027009e016427e84d30a361fec3a78f6313ed013e08e802780b22abc00c815d004e005402c804f14de187c426871f0c75013e53885ff1411009e00c815d013a0164013830b009e281a04ec059000a006494484d30189009e00c9289004d013e2698111009d023656d828515b1017656d876515a5009e002801513f6284c0138a6a80b3058c00c404f89fa1e3428d40419fae4a9a01ccc050ec22fe2013c4fd09aa0d7a00dcdbb1b6e37140208d50803300e400d801914a1007e00a8a428033009c02784d50032006c00a8a6f003e1e8c3e5858d1551007e1318073023228ec53e895900ba46cc00f402389f6008a027c01b1542006600c803980362a2a00bc49f002e2ad200cc0190036294200cc0190072009c27e801b009e0ef4257842f0aa612a436640198072009c00d8019009e13f428d82890b4d013e19784fd0ff2200c8918721028a0334131805c8073009c00d80150072013c24f84d709fa170c422884d0f96147455d81a51551013e27e8ab500b20ef201cc039093e013a02ec01514de28ec0398a7d1f2e0462027c01b004e2ad400c8039009e2aa202cc05d0ff1013e27e804f1576098c28d805905161d7c42c83870246046202cc4fd065e05140668cbb0a360a2c55c81d7030a29f2027c7f9224645040274039804e006c02c84831552023427e8039155d023618287f903aa2aec55784fd065e448c0a28851075e108491b859f024e1afc06a852109a61f5c228844f0e96048202ccab500b2017612f804e80b31fe41588aae809f214455d83871ef22982016c1c90561009e002801b143d008e19882408037056c00cc023004e05dc0168005004e027401181db00360a0400c80cd009e328c26c93a10a360ccc3fd915b1a8100b60028027013a008c0ed84d9003203348fb81ec8037008c01380050502027426c8019019a005402e801b0e9a1d3c3ab91230ff6213c46f81450a3a07b4199833700b200b40f784330b1d01660658ce4805b0ff46a34023800a14540b48117004e02740468059013e005400c8027013a00141408117011a04dc01683e709b2038428d84d90ff21fec891874f224e008c36980930bce04ba070c019004e02740028281022e023409b8d98813f006401380050502045c066809f01c205143af88590ec5027e00a8019004e02740028281022e023409b802d087e136406680e323ee13a426c8d9d0952051c04f851d04f61fec60487d2826f10fc26c80cd0952154c09b87af01c6071a09bc4d904f647dc04fc1470b523522046c117004e0014140809d00320234013809d013e03666cc8fd31b11027e01380d8811b033400a8137011a03840a2875b0e9e19dc04f80a10d161c1a09bc43f029e04dc6cd414f89b247da08bc027000a2f5a070c33b066e33b204fc26f1ec6339a046c43f0aa6023204ecb4b004f001428a8169013e006401380cd09b244aa013c09f004e04740028061013a2f9a046c43f0c121bec0f4824907b60b849c180f702e5009e00281a3013e006400280e101c6009c5cf843f0c66045c26c8125000a05640d887a10e9e3d8c5f9814f0656023460141b1887e18cc08b815909b2001400a81b100e606d48f5814f89d21d3c9008093178a053c13d8085001e12fc3db41b589b247ac3a78f63036a2fd2013c027023b00145cf402782b2001438984d9044a098c03980050e2630140138b8b178a2fb44ac811c836b13641b94159800a00545dc409f8032033400a815909fa0cbc0a29123036a054404f8b1882a31e7c3fc823f165a01cc1de8150836b06d40668b0509fa0cbc0a2875f10b2448c3cf801504c62cb40398b79167a048c57741c1967e187c59c4123a6a218641cf41178c121bec32a4019800a145400c8168818b17f41b3937b141d0256302858c8107) (q (ReplayFast.packedGroup 6 0xe441ab8d691a4a0334197913720ea051201dc017011e0164057803a811f023c028801f00b2005c67980c71b5603b42ee8d2481db007c00b805900a2031c6d581631ad23694071c307066e13f48a080d70eb63d0c89b40c7864a1bec36e8da501d2368204cc1ab0f41023e00f815317bd007e0b18051011e005c00f815300b21d5410384d907220d5c01d80cd0132029c0a285df0eb6448c21a879f1b0237442b781c4814f0ccc1978d468133005c1038357019a01440a9875509b2141429780cb014e1fe489187cd028a0cbc6c08d8f031e35d2047c16300b2007c028801702a62f5c26c875517da10d428e87fb0e9e480404988030e421fe43e6820707220d5c2ca8bb9019a300c7e98073178a141406380cb071a17ca01dc3250c161bec264803a803f058c00f408782a62f5a00fc05900a2136400b8515011e007c013815309ee0dbc3fd8087013203bc5538dd08133086c601408f80a213640478ceb02a62f5c0778d80811f014426c8099011e043413740ad897212f2047c0590132023c0bf8050811f04fc047409980b2026405680db82a62ee2063c15317f2127c5f940c582a62ea2056c05102a617a46018fd317e6127c5fc84f706de19ac2954099802e1e3c047c01700a21364192860b0df6079c1ca86dd096a13ac2118093011e13f428d87fb0e9e48042b380991a2d023e26c813101b612bc3fd874f24021a7a024c4fb09b20122020c4fb09b2010202fc195228501660b1805900be02b46d6801702a6081c11f805109f62f7c6b48dab060e03146a6808f02de3494009831d26263682062c01702a62f7c27d80510312304406580131b4102b602c801700be054c10380510b2a007407280931b5a2f7c6b48d4d05b23682045c0832401017e0b180591b5a054c28a80ad0e0a016400b808b0c1a02dc21f805f018a0f7c8d440ad80b236b402c8153002e182c192808b087e017c960847f1d35022e04581a119e612346d2408b97962f745d083a317b501660b1801700b2081c045860d016e10fc02f8679262646a407f82e3098a0424394408b802e01640a9808b00a2136405387f90ff61d3c3e380ad018e033c0708d3d0dc6379a070c017040e08fc0288fd718220b847a38d991ac20c1c0b740cf98062b9c5dc40c790061c843fd87f902a6022c02880c7180a366c3028de6818f014426c874f24ee042c2b3803f1ec60c344289123002e054c10381250d7e031c7eb833b11be4d44780841105c205c47a38dd10842035406887d70a86121c3308456818f2f5c2b48c02815b136430585950126159c9008d1b1b023be46ba83f51b11029e053851c80b3058c00b8059087e02dc306805f23520f7c0628515015a1c12062c43f0c1a031202cc059002e054c02880cf011609bc26c80c709b2067c6d88dd11a6610dc371851c819f058c056c05904de054c02884d9015a031e0e98c04815b005c02884d9033e360469982610f92316a02cc0170a2a016430680b7087e017c0b191a907be02b438280c58ce215f2056c01700b202dc21f80ff02a6183402f91a907c203d4960832524d23a6a02cc05102a601640b180ad01160c3426c84370a3a1fe43fd880310a21c843b185a306a63d0c6018de71a1a12346e8405982a6005c028860b02c60164056cbe70f0e33ea02cc017064a022c18684d9024a10dc28e87f90ff6200c89188510e9e1c8409d8139012608e410187630b460d4c14387970d7e1002028c15b02c62d2c028816302a6005c02c84450102031c0568207072218cc1ab80cd15ae13f419781450eb6449c06285d5101226942f3909d01c5031619784fd028a448c3cf80cb01c6130459682d115dd02b6091801700b201442228081163202b43ca80c4818f2db42859180818b2d945bb8b2d01d245045ae875b0a16449c0bc40ad963209845774081864a182c0f486fb03ce1b6432a8659096a160c31785d5010200cc797866305da1bd202cc15300a2005c02c8391040e0d5c56b832f09fa03340a2912302a10166028801700b213440f383b880b3048c02c8b6501de2d5202cc0ad162101460b18b4b02a6005c062805102360164103866701ca142c5b6405989aa04f4285877d0b6901465bc80c5088a005c091805900a202dc06380ca80a3005c02c8123066203145b28b5d0866163413687f9182201442518b70818f03fc0c085d512b2394498592b080b3048c08c8123018a111400b8283018e04f403880b700b203fc2ea80cd2562237c30c8e40818f048c0de8b64818b2de4062812309ae135400b80cf023a02dc08c82070b2a031a067c331018a048c26b83b5002e0a0c18180cf040e199c03880b7087e016407280ff03122cfc06682cb226d033e1818331018a048c26a83b502a6005c09e860d016e10fc02f91a901fe0f840668899226e1cc434982c5019d03165bc8123002e03b409780c5040e038406593130c1a165c0c4830103362c8a070cb5d01da04bc0628153002e2d540708b71032a2cb2062c01f0189046613780a116c903b6091832f076a005c1418303025e03b43068071016e10fc02f92c106fe46a402c869901fe0f7c06688df226e1cc43af869310b20ebc30c92b10b3201d47fe80ce81db2d741818123076a03b4197801703f6297428d8241056a0462076c15301d904be0918017025e02dc21f80ff019a44aa097c3b5025e) (ReplayFast.packedGroup 6 0x7ec91d86930c32021c045c0170b2a024c2b38140810f001405281bb0686005c7df8325040e17342a8857304721dcc11a4085802e00143cd8a8a80c3017c030803a810718548ae407d8c32014203cc207068615440588207068615448a881bb00f202d411a405f8002017c01d8005002e05340948025143e29bc65d835b14f9017e02f8005002e053401d8a1f004a32ec53e834300fa13b413d80b90372394203ecaaf005a2ae202fc00100be1b040948005002e00ec147802500fa1fe4041920b14dd020e54f83a080fb00144288387210229ba02fc0010076017c0128283064e13cc0028017029a01f42c0867b0162014450f8cbb14f9017e01d802505062abc15887f910a20c9c2798129000a005c30585ed0b96081c2488f2f27060e1c0c586df0065014630585ed040e3f84797403b802e000437f40058002298402f805100c600ec16b808300760b5c0318001252613ec50380050741020e000808125262a1c0cf84a915050016092830306721fe43fd88030e9e1c8493b800506a50206000803880cf004c00086c90b89018e000802480c3004c5598a0b005700ac7b1405f82aa00ea028c14d0077000450f803b14c101261b6801680771ba40124029802613642698b6e804b2aec009c0130052005418e80010022009426382d6804b00a400a802500020c74361851500760d2c319855d0f26081c8a8860d0bf63b342e681490b76021425a9248807700a400a80250a2a00047398001143e004c137800100a22a82014c00114de004e00080130052007c55a8aaf0056197201ccb4b1b12005c7b186ff00571d3c2654029829a00a2009c017002613ac0f34029802e004c23a80252361007e0088016803717845444013802e00e4187800100222ad4016801f0026006c191814d00560d2c27b8aaf143e38cc03180ab14fa18cc014401b86460534103834b004a00040088ab5005a362471986331d99004e00f80010036005c103803900222ad427b84d70d7a2a8450388a1002604943e68357019a2aa42c683d70d9e1fec3eb874f224e115404d401b8076007c01c8001002e004455a802d061e135c5038aaf0036287c28880490ff6031c3a79127065604ec36986d114fa024c2f3866f04f606dc776404989ee0ef200dc02d0035007e00f814d007600e4000801700222ad427b84d7140e298419680c70a35007e00b8049017e000400f4049807600e400080170022012455a405181d22aa2024c02d143e281c00dc8a1003500ee0128001151500e60008ab8805302748a840278dfe005a012c571002d007e50f8aa914c203a4550401d85c6429200dc32f09b20dbc302827280331fec40180c70e9e1c847b180731ab5001614381148003058c0288019002e001426c80010036081c1ab80cd014e4e8200dc017000a081c0008357019a006c00c805109b244ac01240018036001400f80170a2a1c1400086130195000600f84450036006427e8051002e001400080a700520f2c013801d063a1e5401c8145019a03fc049803b00920b3c62940398eb6448c7a387f91ba216346e1401d803a019a014c01b003213f402880051aea36646c08d9b0026163407087fa804f0f2c1658d571aa202546b040018036006427e8051002e0014103801f0686062400084a9004e00a46958d3d0e4a34ea014c0d9065e0b441e5402798b631c40148c528037058c00d401d9a36344c39a8d3c8037005c002820701ca006427e8051003e136428a84450b2a124400e808f004e024c05380390f2a128c00d803b009203046c7404987960b641678c70807713f426c8d471aae022c6b140398126136428a80390ece186491d80a91a7a04446ed40398baa3e02014c4330091009600b800500a2006400084fd003e136425481cf0a361fec89388051b3100660b18017000a00941c881530032300c028801f01b63f4c2548bf2804b014400b800502a62f5c1838c050662006401280db019e000442a87a10072017c1a9402582a600646018bd7180a0cc402880c7052100660a9801917ad000618e8207007a00040128398804f081c22284910366045c0c585d501621d9a00cc017000a081c072805102a604c42ca809300c100160b18087000a009c19b805109b200646c080d72741006600f80170f2a009c00c826118b500660138051010e13641ae400580a2021c26c800504de346c1ae8d32800b001400c8051010e007c00b8445010200a46c08d9901d23f4c6ba850b1b1100a6028801f010e111400b808102fd006667f8ceb00a2021c00f8017088a020468686051fa61634681850b19f50016043800504de34cc0508d3c800b00140288087003e005c28a80191ba6366c01480e30076379a00cc005010e028400c8d808053374c0748dc480330144043800509b20062002c08709fa014400f84d9002e00146878cff19d6020c01492011a061114049850b01fe33ec06685c0810f058c00f8017010e009c0a9878517ad021e06d80af018a036c043832d00a2007c00b84450102054c5f68c03018e3f4c2c68bf30a162f9a063c30d0ff6206440140af810e0144062801f002e14540a98c050de2188401d83bf1805023e222808080b3211442691230e3e05142a0856680770c9422284a91d360a5492f93830baa18e43b3401f80a2007c01d8dab062a005c047815300b21d545ef820702c6)))) (q (q (ReplayFast.packedGroup 6 0x465040af8002330a055c001121902a60008c20814f000460a40a580022e2204ec0011879026e0008c6a813300045a4409580022d6a047c00116e902360008c6c8117000462f408980022bb2043c00118a102160008d54810700046bf40818002316203ec00119f101e60008cfc80e70004674406f800234c2034c0011b99019e0008dc080c700046f240618002378a02fc0011a15012e0008cce806b1a342b6402180423f8401a80b104fa0f3a01ac60720dd008601080b30029008601a82e30dfa012c66d8020809703dc37e40358dfa02247f08207068600d411a849d009602c4061827f0e5100d62f38607006a01e202ec6a71bf9015e36286c7006501463068fc6809300040208d92804b01040a9802480830004020816516ea000431a80011bbe012412f8d07000234dc6ef87891aba006c3f240498002378c280800b0e0a18d4021c0010662002c6f08d3700ca3f3c6df9351087e186402140418002015c0008051009201040b28b751996378c000863500023784197805d1a0e18cc99a80cd0c02200202ec0011bc202ec6e640518002014202cc32f09ca0c1c8f482f101321e7a02bc1651bbd01460b28d3680930004370804102ca1c1400b8b751bc2332c31a80011bbe140419887891aba3f3c9a88619008603ec6e680a11a0e0d0c8bd404389ca19542f38059107d01060008165001500ee1b087f68073000434680f0805b000465090a31a3100ae0008626805300046d44027800231a2012c00119d2105c5ea40238002341a00fc0011995006e319834b035a0a3489682550d52158c09a40198002378200bc0011a6d00560af801380022ada008c0011b2500166e78001800a017c0098015063a081c000803b09ee005c095834910f21e4c1a880b122a20964034896101ce179c30591810036004400c809316fa48041f7937a8033081c18e8471034d0046031801b0662005c09580050692004c00a820706a2017c000831d10f21e4c058825912c217ec075860b0bce004400c8a0913ea27f416787708037018c02f8013002e001400a8351040e00041a4812b063a21e43c980b104b2258430591810022006401d84f7008602f428e87f910a20f3453a4019863a1f7c3cc92f71cd9005e0098001002a001402180268027000453780010032006c0028013002e00ec008820700460dbc3fc8851004a00a419f801f1fae01ba014c03b00460dbc3fc8851004a0f343fd80291e860e5c6a340298076008c1b787f910a200941e68d60804b008c01d836f0ff2214489180170022004c012801f1aca1eac0374025804600ec1b788030e42004c6b180731b35008e01d84f7000a005c103805f004a00a419f802309ae146c3fc88511fae0f340aa8ac68053009401d84f700be00a426b851b0ff221441e68b3c80532d340698b3e804b00ec27b805f00262d045bd84d70a361fe440191230e421eac0398ada803f001437f831909760dba00dc01b000a0d0c00c80170076081c18c8155003e0dbc3fd8f47004a0104510402580262af200fc00502aa00ec27b805f003e008c26b851b0ff23de456b402380be282200fc05f00262de200dc019004a006c01d836f15160cc40638ab88037009400c805f0326001494989ff0662008c0fd923b05a21a4c30c828d13e9006600c8049003600a400280170076007c01d805f0295007e26c801e8053005c192801909d60014014908f06f619ec05880508053005c00d801909d60214198832500be0014333807d2475006e00d8005002e136401d801f86de1fec3a785670126165200dc05f0026282a00cc05f000a004c00c8b6d003e006c27d851b0ff21fec40188510e9e1c84014830d0076159c7b183cd0126103c00b80571e86179c0b0915d1a8900a602f801916da006c27d851b0ff6449c3fc8851003e07041e6803a803f017c00c8b6d003613ec28d87fb0e9e007c7b1830d000a005c01580290662008c91d80c705a218647f08c628057001400b820700be2db427d851b0ff60d0c18c80411e8e05545fa402980be00e200fc01b0032017c5b68005002e00ec00f83030662008c91d82d10c323f84016401f80be2db427d851b0ff2001400f8b471ef20554568401f80be00140098285169a3de40aa808c8037006402f80130b89006600c801f003600ec02f80050052017426c802b05210176069805f000a2ce426982b100571fec3a7808a8053001401484d900560dbc3fc87fb10a21d3c1e685671a8a024c04180168053017401487f880bb017c1589289168d00a60028017040e120c02f801310a2044c19f8fd702aa017200dc03b003e006400d801700be197c0028207066248ec30c8fe12009006e02f80050032120c00d8080804f017c8d8401f804e017c01484f70a361fec3a780130c49006e18d8013002e081c847861527063cbc24e87bb06ea1a3a00cc05f000a007c5ac8061156a13dc28d87f90ff621443a7912700ce0f3400b801b06060cc4011923b05a218640438fe100320702043c02d0056031c631402d80be2bac0168af080370014030805f16b2007c55a84f70a361fec3a78067002e081c3fc8851079a449c009801b067e021c18c81c11fae3d1c037c15500dd006e02f801a810f1d3c033805f000a3de40aa86b080cf017c00980670ce9018602f8b59000a018427d851b0ff61d3c01d80850662) (q (ReplayFast.packedGroup 6 0x1dbc1358fec806701dc92c81de805f042408680ce804b111c00b800b087e03f407d8153005e00940198039025a010a01cc12d006a19a40a492590e0a040403b403381fa009418e802f088e03ec0968017087e0524103804f022604fc20f92590c9600b60778032804b111c0968017005a111c0ad812d0072044c24f8024808702f401140398292496401780fb01fa111c0968017001600ac382843f0292111c868803320ba431484d824b084e020c03c402f82a603f4223812d002e10fc0a4863f0c8a190c11b909b005e00e492c802b006500e6223801702a61914321811303be00d2017c31d0cd24b0c11c9097041600d402981de805b002c0158038802f10fc0a48447005e18fc322864301fa3804096815b01ca00b400b81fe805b127c223802f01fa18fc700802c804303a404280a101c5005e00585b724b2010c00b90970c72153410586890b2e02b200bc02103d6005c00c402f81da00bc0e58447001610fc0a480b30e0a056c07e80fb00aa02dc079840701ea0aa40108023004a092c24190551fe2048c8294055887e0152079c1490065015625c8149213618a402a8200815b04440564033a18a00cc86040b3888e011407980b3064638ca079c44701da03f420380e5808a127c024402f888e052492c80e503fe4b8401740ed888e04b2072c14924b219340ff402f84ae00bc011408b811600f404340db80ca007a022c0190026011406cc15b011d011602280db029a032c0088131000203c409880130002039403480d9003e0e44011805b2281036628384e5062a049435e8175228205140a18023019a0d5c101806505ba1e5c07582ab087e3a3404980d8808b011406dc12d01b6005400040db802a005e04780170022036c1b880e481c3403c85e813d217d02de87690fb027240f2058c14b21c902b681f90ef027243f2051c03707e2126a014c029202e432409d805d218a4a0c8654029a02e430401490c880f701ec09b813b204501ee816802921b900d60528081011a028405440338272405a001c0e1007a0312000c0110066053c01980130016004401a800101da098404d4001806a004c0a9801100660004005808f00060104015849f02220fb2001c34704ea028c03d91a70d52000a03dc0ad037e01ea056c34700064baa051c31d1d45000e07986a304ea0d1c09980030c5602c201ac0a30026002c00880410a9200d431580ac8067004c005852f002201040368391006601c609580888067004c00880330a5e01041c8812e8067002c0088151016e10fc118860d022a01c4572859301f204cc31780330f6600d402041518022053e011825f003d05360a98012829740cc09c90f4829311142208012810715fc170917a80df01bc04282cb0105036607f80128183037c8b640bd8e0a00ba02dcaa70eb5013e13a831d05ce081c02792c30686016c11940b5816a030406c80bd0a062c1203dc34704ea01ea023c47f008d051e09d92830bae424c2d881d12161050698382c481df03bc008413f8aca45ea014c3b7005104f61d9802882770ec40144139875a00a209bc3a9005104d61c7802880bb0eec01440438706010a020c34f0081015e286805c8007015c0014117822e033a08dc0df0e0902c626687c2813b0e34014407780520b3484d81e2808f0f4c03b8028807b0dac014ca9702ca00a2006cfcd053900260b1811b068600f40068009035a06ec13a80fb0c8a111412c82e5041e3b1421284ac807b011c016815b001200340d681bb088a077407d82750686111421f800b04b20b941078ea30c2e175c01e4047888a077400481ad001a09440ad86430c7e00f60b1800b088a10fc07e80890132078c72e909b00360b3486090cf0cb64112016c163023500362228163001a056c01e8048801311140b1800d068600248a8818902b600f432286430082077c04e4009805a011c004402d82c601b408d40098686002412a864303be009a004c43f02c6002c11e815b001200ac01380411cf200b4838816c80130bcc9a1820f05ca0d0c1508ea30012290433f80b10269011e3228046826b16ec2d691510c2e194200ac15b002904b60b18012806b1a9413e849f0069026604c80c68033037c00c4113840e03ec07e846b0aca094a06fc00b002501ee03d91888113026c053808900ca021a004c27506860bdc40a82a11d462904004867f01bd018e35f86bd00c500e6382803881f30d1c37c40778226106407c80768227106408983b70752409a089d01d0762435a039c0f100e60cdc06740438b1619b200dc0130016054c065812d0226062400d801f0e0a01841b08043025304a4047412d8026054c0658275268604d41c8812d06b6018209ac013025f01b4013812b84c6007a094c15b0025026606280b500ca0262091c7390e8a4e6a08ec0f101ea0d4a08dc15b0091046612f80ec822f01cc8a08082822b02dc306843f08150006000894282270004348400b8002002a088c00104b904360008c008217000456a41098002426207ac0011f7503c600088bc81df00044d440ed80023422075c0011b7d03a60008cdc81cf00046a740e580023572071c0011abd03860008d8681b700046eb40d980023322069c00117c9033e0008bd4819700045ff40c780023652062c0011ae5030e0008d388183000464a40bf8002333205ec001173902e60008cb6816b) (ReplayFast.packedGroup 5 0x10843eb84870cc2041c09087470a461c44296810f0ce628d2003c015011e13941b08127047e0c2406f80630f3e1e84390912302e21d3c8938f430076050c0c18e75107e201406e803f00fe040c003846d087a1cbc21c92ac8043004400b800d00320c241a9879f224600ec06687a10e9e004c0018015011e007629f8182800b001400bc14d019500160088019000a046c00b40058026001402f825f0096056c04780bb2282016c061401786c2004c001801900220c240a68017003a056c04784e500422a44368909d0cde179c32a81910c32147c01a401d8022006400a808f00421d4400f40178022008c00b82f900d1005e094885b0e4221643af914100de47a2006c14d005d002e00580030942004a005c4a1093e007400b814d002a05a4005800d09060aa4014926b0546125c7e68024805300a408881cb20e641f4091903e805300ac014401d8942127c00e801300160114382401d894204b200bc16702590036250800d0026002c24f868d0986058c382400d893e1284009800b0d1a09d40018017058a007492c800d004b01ec058401781820ae42c48658801340b4253853121ea017403d800921ee3f348eb8165009a412c849805d21ee161400b85d700a20874528401780ba43dc2c285d1028e28ea004d02d00ba002403d40038006058c223800b087e005c019802d088e00e403280d88007058c223843f002e054c0128003003200f40ad80db011d00f605c80c501a6019c073875102b6025201cc447002e007a019c0bf0232031a016c07d0172097c0624009a26643da001c00902c6009400b8447001610fc0a48705005a19243219133073e00cc01c800304c602e401e80ae8073052421f91330c92005c223800b21d6007c13180c704c617c40624033810e026c0458227014d00b69cb815b02c6009400b8447001610fc0a480890e0a00ca004c447093e0022012c0fb088e10fc00b83570c66095c0128341035e0b94179834b09b60114005815b0132127c22e87b1008100960b1800b02b602640058070802f03f407d802d004a005c319813e802f111c0128045029210fc07e802d046e426c076803924b2005c027815302b6127c047800101d603bc024801900e6038455380a30eb6045a027c1490b62161c2eb402d81f603b40a4803924b2005c223843f0c7e192c30385fb004a4cd40e68e4905c20bb420f802c8073044c22380390045010e28380588073111c096801104c2005c22381130152111c21f808701020f5c005809b0d7a13840558149085e03ec0ad8153011e042c05291410a0e035c04f875b0eba1d3c3e2871d1cea060c214803f020a025c09a85230b3a))) (q (ReplayFast.packedGroup 4 0x24c2b28005008a119c18487b500860a0c0118041040e18cc02b88fe800704ac00380610026053c3198003008a002c06f800d002a02240208017003612a4007401b88fe0a9a00bc013002e06348d2803101ee0d5a00bc01300060114319834b09b6032407f8cad0e51003e8e592670ca5003624f804480170534005834f002601140ad800101e2006400781cb01de0032007c00b0026056c0a780170036003c013401b829a002c1a78013008a056c00080f1003203d4006400f8026000c02284a906fa0774007867f008e191c3f98074801f004c0228091054e24cc9938cad001d005e1a780010c660d2c009800300d6047c32b8041004e16b435a8663054624cc0ec400b829e001c1a78013000a012c131808d00da256400580150081003604784e5069e053474680370446127c05a4007829a032c1a786e1000a001c00d80690142008a003c509069e1b8400c830901be1c1419880130006335430c86550bce00dc0944005803200540478011002e009401d875b224e20fc2f38013000a00840068309000e448c00e80f705ba053408e92c3003d0096008800d0032005c0108015011e0d84066801d004a01847788084803b004c001874d0039009606880d5002a023c27281270612037c031912310a205c40a180611de210449a8861d0c36) (q (ReplayFast.packedGroup 2 0x29f2000c0090001003e2538000801b1284000400b82ca0002003c4ab000100160ab8000800714cc000c0010026058c0084001869e001c00a800300020182001c0190006002c00a808f03520d3c0098005008a005424f80408017053406580690006004c1a780ef002a023c0a680f1003200dc2f384e51d1a) (ReplayFast.packedGroup 1 0x70016000c0068ab5000a2aa404e8000800b003c006800b000a2ad4273838b155e287c226848f0282)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36074 : (runProg 6 (evenMask 217) (s36074,get4 s36074 0) p36074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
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
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s36074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R (R Z6805 u64 64) u68 68),(R u1 Z3 1)⟩,⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z4758 u8 8),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1963,Z5306,Z1963,Z1963⟩,⟨Z2770,(R (R Z5962 u68 68) u74 74),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z200 1),(R Z4001 u8 8),Z7493,(R u1 Z200 1)⟩,⟨Z1304,(R Z4848 u8 8),Z1304,Z1304⟩,⟨(R Z2187 u74 74),Z5432,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2989,Z6130,Z2989,Z2989⟩⟩,⟨⟨Z406,Z4262,Z7808,Z406⟩,⟨Z1500,(R Z5094 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2394 45),Z5567,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u120 Z3299 120),Z6386,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z906,Z4472,Z906,Z906⟩,⟨Z1759,Z5196,Z1759,Z1759⟩,⟨(R u113 Z2549 113),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3550,Z6586,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3816,(R Z6844 u68 68),(R u65 Z24 65)⟩,⟨(R u24 Z1109 24),(R Z4782 u8 8),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1993,Z5335,Z1993,Z1993⟩,⟨Z2807,(R Z6000 u68 68),Z2807,Z2807⟩⟩,⟨⟨(R Z269 u8 8),(R (R (R Z4037 u8 8) u60 60) u124 124),(R Z7556 u64 64),(R Z269 u8 8)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R (R Z4873 u8 8) u60 60) u124 124),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5459,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3037,(R Z6168 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R Z536 u12 12),Z4314,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1533 93),Z5116,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5608,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3339,Z6430,Z3339,Z3339⟩⟩,⟨⟨Z934,Z4550,Z934,Z934⟩,⟨(R Z1814 u103 103),Z5225,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z5758 u60 60) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3615,Z6620,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z6951,(R u1 Z41 1)⟩,⟨(R u24 Z1149 24),(R Z4799 u8 8),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u120 Z2073 120),(R Z5374 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2871 120),(R Z6034 u74 74),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z294,Z4146,(R (R Z7696 u64 64) u92 92),Z294⟩,⟨(R Z1408 u92 92),Z5058,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2320 109),(R Z5487 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6232 u64 64) u74 74),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z741,Z4350,Z741,Z741⟩,⟨(R u93 Z1583 93),Z5137,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2495 49),Z5654,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3413,(R Z6512 u92 92),Z3413,Z3413⟩⟩,⟨⟨Z983,Z4616,Z983,Z983⟩,⟨(R u108 Z1846 108),Z5251,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2628,Z5810,Z2628,Z2628⟩,⟨Z3656,Z6676,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3942 u103 103),Z7129,(R u1 Z101 1)⟩,⟨(R u24 Z1206 24),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2122 109),(R (R Z5400 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),Z6082,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z329,Z4204,Z7743,Z329⟩,⟨(R u93 Z1484 93),Z5075,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z5531,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,(R Z6288 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z817 80),Z4401,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5164,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z5705 u60 60) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,Z6552,Z3467,Z3467⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z4700 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z1906 109),(R Z5277 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3708,(R Z6706 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3769,(R Z6810 u68 68),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),(R Z4766 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1972,Z5313,Z1972,Z1972⟩,⟨(R u120 Z2774 120),(R Z5974 u68 68),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4008 u8 8),(R Z7514 u92 92),(R u65 Z221 65)⟩,⟨Z1311,(R Z4852 u8 8),Z1311,Z1311⟩,⟨Z2207,Z5436,Z2207,Z2207⟩,⟨(R Z2993 u124 124),Z6138,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4284 u103 103),(R Z7817 u64 64),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1504 29),Z5101,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),Z5579,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3318,(R Z6399 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z921,(R (R Z4504 u60 60) u124 124),Z921,Z921⟩,⟨Z1763,Z5203,Z1763,Z1763⟩,⟨(R u113 Z2553 113),(R (R Z5735 u60 60) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3559,Z6594,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R Z6851 u68 68),(R u65 Z28 65)⟩,⟨Z1127,(R Z4786 u8 8),Z1127,Z1127⟩,⟨Z1999,Z5345,Z1999,Z1999⟩,⟨(R Z2812 u56 56),(R Z6012 u68 68),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z277,(R Z4042 u8 8),(R Z7582 u92 92),Z277⟩,⟨Z1360,(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),Z1360,Z1360⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5464,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3043,(R (R Z6190 u74 74) u92 92),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4319,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1552,Z5120,Z1552,Z1552⟩,⟨(R u108 Z2472 108),Z5620,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3355,Z6440,Z3355,Z3355⟩⟩,⟨⟨Z960,(R Z4558 u103 103),Z960,Z960⟩,⟨Z1819,(R (R Z5232 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R (R Z5780 u60 60) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3632,(R Z6628 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,Z6993,(R u1 Z45 1)⟩,⟨(R u24 Z1155 24),(R Z4803 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2078 u103 103),Z5380,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2878 120),Z6046,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z298,(R Z4160 u103 103),(R (R Z7711 u64 64) u92 92),Z298⟩,⟨(R Z1412 u75 75),Z5062,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2324 109),Z5494,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R Z6254 u75 75),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z759 80),Z4361,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1593 93),Z5143,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z5662,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3427,(R Z6520 u92 92),Z3427,Z3427⟩⟩,⟨⟨Z988,(R (R (R Z4639 u60 60) u103 103) u124 124),Z988,Z988⟩,⟨(R u108 Z1852 108),Z5257,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2652 u60 60),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3675,Z6682,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3984 u8 8),(R Z7169 u64 64),(R u65 Z126 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z4828 u8 8),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2144,(R (R Z5409 u60 60) u124 124),Z2144,Z2144⟩,⟨(R u113 Z2933 113),Z6090,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z343,Z4220,Z7761,Z343⟩,⟨(R u93 Z1488 93),(R Z5080 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),Z5537,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3234 u64 64),(R Z6358 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z827 80),Z4414,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1712,(R Z5171 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R (R Z5714 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3493,Z6562,Z3493,Z3493⟩⟩,⟨⟨Z1004,(R (R Z4726 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1930,Z5284,Z1930,Z1930⟩,⟨Z2742,(R Z5874 u68 68),Z2742,Z2742⟩,⟨Z3724,(R Z6721 u68 68),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3794,(R (R Z6830 u68 68) u92 92),(R u1 Z15 1)⟩,⟨(R u93 Z1088 93),(R Z4770 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1976,Z5318,Z1976,Z1976⟩,⟨Z2778,(R (R Z5986 u68 68) u92 92),Z2778,Z2778⟩⟩,⟨⟨Z244,(R Z4016 u8 8),Z7531,Z244⟩,⟨Z1327,(R Z4859 u8 8),Z1327,Z1327⟩,⟨(R Z2212 u44 44),Z5443,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2998 u124 124),Z6150,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z478,(R (R Z4302 u60 60) u124 124),Z7846,Z478⟩,⟨(R u29 Z1508 29),Z5105,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),Z5593,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3323,Z6410,Z3323,Z3323⟩⟩,⟨⟨Z925,(R Z4524 u103 103),Z925,Z925⟩,⟨Z1782,Z5211,Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z5742,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3582,(R Z6600 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R Z6858 u68 68),(R u65 Z32 65)⟩,⟨Z1141,(R Z4790 u8 8),Z1141,Z1141⟩,⟨Z2031,Z5351,Z2031,Z2031⟩,⟨(R u120 Z2820 120),(R Z6020 u68 68),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z286,Z4122,(R Z7604 u64 64),Z286⟩,⟨Z1368,(R Z4887 u8 8),Z1368,Z1368⟩,⟨(R u45 Z2298 45),Z5472,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3047 u124 124),(R Z6198 u74 74),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z671,Z4328,Z671,Z671⟩,⟨(R u29 Z1557 29),Z5126,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z5627 u103 103),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3373,(R Z6448 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z969,(R (R Z4580 u60 60) u124 124),Z969,Z969⟩,⟨Z1825,Z5238,Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3639,Z6660,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3880,Z7029,(R (R Z87 u68 68) u74 74)⟩,⟨Z1193,(R (R (R Z4810 u8 8) u60 60) u124 124),Z1193,Z1193⟩,⟨(R u45 Z2090 45),Z5385,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6058 u92 92),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z315,(R (R Z4180 u60 60) u124 124),(R (R Z7729 u64 64) u92 92),Z315⟩,⟨Z1424,Z5066,Z1424,Z1424⟩,⟨Z2329,(R (R Z5506 u60 60) u124 124),Z2329,Z2329⟩,⟨(R Z3181 u64 64),(R Z6262 u75 75),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4378,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u24 Z1611 24),Z5148,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2509 113),(R (R Z5677 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,(R (R Z6532 u64 64) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z992,Z4652,Z992,Z992⟩,⟨(R u108 Z1861 108),Z5261,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u120 Z2661 120),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3689,(R Z6688 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z3990 u8 8),(R Z7285 u74 74),(R (R Z162 u8 8) u12 12)⟩,⟨(R u29 Z1255 29),(R Z4836 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R (R Z5416 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2952,(R Z6100 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4243 u60 60) u124 124),Z7770,(R Z350 u103 103)⟩,⟨(R u93 Z1492 93),Z5086,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2364 109),(R Z5543 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3258,Z6366,Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4428,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,(R (R Z5180 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z5719,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3501,(R Z6567 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u24 Z1008 24),Z4732,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1943,(R Z5291 u103 103),Z1943,Z1943⟩,⟨Z2754,Z5919,Z2754,Z2754⟩,⟨Z3738,(R (R Z6747 u64 64) u68 68),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R Z6839 u68 68),(R u65 Z20 65)⟩,⟨(R u24 Z1099 24),(R Z4775 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1985,Z5327,Z1985,Z1985⟩,⟨Z2787,(R Z5994 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z264,(R Z4021 u8 8),Z7542,Z264⟩,⟨Z1342,(R Z4866 u8 8),Z1342,Z1342⟩,⟨(R Z2241 u75 75),Z5454,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3016,Z6158,Z3016,Z3016⟩⟩,⟨⟨Z528,Z4309,Z528,Z528⟩,⟨(R u93 Z1528 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5603,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3331,Z6418,Z3331,Z3331⟩⟩,⟨⟨Z930,(R (R Z4543 u60 60) u124 124),Z930,Z930⟩,⟨Z1789,Z5215,Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R (R Z5750 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3591,Z6612,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R (R Z6873 u64 64) u68 68),(R u1 Z37 1)⟩,⟨(R Z1145 u88 88),(R Z4794 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5358,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2839 u103 103),(R (R Z6027 u64 64) u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z290,Z4130,Z7625,Z290⟩,⟨Z1380,(R (R (R Z4901 u8 8) u60 60) u124 124),Z1380,Z1380⟩,⟨(R u109 Z2315 109),(R (R Z5478 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,(R Z6214 u74 74),Z3051,Z3051⟩⟩,⟨⟨(R Z694 u16 16),Z4334,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1568 29),Z5131,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2491 49),Z5646,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3384,(R Z6500 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z979,Z4602,Z979,Z979⟩,⟨Z1834,(R (R Z5244 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z5801,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3645,Z6668,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,Z7087,(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),(R Z4815 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5392 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6068,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4190,Z7736,(R Z321 u8 8)⟩,⟨(R u29 Z1472 29),Z5071,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2333 45),Z5522,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3206,(R Z6276 u75 75),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z811 80),Z4385,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5158,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z5690 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,Z6540,Z3460,Z3460⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4682 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 Z1885 45),Z5267,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2682 49),Z5846,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3699,Z6696,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z3995 u8 8),(R (R Z7387 u64 64) u75 75),(R (R Z166 u8 8) u12 12)⟩,⟨(R u93 Z1287 93),(R Z4840 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2165 108),Z5422,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2970 u60 60),Z6118,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z383,Z4250,Z7789,Z383⟩,⟨(R u93 Z1496 93),Z5090,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),Z5554,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3263,Z6378,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4460 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,(R (R Z5191 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z5724,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3528,Z6578,Z3528,Z3528⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4754 u8 8),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1951,(R (R Z5300 u60 60) u124 124),Z1951,Z1951⟩,⟨(R u120 Z2763 120),(R Z5954 u68 68),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3758,(R (R Z6795 u68 68) u92 92),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R (R Z6807 u68 68) u92 92),(R u1 Z4 1)⟩,⟨Z1042,(R Z4759 u8 8),Z1042,Z1042⟩,⟨Z1966,(R (R Z5310 u60 60) u124 124),Z1966,Z1966⟩,⟨(R u120 Z2771 120),(R (R Z5964 u68 68) u74 74),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4002 u8 8),Z7495,(R u1 Z201 1)⟩,⟨Z1307,(R Z4849 u8 8),Z1307,Z1307⟩,⟨Z2189,Z5433,Z2189,Z2189⟩,⟨Z2990,Z6132,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),Z4265,Z7810,(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),Z5095,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R (R Z5569 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u120 Z3305 120),Z6392,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z907,Z4476,Z907,Z907⟩,⟨Z1760,Z5198,Z1760,Z1760⟩,⟨(R u113 Z2550 113),(R Z5730 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3551,Z6588,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3817,(R (R Z6847 u64 64) u68 68),(R u65 Z25 65)⟩,⟨(R u24 Z1111 24),(R Z4783 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1994,(R (R Z5337 u60 60) u124 124),Z1994,Z1994⟩,⟨(R Z2809 u56 56),(R Z6006 u68 68),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4038 u8 8) u60 60) u124 124),Z7559,(R Z270 u8 8)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z4874 u8 8),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5461 u60 60) u124 124),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3038,(R Z6178 u74 74),Z3038,Z3038⟩⟩,⟨⟨Z618,Z4315,Z618,Z618⟩,⟨(R u93 Z1534 93),Z5117,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5609 u103 103),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3351,Z6432,Z3351,Z3351⟩⟩,⟨⟨Z936,Z4552,Z936,Z936⟩,⟨Z1815,(R Z5227 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z5760,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3618,Z6622,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R Z6958 u64 64),(R u1 Z42 1)⟩,⟨(R u24 Z1151 24),(R Z4800 u8 8),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2074,Z5375,Z2074,Z2074⟩,⟨(R u120 Z2872 120),(R Z6036 u74 74),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z295,Z4148,(R Z7699 u92 92),Z295⟩,⟨(R (R Z1409 u75 75) u92 92),Z5059,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2321 109),Z5489,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6238 u75 75),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4352,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z5138,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),(R Z5655 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3417,(R Z6514 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z984,Z4620,Z984,Z984⟩,⟨Z1847,Z5253,Z1847,Z1847⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z5814 u60 60) u124 124),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3661,Z6678,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3978 u8 8),(R Z7151 u64 64),(R u1 Z102 1)⟩,⟨(R u24 Z1212 24),(R Z4825 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2128 109),Z5401,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z6084,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z332,Z4206,Z7744,Z332⟩,⟨(R u93 Z1485 93),Z5076,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z5533,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3228,(R (R Z6292 u64 64) u75 75),Z3228,Z3228⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4409 u60 60) u124 124),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5165 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z5706 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,Z6554,Z3488,Z3488⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z4722 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1917 109),Z5278,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2726 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3716,(R Z6708 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3773,(R Z6812 u68 68),(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),(R Z4767 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,Z5314,Z1973,Z1973⟩,⟨(R u120 Z2775 120),(R Z5976 u68 68),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4009 u8 8),(R Z7516 u92 92),(R u65 Z227 65)⟩,⟨Z1321,(R (R (R Z4856 u8 8) u60 60) u124 124),Z1321,Z1321⟩,⟨Z2209,(R (R Z5440 u60 60) u124 124),Z2209,Z2209⟩,⟨(R Z2994 u124 124),Z6140,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z465,Z4288,Z7835,Z465⟩,⟨(R u29 Z1505 29),Z5102,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z5580,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3319,(R Z6400 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z922,Z4510,Z922,Z922⟩,⟨Z1765,(R (R Z5205 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z5736,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3564,Z6596,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R Z6852 u68 68),(R u65 Z29 65)⟩,⟨Z1128,(R Z4787 u8 8),Z1128,Z1128⟩,⟨Z2001,Z5347,Z2001,Z2001⟩,⟨(R u120 Z2815 120),(R Z6014 u68 68),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z281,(R Z4044 u8 8),(R (R Z7587 u64 64) u92 92),Z281⟩,⟨Z1363,(R (R Z4881 u8 8) u103 103),Z1363,Z1363⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5465 u103 103),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3044,(R (R Z6192 u74 74) u92 92),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4320,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),Z5122,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z5622 u60 60) u124 124),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3357,Z6442,Z3357,Z3357⟩⟩,⟨⟨Z962,(R Z4560 u103 103),Z962,Z962⟩,⟨Z1821,Z5234,Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R (R Z5786 u60 60) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3633,Z6654,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R Z7008 u64 64),(R u65 Z67 65)⟩,⟨(R u24 Z1158 24),(R Z4804 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2083,Z5381,Z2083,Z2083⟩,⟨(R u120 Z2880 120),Z6048,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z299,Z4164,(R (R Z7722 u64 64) u92 92),Z299⟩,⟨Z1414,Z5063,Z1414,Z1414⟩,⟨(R u109 Z2325 109),(R (R Z5500 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3175,(R Z6256 u75 75),Z3175,Z3175⟩⟩,⟨⟨(R Z776 u75 75),Z4364,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1594 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z5666,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3430,(R Z6524 u92 92),Z3430,Z3430⟩⟩,⟨⟨Z989,(R (R (R Z4640 u60 60) u103 103) u124 124),Z989,Z989⟩,⟨(R u108 Z1855 108),Z5258,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z5827 u103 103),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3677,Z6683,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3985 u8 8),(R Z7207 u74 74),(R u65 Z127 65)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z4829 u8 8),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2145,Z5410,Z2145,Z2145⟩,⟨(R u113 Z2934 113),Z6092,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z347,(R Z4224 u103 103),(R Z7762 u64 64),Z347⟩,⟨(R u93 Z1489 93),Z5081,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),(R (R Z5539 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3235 u64 64),(R Z6360 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4416,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R (R Z5175 u60 60) u124 124),Z1723,Z1723⟩,⟨Z2522,Z5716,Z2522,Z2522⟩,⟨Z3495,Z6564,Z3495,Z3495⟩⟩,⟨⟨Z1005,(R (R Z4727 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1936,(R Z5286 u103 103),Z1936,Z1936⟩,⟨Z2743,(R Z5875 u68 68),Z2743,Z2743⟩,⟨Z3733,(R Z6722 u68 68),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3795,(R (R Z6831 u68 68) u92 92),(R u1 Z16 1)⟩,⟨Z1091,(R Z4771 u8 8),Z1091,Z1091⟩,⟨Z1980,(R Z5319 u103 103),Z1980,Z1980⟩,⟨Z2779,(R (R Z5988 u68 68) u92 92),Z2779,Z2779⟩⟩,⟨⟨Z247,(R (R Z4017 u8 8) u103 103),(R Z7538 u64 64),Z247⟩,⟨Z1328,(R (R Z4860 u8 8) u103 103),Z1328,Z1328⟩,⟨(R u108 Z2217 108),(R Z5446 u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2999,Z6152,Z2999,Z2999⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4303 u60 60) u124 124),(R Z7848 u64 64),(R Z483 u12 12)⟩,⟨(R u29 Z1509 29),Z5106,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2433 u103 103),(R (R Z5595 u60 60) u124 124),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3325,Z6412,Z3325,Z3325⟩⟩,⟨⟨Z926,Z4529,Z926,Z926⟩,⟨Z1783,Z5212,Z1783,Z1783⟩,⟨(R u113 Z2558 113),(R (R Z5744 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3585,Z6606,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3843,(R (R Z6862 u64 64) u68 68),(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),(R (R Z4791 u8 8) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2032,Z5353,Z2032,Z2032⟩,⟨(R u120 Z2822 120),(R Z6022 u68 68),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z287,Z4124,Z7607,Z287⟩,⟨Z1369,(R Z4888 u8 8),Z1369,Z1369⟩,⟨(R u45 Z2312 45),(R Z5473 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3048 u124 124),(R Z6204 u74 74),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z688,Z4330,Z688,Z688⟩,⟨(R u29 Z1565 29),Z5127,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3375,(R Z6494 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z970,Z4588,Z970,Z970⟩,⟨Z1828,(R Z5239 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R Z5794 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3641,Z6662,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R (R Z7052 u64 64) u74 74),Z88⟩,⟨(R Z1195 u88 88),(R Z4811 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2095 45),(R (R Z5387 u60 60) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6060 u92 92),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z317,Z4184,(R (R Z7731 u64 64) u92 92),Z317⟩,⟨(R (R Z1437 u12 12) u60 60),Z5067,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2330 45),(R (R Z5507 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3182 u64 64),(R Z6270 u75 75),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4380,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5149 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z5679,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,Z6534,Z3455,Z3455⟩⟩,⟨⟨Z993,(R (R Z4662 u60 60) u124 124),Z993,Z993⟩,⟨(R Z1867 u68 68),Z5262,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u120 Z2667 120),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3690,Z6690,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z3992 u8 8),(R (R Z7291 u64 64) u74 74),(R (R Z163 u8 8) u12 12)⟩,⟨Z1278,(R Z4837 u8 8),Z1278,Z1278⟩,⟨(R Z2157 u44 44),Z5417,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2963,(R Z6102 u74 74),Z2963,Z2963⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4244 u60 60) u124 124),Z7771,(R Z351 u103 103)⟩,⟨(R u93 Z1493 93),Z5087,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),(R (R Z5548 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3259,Z6368,Z3259,Z3259⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4440 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5182,Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z5720,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3503,(R Z6568 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z1009,(R Z4751 u8 8),Z1009,Z1009⟩,⟨Z1945,(R (R Z5295 u60 60) u124 124),Z1945,Z1945⟩,⟨(R Z2755 u56 56),Z5931,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3739,(R (R Z6758 u68 68) u74 74),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R Z6840 u68 68),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z4776 u8 8) u103 103),Z1105,Z1105⟩,⟨Z1987,Z5328,Z1987,Z1987⟩,⟨Z2801,(R Z5995 u68 68),Z2801,Z2801⟩⟩,⟨⟨Z265,(R Z4024 u8 8),Z7543,Z265⟩,⟨Z1351,(R Z4867 u8 8),Z1351,Z1351⟩,⟨(R u108 Z2269 108),(R Z5456 u103 103),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3018,Z6162,Z3018,Z3018⟩⟩,⟨⟨Z531,Z4310,Z531,Z531⟩,⟨(R u93 Z1530 93),Z5113,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5605 u60 60) u124 124),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3333,Z6420,Z3333,Z3333⟩⟩,⟨⟨Z931,(R (R Z4544 u60 60) u124 124),Z931,Z931⟩,⟨Z1811,Z5216,Z1811,Z1811⟩,⟨(R u49 Z2578 49),(R (R Z5751 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3595,Z6614,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3855,(R Z6876 u68 68),(R u1 Z38 1)⟩,⟨Z1146,(R (R (R Z4796 u8 8) u60 60) u124 124),Z1146,Z1146⟩,⟨(R u120 Z2068 120),(R (R Z5360 u60 60) u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2867 120),(R (R Z6028 u64 64) u68 68),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z291,Z4132,(R Z7629 u64 64),Z291⟩,⟨Z1401,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z5480,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,(R Z6216 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R Z695 u16 16),Z4336,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1569 29),Z5133,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2492 49),(R (R Z5650 u60 60) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3385,(R Z6502 u92 92),Z3385,Z3385⟩⟩,⟨⟨Z980,Z4604,Z980,Z980⟩,⟨Z1837,Z5245,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3647,(R Z6670 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R Z7106 u64 64),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),(R Z4816 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,Z6070,Z2893,Z2893⟩⟩,⟨⟨(R Z323 u8 8),Z4194,Z7737,(R Z323 u8 8)⟩,⟨(R u29 Z1475 29),Z5072,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2334 45),(R Z5524 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,(R Z6278 u75 75),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4387,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5160,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z5691,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,Z6546,Z3462,Z3462⟩⟩,⟨⟨Z997,(R (R Z4683 u60 60) u124 124),Z997,Z997⟩,⟨(R u45 Z1886 45),Z5268,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2687 49),(R (R Z5851 u60 60) u124 124),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3703,(R Z6698 u64 64),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z3996 u8 8),(R Z7390 u75 75),(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1292 93),(R (R Z4841 u8 8) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2173 108),(R Z5423 u103 103),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2978,Z6120,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z388 80),Z4252,(R Z7793 u64 64),(R u80 Z388 80)⟩,⟨(R u93 Z1497 93),Z5091,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),(R (R Z5556 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3292 120),Z6380,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z883,Z4466,Z883,Z883⟩,⟨Z1753,Z5192,Z1753,Z1753⟩,⟨(R u49 Z2530 49),(R Z5725 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3545,Z6580,Z3545,Z3545⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4755 u8 8),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1954,Z5301,Z1954,Z1954⟩,⟨(R u120 Z2764 120),(R Z5956 u68 68),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3759,(R Z6797 u68 68),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R Z6808 u68 68),(R u1 Z5 1)⟩,⟨(R u29 Z1044 29),(R (R Z4760 u8 8) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1969,(R (R Z5311 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u120 Z2772 120),(R (R Z5966 u68 68) u75 75),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4004 u8 8),Z7497,(R u1 Z206 1)⟩,⟨Z1309,(R Z4850 u8 8),Z1309,Z1309⟩,⟨Z2204,Z5434,Z2204,Z2204⟩,⟨Z2991,Z6134,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z415 1),Z4276,(R Z7811 u64 64),(R u1 Z415 1)⟩,⟨(R u29 Z1502 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2396 45),(R (R Z5574 u60 60) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3313 u124 124),Z6396,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z908,(R (R Z4502 u60 60) u124 124),Z908,Z908⟩,⟨Z1761,Z5201,Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R Z5731 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3553,Z6590,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,(R Z6848 u68 68),(R u65 Z26 65)⟩,⟨Z1114,(R Z4784 u8 8),Z1114,Z1114⟩,⟨Z1995,Z5342,Z1995,Z1995⟩,⟨(R Z2810 u56 56),(R Z6008 u68 68),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z273 u8 8),(R (R (R Z4039 u8 8) u60 60) u124 124),(R Z7578 u92 92),(R Z273 u8 8)⟩,⟨(R Z1358 u74 74),(R Z4875 u8 8),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2279 108),Z5462,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3041,(R Z6180 u74 74),Z3041,Z3041⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4316,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1535 93),Z5118,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2470 80),(R (R Z5614 u60 60) u124 124),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3352,Z6434,Z3352,Z3352⟩⟩,⟨⟨Z957,Z4553,Z957,Z957⟩,⟨(R Z1817 u103 103),Z5228,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3619,Z6624,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R (R Z6991 u64 64) u92 92),(R u1 Z43 1)⟩,⟨(R u24 Z1152 24),(R Z4801 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u120 Z2075 120),Z5377,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2874 120),(R Z6038 u75 75),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z296,Z4152,(R (R Z7704 u64 64) u92 92),Z296⟩,⟨(R (R Z1410 u75 75) u92 92),Z5060,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2322 109),(R (R Z5491 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6242 u75 75),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4357 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5140 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2498 49),Z5656,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3422,(R Z6516 u92 92),Z3422,Z3422⟩⟩,⟨⟨Z985,(R Z4628 u103 103),Z985,Z985⟩,⟨(R u108 Z1849 108),(R (R Z5255 u60 60) u124 124),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z5815 u60 60) u124 124),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3665,Z6680,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3980 u8 8),(R Z7162 u64 64),(R u1 Z103 1)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z4826 u8 8),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2133,Z5403,Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z6086,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z334,Z4210,(R Z7747 u64 64),Z334⟩,⟨(R u93 Z1486 93),Z5078,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),(R Z5534 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3229,Z6350,Z3229,Z3229⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4410 u60 60) u124 124),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z5707,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,Z6556,Z3489,Z3489⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z4723 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1920 u103 103),Z5280,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z5868,Z2731,Z2731⟩,⟨Z3719,(R Z6711 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R (R Z6817 u64 64) u68 68),(R u1 Z12 1)⟩,⟨(R u93 Z1082 93),(R Z4768 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,Z5316,Z1974,Z1974⟩,⟨(R u120 Z2776 120),(R Z5978 u68 68),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4012 u8 8),(R (R Z7521 u64 64) u92 92),(R u65 Z232 65)⟩,⟨Z1322,(R Z4857 u8 8),Z1322,Z1322⟩,⟨(R Z2210 u44 44),Z5441,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2995 u124 124),Z6146,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z466,Z4293,(R Z7842 u64 64),Z466⟩,⟨(R u29 Z1506 29),Z5103,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),(R (R Z5584 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3320,(R Z6406 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z923,Z4520,Z923,Z923⟩,⟨Z1770,Z5207,Z1770,Z1770⟩,⟨(R u113 Z2555 113),Z5737,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,(R Z6598 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R (R Z6855 u64 64) u68 68),(R u65 Z30 65)⟩,⟨Z1139,(R Z4788 u8 8),Z1139,Z1139⟩,⟨Z2002,(R (R Z5349 u60 60) u124 124),Z2002,Z2002⟩,⟨(R u120 Z2817 120),(R Z6016 u68 68),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z283,(R Z4046 u8 8),Z7588,Z283⟩,⟨Z1364,(R (R Z4882 u8 8) u103 103),Z1364,Z1364⟩,⟨(R (R u108 Z2289 108) u124 124),Z5466,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3045,(R Z6194 u74 74),Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4322,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2477 80),Z5623,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3359,Z6444,Z3359,Z3359⟩⟩,⟨⟨Z967,Z4568,Z967,Z967⟩,⟨Z1822,Z5235,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R (R Z5787 u60 60) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3635,Z6656,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,Z7011,(R u65 Z68 65)⟩,⟨Z1167,(R (R Z4805 u8 8) u103 103),Z1167,Z1167⟩,⟨(R u45 Z2084 45),(R Z5382 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2883 120),Z6050,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z300,(R (R Z4178 u60 60) u124 124),(R Z7725 u92 92),Z300⟩,⟨Z1415,Z5064,Z1415,Z1415⟩,⟨(R u109 Z2326 109),Z5501,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3176,(R Z6258 u75 75),Z3176,Z3176⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4366,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1595 93),Z5146,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),(R (R Z5669 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,(R Z6528 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u24 Z990 24),(R Z4644 u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1856,Z5259,Z1856,Z1856⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R (R Z5829 u60 60) u103 103) u124 124),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3680,Z6684,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3986 u8 8),(R Z7257 u74 74),(R u65 Z130 65)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R Z4830 u8 8) u103 103),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2146,Z5411,Z2146,Z2146⟩,⟨Z2942,Z6094,Z2942,Z2942⟩⟩,⟨⟨(R Z348 u103 103),Z4234,(R Z7765 u64 64),(R Z348 u103 103)⟩,⟨(R u93 Z1490 93),Z5083,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z5541,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3237,Z6362,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4422,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z5176,Z1733,Z1733⟩,⟨(R u49 Z2523 49),(R Z5717 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,(R Z6565 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u24 Z1006 24),(R (R Z4728 u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1937,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1937,Z1937⟩,⟨Z2751,Z5879,Z2751,Z2751⟩,⟨Z3735,(R Z6735 u68 68),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R (R Z6833 u68 68) u92 92),(R u1 Z18 1)⟩,⟨Z1095,(R Z4773 u8 8),Z1095,Z1095⟩,⟨Z1983,Z5322,Z1983,Z1983⟩,⟨Z2780,(R Z5990 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z255,(R (R Z4018 u8 8) u103 103),Z7540,Z255⟩,⟨Z1329,(R Z4861 u8 8),Z1329,Z1329⟩,⟨(R u108 Z2220 108),Z5449,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3011,Z6154,Z3011,Z3011⟩⟩,⟨⟨Z524,Z4305,Z524,Z524⟩,⟨(R u29 Z1510 29),(R Z5107 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z5599,Z2435,Z2435⟩,⟨Z3326,Z6414,Z3326,Z3326⟩⟩,⟨⟨Z927,Z4536,Z927,Z927⟩,⟨Z1787,Z5213,Z1787,Z1787⟩,⟨Z2575,Z5745,Z2575,Z2575⟩,⟨Z3586,Z6608,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z35,Z3848,(R Z6871 u68 68),Z35⟩,⟨(R Z1143 u88 88),(R Z4792 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2035,Z5354,Z2035,Z2035⟩,⟨Z2828,(R Z6024 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z288,Z4126,(R Z7611 u64 64),Z288⟩,⟨Z1370,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z5474,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3049 u124 124),(R Z6210 u74 74),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z689,Z4332,Z689,Z689⟩,⟨(R u29 Z1566 29),Z5129,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2481 80),(R (R Z5640 u60 60) u124 124),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3378,(R Z6496 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z971,(R Z4592 u103 103),Z971,Z971⟩,⟨Z1830,Z5240,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z5797,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3642,Z6664,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R (R Z7067 u64 64) u75 75),(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),(R Z4812 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2096 45),Z5388,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6062,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z318,Z4186,Z7733,Z318⟩,⟨(R u29 Z1468 29),Z5068,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z5512,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,(R Z6272 u75 75),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4381,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5154 u60 60) u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2511 113),(R Z5682 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,Z6536,Z3456,Z3456⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z4663 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1871,Z5263,Z1871,Z1871⟩,⟨(R u120 Z2673 120),(R (R Z5840 u60 60) u124 124),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3691,Z6692,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3993 u8 8),(R Z7312 u75 75),(R Z164 u8 8)⟩,⟨(R u93 Z1281 93),(R Z4838 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u44 44),Z5418,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2965,(R Z6106 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R Z352 u103 103),Z4246,(R Z7775 u64 64),(R Z352 u103 103)⟩,⟨(R u93 Z1494 93),Z5088,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R Z5551 u103 103),Z2382,Z2382⟩,⟨Z3260,Z6369,Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4452,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,(R (R Z5184 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R (R Z5722 u60 60) u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3505,Z6570,Z3505,Z3505⟩⟩,⟨⟨Z1019,(R Z4752 u8 8),Z1019,Z1019⟩,⟨Z1946,Z5296,Z1946,Z1946⟩,⟨(R Z2757 u56 56),Z5935,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3741,(R (R Z6770 u68 68) u75 75),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R Z6842 u68 68),(R u65 Z22 65)⟩,⟨(R u24 Z1107 24),(R Z4777 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1989,Z5330,Z1989,Z1989⟩,⟨Z2804,(R Z5996 u68 68),Z2804,Z2804⟩⟩,⟨⟨Z267,(R Z4028 u8 8),Z7544,Z267⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z4868 u8 8) u103 103),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2270 108),Z5457,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3021 u60 60),Z6164,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z533 u12 12),Z4312,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1531 93),Z5114,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5606,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3335,Z6426,Z3335,Z3335⟩⟩,⟨⟨Z932,Z4546,Z932,Z932⟩,⟨(R Z1812 u103 103),Z5217,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),Z5752,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,Z6616,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3857,(R (R Z6880 u64 64) u68 68),(R u1 Z39 1)⟩,⟨(R Z1147 u88 88),(R Z4797 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2069,Z5368,Z2069,Z2069⟩,⟨(R u120 Z2868 120),Z6030,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z292,Z4133,(R Z7688 u92 92),Z292⟩,⟨Z1404,(R Z4903 u8 8),Z1404,Z1404⟩,⟨(R u109 Z2317 109),(R Z5483 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6218 u74 74),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4338 u103 103),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u93 Z1580 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2493 49),(R (R Z5651 u60 60) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3390,(R Z6504 u92 92),Z3390,Z3390⟩⟩,⟨⟨Z981,(R (R Z4612 u60 60) u124 124),Z981,Z981⟩,⟨(R Z1843 u44 44),Z5246,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2617 113),Z5806,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3649,(R Z6672 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3914,(R (R Z7127 u64 64) u92 92),(R u1 Z99 1)⟩,⟨(R u24 Z1202 24),(R Z4817 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2116 109),(R Z5396 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z6078,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z324 u8 8),Z4196,(R Z7740 u64 64),(R Z324 u8 8)⟩,⟨(R u29 Z1476 29),Z5073,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2335 45),Z5527,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,(R Z6280 u75 75),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4388,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5162 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z5699 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z6548,Z3464,Z3464⟩⟩,⟨⟨Z998,(R (R Z4684 u60 60) u124 124),Z998,Z998⟩,⟨Z1894,(R Z5269 u103 103),Z1894,Z1894⟩,⟨(R u49 Z2693 49),Z5852,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3706,(R Z6700 u64 64),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z194,(R Z3997 u8 8),(R (R Z7396 u64 64) u75 75),Z194⟩,⟨(R u93 Z1293 93),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2174 108),(R (R Z5428 u60 60) u124 124),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2979,(R Z6126 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z394 80),Z4254,(R Z7795 u64 64),(R u80 Z394 80)⟩,⟨(R u93 Z1498 93),Z5092,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),(R Z5561 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3294,Z6382,Z3294,Z3294⟩⟩,⟨⟨Z894,Z4469,Z894,Z894⟩,⟨Z1755,Z5193,Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z5726 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3546,Z6582,Z3546,Z3546⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4756 u8 8),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1961,Z5302,Z1961,Z1961⟩,⟨Z2768,(R Z5958 u68 68),Z2768,Z2768⟩,⟨Z3761,(R Z6798 u68 68),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3767,(R Z6809 u68 68),(R u1 Z7 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1971,Z5312,Z1971,Z1971⟩,⟨(R u120 Z2773 120),(R (R Z5968 u68 68) u75 75),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4006 u8 8),(R Z7500 u64 64),(R u1 Z207 1)⟩,⟨Z1310,(R (R Z4851 u8 8) u103 103),Z1310,Z1310⟩,⟨Z2205,(R Z5435 u103 103),Z2205,Z2205⟩,⟨Z2992,Z6136,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z421 1),Z4280,(R Z7814 u64 64),(R u1 Z421 1)⟩,⟨(R u29 Z1503 29),Z5100,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2397 45),(R (R Z5578 u60 60) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3317,(R Z6398 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z920,(R (R Z4503 u60 60) u124 124),Z920,Z920⟩,⟨Z1762,Z5202,Z1762,Z1762⟩,⟨(R u113 Z2552 113),Z5733,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3555,Z6592,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,(R Z6850 u68 68),(R u65 Z27 65)⟩,⟨Z1120,(R Z4785 u8 8),Z1120,Z1120⟩,⟨Z1996,Z5343,Z1996,Z1996⟩,⟨(R Z2811 u56 56),(R Z6010 u68 68),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z276,(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z7580 u92 92),Z276⟩,⟨(R (R Z1359 u74 74) u92 92),(R (R Z4877 u8 8) u103 103),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5463,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3042,(R Z6182 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4317,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1536 93),(R Z5119 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2471 80),Z5618,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3353,Z6436,Z3353,Z3353⟩⟩,⟨⟨Z959,Z4556,Z959,Z959⟩,⟨Z1818,Z5230,Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z5766 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3620,(R Z6626 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z6992,(R u1 Z44 1)⟩,⟨(R u24 Z1154 24),(R Z4802 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u120 Z2076 120),(R (R Z5379 u60 60) u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2877 120),(R Z6040 u75 75),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z297,Z4156,(R Z7706 u92 92),Z297⟩,⟨(R (R Z1411 u75 75) u92 92),Z5061,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2323 109),Z5492,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6252 u75 75) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z750,(R (R Z4360 u60 60) u124 124),Z750,Z750⟩,⟨(R u93 Z1592 93),Z5141,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2502 49),(R (R Z5660 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3424,(R Z6518 u92 92),Z3424,Z3424⟩⟩,⟨⟨Z986,(R Z4632 u103 103),Z986,Z986⟩,⟨Z1850,Z5256,Z1850,Z1850⟩,⟨(R Z2651 u56 56),(R Z5818 u103 103),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3672,Z6681,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3982 u8 8),Z7165,(R u1 Z104 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z4827 u8 8),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2136,(R (R Z5405 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z6088,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z340,Z4212,(R Z7758 u64 64),Z340⟩,⟨(R u93 Z1487 93),Z5079,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z5535,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3232 u64 64),Z6352,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4412 u60 60) u124 124),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5170 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2520 113),Z5708,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3491,Z6560,Z3491,Z3491⟩⟩,⟨⟨Z1003,(R (R Z4724 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1924,(R (R Z5282 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2734,(R (R Z5872 u60 60) u124 124),Z2734,Z2734⟩,⟨Z3722,(R Z6712 u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3793,(R (R Z6829 u68 68) u92 92),(R u1 Z13 1)⟩,⟨(R u93 Z1083 93),(R Z4769 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,Z5317,Z1975,Z1975⟩,⟨Z2777,(R Z5980 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),(R Z4013 u8 8),Z7523,(R u65 Z233 65)⟩,⟨Z1323,(R Z4858 u8 8),Z1323,Z1323⟩,⟨(R Z2211 u44 44),Z5442,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2996 u124 124),Z6148,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z477,Z4296,Z7844,Z477⟩,⟨(R u29 Z1507 29),Z5104,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),(R (R Z5585 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3321,(R Z6408 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z924,(R Z4521 u103 103),Z924,Z924⟩,⟨Z1772,Z5209,Z1772,Z1772⟩,⟨(R u113 Z2556 113),(R (R Z5740 u60 60) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3581,(R Z6599 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z6857 u68 68),(R u65 Z31 65)⟩,⟨Z1140,(R Z4789 u8 8),Z1140,Z1140⟩,⟨Z2030,Z5350,Z2030,Z2030⟩,⟨(R u120 Z2818 120),(R Z6018 u68 68),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z285,(R Z4048 u8 8),Z7589,Z285⟩,⟨Z1366,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1366,Z1366⟩,⟨(R u45 Z2297 45),(R (R Z5470 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3046 u124 124),(R Z6196 u74 74),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4326,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),Z5125,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2478 108),Z5624,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3372,(R Z6446 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z968,(R (R Z4577 u60 60) u124 124),Z968,Z968⟩,⟨Z1824,Z5236,Z1824,Z1824⟩,⟨(R u113 Z2604 113),(R Z5791 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3637,Z6658,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R Z7015 u64 64),(R u65 Z71 65)⟩,⟨Z1186,(R Z4806 u8 8),Z1186,Z1186⟩,⟨(R u45 Z2089 45),Z5383,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2887 120),Z6052,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z314,(R (R Z4179 u60 60) u124 124),(R (R Z7726 u64 64) u92 92),Z314⟩,⟨Z1418,(R Z5065 u103 103),Z1418,Z1418⟩,⟨(R u109 Z2328 109),Z5502,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3179 u64 64),(R Z6260 u75 75),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 Z805 80),Z4368,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1606,Z5147,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z5675,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,(R (R Z6531 u64 64) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z991,(R Z4648 u103 103),Z991,Z991⟩,⟨(R u108 Z1858 108),(R Z5260 u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 Z2660 120),(R Z5831 u103 103),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3684,(R Z6686 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z3989 u8 8),(R (R Z7271 u64 64) u74 74),(R (R Z139 u68 68) u75 75)⟩,⟨Z1254,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1254,Z1254⟩,⟨Z2154,(R (R Z5415 u60 60) u124 124),Z2154,Z2154⟩,⟨Z2946,(R Z6098 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z349 u103 103),Z4236,(R Z7767 u64 64),(R Z349 u103 103)⟩,⟨(R u93 Z1491 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z5542,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,Z6364,Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4426,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z5177,Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z5718,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R Z6566 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u24 Z1007 24),Z4730,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1940,(R Z5290 u103 103),Z1940,Z1940⟩,⟨Z2752,(R Z5890 u75 75),Z2752,Z2752⟩,⟨Z3737,(R Z6739 u68 68),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R (R (R Z6838 u64 64) u68 68) u92 92),(R u65 Z19 65)⟩,⟨(R u24 Z1098 24),(R Z4774 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1984,(R (R Z5324 u60 60) u124 124),Z1984,Z1984⟩,⟨Z2785,(R Z5992 u68 68),Z2785,Z2785⟩⟩,⟨⟨Z256,(R (R Z4020 u8 8) u103 103),Z7541,Z256⟩,⟨Z1330,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1330,Z1330⟩,⟨(R u108 Z2223 108),(R (R Z5451 u60 60) u124 124),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3015,Z6156,Z3015,Z3015⟩⟩,⟨⟨Z525,Z4306,Z525,Z525⟩,⟨(R u93 Z1527 93),Z5108,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5600 u103 103),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3327,Z6416,Z3327,Z3327⟩⟩,⟨⟨Z929,(R (R Z4542 u60 60) u124 124),Z929,Z929⟩,⟨Z1788,(R Z5214 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2576 49),Z5746,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3589,Z6610,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3852,(R Z6872 u68 68),(R u1 Z36 1)⟩,⟨(R Z1144 u88 88),(R Z4793 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,Z5357,Z2041,Z2041⟩,⟨Z2831,(R (R Z6026 u64 64) u68 68),Z2831,Z2831⟩⟩,⟨⟨Z289,Z4128,(R Z7622 u64 64),Z289⟩,⟨Z1376,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1376,Z1376⟩,⟨(R u109 Z2314 109),Z5476,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3050 u124 124),(R Z6212 u74 74),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4333,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5130 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),(R (R Z5644 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,(R Z6498 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z972,Z4596,Z972,Z972⟩,⟨Z1831,Z5242,Z1831,Z1831⟩,⟨(R u113 Z2614 113),(R (R Z5799 u60 60) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3644,Z6666,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,Z7082,(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),(R Z4814 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2107,Z5389,Z2107,Z2107⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6066,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z320,Z4188,Z7735,Z320⟩,⟨(R u29 Z1471 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),(R (R Z5518 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,(R Z6274 u75 75),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4384,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1659,(R Z5157 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2512 113),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,Z6538,Z3458,Z3458⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4664 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u45 Z1873 45),(R (R Z5265 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2678 u124 124),(R (R Z5844 u60 60) u124 124),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3697,Z6694,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z3994 u8 8),(R (R Z7376 u64 64) u75 75),(R Z165 u12 12)⟩,⟨(R u93 Z1286 93),(R Z4839 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2164 108),Z5419,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2968 u60 60),Z6114,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z381 80),Z4248,(R Z7786 u64 64),(R u80 Z381 80)⟩,⟨(R u93 Z1495 93),Z5089,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z5552,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3261,Z6371,Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4458 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R (R Z5190 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2528 49),Z5723,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,Z6572,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z4753 u8 8),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1948,Z5297,Z1948,Z1948⟩,⟨(R u120 Z2762 120),Z5942,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3756,(R (R Z6773 u68 68) u75 75),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R Z6843 u68 68),(R u65 Z23 65)⟩,⟨(R u24 Z1108 24),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1990,Z5331,Z1990,Z1990⟩,⟨Z2805,(R Z5998 u68 68),Z2805,Z2805⟩⟩,⟨⟨(R Z268 u8 8),(R Z4032 u8 8),(R Z7545 u64 64),(R Z268 u8 8)⟩,⟨(R Z1355 u92 92),(R Z4869 u8 8),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5458,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3023 u60 60),(R Z6166 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z534 u12 12),Z4313,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1532 93),Z5115,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5607,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3337,Z6428,Z3337,Z3337⟩⟩,⟨⟨Z933,Z4548,Z933,Z933⟩,⟨(R Z1813 u103 103),(R (R Z5219 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),(R Z5753 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3614,Z6618,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R (R Z6882 u64 64) u68 68),(R u1 Z40 1)⟩,⟨Z1148,(R Z4798 u8 8),Z1148,Z1148⟩,⟨(R u120 Z2072 120),Z5373,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2869 120),Z6032,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z293,Z4136,(R Z7691 u92 92),Z293⟩,⟨(R (R Z1407 u75 75) u92 92),Z5057,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2319 109),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6224 u74 74),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z724,(R Z4340 u103 103),Z724,Z724⟩,⟨(R u93 Z1581 93),Z5136,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z5652,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3412,(R Z6510 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z982,Z4613,Z982,Z982⟩,⟨Z1845,(R Z5250 u103 103),Z1845,Z1845⟩,⟨Z2626,(R (R Z5808 u60 60) u124 124),Z2626,Z2626⟩,⟨Z3651,Z6674,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3922,Z7128,(R u1 Z100 1)⟩,⟨(R u24 Z1203 24),(R (R Z4818 u8 8) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2121 109),Z5398,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2901 49),Z6080,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z325 u8 8),Z4197,Z7742,(R Z325 u8 8)⟩,⟨(R u29 Z1483 29),Z5074,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2336 45),(R (R Z5529 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3209,(R Z6286 u75 75),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4392 u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5163,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z5701,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,Z6550,Z3465,Z3465⟩⟩,⟨⟨Z999,(R (R Z4699 u60 60) u124 124),Z999,Z999⟩,⟨(R u109 Z1905 109),(R (R Z5274 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3707,Z6704,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4000 u8 8),(R Z7490 u92 92),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),(R Z4847 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2176 108),Z5429,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2982,(R Z6128 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4256,(R Z7807 u64 64),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1499 93),Z5093,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u120 Z3298 120),Z6384,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z904,Z4470,Z904,Z904⟩,⟨Z1756,Z5195,Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z5727 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,Z6584,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z4757 u8 8),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1962,(R (R Z5304 u60 60) u124 124),Z1962,Z1962⟩,⟨Z2769,(R Z5960 u68 68),Z2769,Z2769⟩,⟨Z3762,(R Z6800 u68 68),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36074 ok36074)
