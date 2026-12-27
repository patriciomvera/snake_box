import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s34953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248985325) (lf 9076680879959936892964) (lf 57349)) (node (lf 48929945346069) (lf 10469531676) (lf 48929945346069) (lf 48929945346069)) (node (lf 16443154581) (lf 8264898035527627112476) (lf 16443154581) (lf 16443154581)) (node (lf 48934106587159) (lf 13959913552) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 13356032135) (lf 3359007) (lf 13356032135) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 900818892459933748) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074925) (lf 8265105202209998159902) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 6493884492663606050824) (lf 794719) (lf 794719))) (node (node (lf 1171471) (lf 3178833) (lf 1171471) (lf 1171471)) (node (lf 11745452171) (lf 7822104113566684741648) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 7896161322331974303790) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 118756785979406) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944596496403) (lf 98966985793588) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403384938639) (lf 85772107743256) (lf 131403384938639) (lf 131403384938639)) (node (lf 15839396036) (lf 698139315498287116) (lf 15839396036) (lf 15839396036)) (node (lf 7449927727) (lf 118758396592166) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1204363) (lf 17248821441) (lf 9445705840024416354352) (lf 1204363)) (node (lf 972861642219094152) (lf 963857187447529502) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12282290327) (lf 6715425576528734748700) (lf 12282290327) (lf 12282290327)) (node (lf 8191327264458147414166) (lf 972867689868099620) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 92919001325703) (lf 3326247) (lf 92919001325703) (lf 92919001325703)) (node (lf 100617059377319) (lf 13087719478) (lf 100617059377319) (lf 100617059377319)) (node (lf 532543) (lf 7822239234749645635624) (lf 532543) (lf 532543)) (node (lf 12986944728738600517712) (lf 114358336749576) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10671497359) (lf 3359067) (lf 10671497359) (lf 10671497359)) (node (lf 90673421184014633310388236) (lf 7822131135164449013776) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259987013) (lf 7822284278442500816950) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 91269397528596) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321931657349) (lf 954852740864573456) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416605713) (lf 7084324427007554584600) (lf 35737416605713) (lf 35737416605713)) (node (lf 130856783577230) (lf 698140415144149006) (lf 130856783577230) (lf 130856783577230)) (node (lf 1675403390463279188) (lf 108864805060676) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 4630814725) (lf 4630814725)) (node (lf 103364630364308) (lf 900812289283219496) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953493673) (lf 7822320292945868685340) (lf 12953493673) (lf 12953493673)) (node (lf 12691792317210438565960) (lf 1153012774474874918) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 7379454317793767399556) (lf 3359031) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727112241161) (lf 963880277192015939) (lf 57727112241161) (lf 57727112241161)) (node (lf 11806492703664705601584) (lf 7379481350381815316524) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 942181) (lf 8560181037701221892104) (lf 942181) (lf 942181))) (node (node (lf 44533509398543) (lf 3228009) (lf 44533509398543) (lf 44533509398543)) (node (lf 130304812884133) (lf 8264925050528321617936) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 8265096213702441074752) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 90170020102166) (lf 15503777959) (lf 15503777959))) (node (node (lf 30238247673875) (lf 900809545872900120) (lf 30238247673875) (lf 30238247673875)) (node (lf 864788446912544912) (lf 7822239225953552613400) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 738675560972320788) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 130855843250256) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4764803079) (lf 3227925) (lf 4764803079) (lf 4764803079)) (node (lf 1335331) (lf 954870334929666092) (lf 1335331) (lf 1335331)) (node (lf 417835) (lf 6715425577628246376478) (lf 417835) (lf 417835)) (node (lf 15101272217) (lf 1098986071620747332) (lf 15101272217) (lf 15101272217))) (node (node (lf 9887580933094851559428) (lf 3547567) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 128104447402121) (lf 14362001443) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728707) (lf 109962706092076) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 140746884644876) (lf 1892515) (lf 1892515))) (node (node (lf 936828446616682632) (lf 3277173) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 91276186993368266130636814) (lf 8265042144118633463824) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502109321) (lf 698139315229851656) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 91270471270436) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879239) (lf 756694358065217564) (lf 118207768879239) (lf 118207768879239)) (node (lf 29140480991253) (lf 117657945423896) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 891797948437413910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249001705) (lf 140753998184566) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 548871) (lf 17181868220) (lf 9445705833427346587684) (lf 548871)) (node (lf 1261056275853262868) (lf 878296495940796446) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9002857884217955877012) (lf 6715389547731715719196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 15838961772) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 22541666230281) (lf 3490079) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517145063557) (lf 1008905279020490804) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559197) (lf 7379472340983537303592) (lf 12953559197) (lf 12953559197)) (node (lf 778271) (lf 6493893499862860808200) (lf 778271) (lf 778271))) (node (node (lf 25840603750411) (lf 3391829) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941055131685) (lf 6346382602065745772560) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 123156980039726) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 6125057700878335901710) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801155093) (lf 878288798419763216) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651726) (lf 7822131139562495524888) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966988999) (lf 747682759690207244) (lf 14966988999) (lf 14966988999)) (node (lf 131407344877742) (lf 134151559610406) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1597587) (lf 3195139) (lf 7969930296323065118788) (lf 1597587)) (node (lf 1286299) (lf 1008893184392585246) (lf 1286299) (lf 1286299)) (node (lf 105015642742935) (lf 8264952078723155656732) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1098968479434702884) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 110510650499205) (lf 3440941) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875364007) (lf 954870336271843392) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228243487) (lf 8265006128515753967656) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976316444752) (lf 134149546344456) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 11745222795) (lf 3539291) (lf 11745222795) (lf 11745222795)) (node (lf 97318390292645) (lf 7895963147455695224848) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 7822320307239519846454) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 114359142055956) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626117) (lf 9663963152) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783085) (lf 94568200896536) (lf 106114751783085) (lf 106114751783085)) (node (lf 184724396580936) (lf 792718756098211854) (lf 184724396580936) (lf 184724396580936)) (node (lf 13724904574675183108148) (lf 130855037943876) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 13221568645) (lf 13221568645)) (node (lf 34636696838159) (lf 13087604776) (lf 34636696838159) (lf 34636696838159)) (node (lf 1482921) (lf 8265096193911231774748) (lf 1482921) (lf 1482921)) (node (lf 119311441764553) (lf 972874286937866288) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 5033271307) (lf 3359035) (lf 5033271307) (lf 5033271307)) (node (lf 57727649128457) (lf 13423370312) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441222253865304112) (lf 6715425585324827770924) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 843843) (lf 8707836055084459556872) (lf 843843) (lf 843843))) (node (node (lf 44533509398537) (lf 3195245) (lf 44533509398537) (lf 44533509398537)) (node (lf 8707655931444491223180) (lf 8264952072126085890064) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 123158187999296) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621353597059760168) (lf 118757322850326) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 47830836387863) (lf 954846689523949592) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 7822284261949826400280) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 891797948303196180) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 135254426697816) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2617434119) (lf 3326231) (lf 2617434119) (lf 2617434119)) (node (lf 417827) (lf 13087637548) (lf 417827) (lf 417827)) (node (lf 1548443) (lf 7379517371482252951582) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 1044943975603830854) (lf 761939) (lf 761939))) (node (node (lf 9731940491) (lf 3260741) (lf 9731940491) (lf 9731940491)) (node (lf 11342749833) (lf 15033172003) (lf 11342749833) (lf 11342749833)) (node (lf 11953940559313576148996) (lf 123156845821996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990851) (lf 8560027917512914272268) (lf 1990851) (lf 1990851))) (node (node (lf 936845489248239752) (lf 3252619) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 131403519221931) (lf 117657408552976) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035209) (lf 747682759421771784) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 114360215797796) (lf 1941613) (lf 1941613))) (node (node (lf 118209782145171) (lf 819744752848519196) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464594523139899412) (lf 6715326497336932417564) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311307530389) (lf 1071941933532561430) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023641) (lf 8560036937906308562980) (lf 2023641) (lf 2023641))))) (node (node (node (node (lf 1138821) (lf 1720445434319454270) (lf 9445777891021384646692) (lf 1138821)) (node (lf 10268893333) (lf 864777994370547742) (lf 10268893333) (lf 10268893333)) (node (lf 65424633258007) (lf 7895981168451274506268) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038389123694614) (lf 16509747227) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 79791760533807327459983364) (lf 3227941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526037914533249156) (lf 864791194952532022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548469) (lf 7379481348182792060968) (lf 1548469) (lf 1548469)) (node (lf 1827031) (lf 7231790284410349322248) (lf 1827031) (lf 1827031))) (node (node (lf 9961448974183116652550) (lf 3359063) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941055082509) (lf 7822122127965194256400) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503909063) (lf 105565196386356) (lf 15503909063) (lf 15503909063)) (node (lf 15906676901) (lf 8560027918612425900046) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840616371656237074) (lf 774698305241579536) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 26941189365801) (lf 6641584554839210524696) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040730767) (lf 936833944040112140) (lf 16040730767) (lf 16040730767)) (node (lf 16577896691) (lf 108863462883376) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 8560262136579375169606) (lf 1409359877)) (node (lf 1286173) (lf 774711505823563816) (lf 1286173) (lf 1286173)) (node (lf 12282405033) (lf 7896026204447548293148) (lf 12282405033) (lf 12282405033)) (node (lf 48934106603545) (lf 882796796832153638) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 110511187435657) (lf 3178801) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322021408760414342) (lf 1008911876090257472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575599) (lf 109962437656616) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441489) (lf 7674638242969750470664) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11745353871) (lf 3440993) (lf 11745353871) (lf 11745353871)) (node (lf 130303739125901) (lf 6641602564839673528336) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852101) (lf 8265096208204882935862) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 134150351650836) (lf 16040927463) (lf 16040927463))) (node (node (lf 6641530511650192507012) (lf 734172511369134104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783057) (lf 7895990173451506008088) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712329) (lf 972862741193359374) (lf 1712329) (lf 1712329)) (node (lf 16443662517) (lf 114362497499206) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 11074183301) (lf 11074183301)) (node (lf 10551960982613777399822) (lf 819749701120606252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581209) (lf 123155772080156) (lf 1581209) (lf 1581209)) (node (lf 123709622509721) (lf 1098975076504469552) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 11476787339) (lf 3506491) (lf 11476787339) (lf 11476787339)) (node (lf 11342766245) (lf 1008922875703066708) (lf 11342766245) (lf 11342766245)) (node (lf 17248559281) (lf 8264952087519248678956) (lf 17248559281) (lf 17248559281)) (node (lf 106994141370981130044981282) (lf 7674485122781442850828) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 97316511015049) (lf 3162479) (lf 97316511015049) (lf 97316511015049)) (node (lf 1433647) (lf 8264961079325340647440) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 117661166649416) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353596925313064) (lf 6125057705276382412822) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 84023517546404981246148614) (lf 1008895936929988632) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 7822320290746845429784) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1071941933398343700) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 140753058660456) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 10134560903) (lf 10134560903)) (node (lf 1466531) (lf 900815593925050414) (lf 1466531) (lf 1466531)) (node (lf 1466539) (lf 7896071241543333707806) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 1071971070926241872) (lf 1826971) (lf 1826971))) (node (node (lf 9731940485) (lf 3211591) (lf 9731940485) (lf 9731940485)) (node (lf 15637815465) (lf 5756068777307456864272) (lf 15637815465) (lf 15637815465)) (node (lf 15369576645) (lf 100067235512366) (lf 15369576645) (lf 15369576645)) (node (lf 7315726437) (lf 6051198666989325418510) (lf 7315726437) (lf 7315726437))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155279) (lf 6346382606463792283672) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560226109437932765320) (lf 936833943771676680) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 200118431989804) (lf 130852890460196) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 6715326495144419672198) (lf 900827138327379996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363716799950764670996) (lf 7895918118056491204636) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 119311307415701) (lf 11007123492) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443580633) (lf 8560081973902582349860) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 1138823) (lf 2105473) (lf 8560262118987189125158) (lf 1138823)) (node (lf 10268876937) (lf 900806791725080606) (lf 10268876937) (lf 10268876937)) (node (lf 11437512784544503578646) (lf 7822203199355556839452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441649815) (lf 747687708499165220) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 79791760605869320014209028) (lf 3162407) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88858040197222780681601030) (lf 954863182198366262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 7822230227550390878248) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 90169080578056) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9731956875) (lf 3539287) (lf 9731956875) (lf 9731956875)) (node (lf 59927477723173) (lf 6346391609265000529936) (lf 59927477723173) (lf 59927477723173)) (node (lf 8486466154191170060422) (lf 7896161325630509187124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 7674638246268285353998) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516071190675) (lf 864770297789153296) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941189333009) (lf 8264898033328603856920) (lf 26941189333009) (lf 26941189333009)) (node (lf 16040845455) (lf 1071941932861472780) (lf 16040845455) (lf 16040845455)) (node (lf 1108019665060905138) (lf 130853695766576) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 810740302842593320) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581239) (lf 7822284264148849655836) (lf 1581239) (lf 1581239)) (node (lf 53332287332425) (lf 1044926383417786406) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 7379382255801213173892) (lf 3375413) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 13087801408) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819226783) (lf 8265105207707556298792) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668560) (lf 7969876220142187741192) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 26939175854093) (lf 3162467) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915728511117) (lf 7084333429808762830864) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166948361) (lf 7822320312737077985344) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 8560027921910960783380) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957683957892) (lf 810737553325326360) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751733905) (lf 7379508360984463310872) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027399313) (lf 1098963530759962638) (lf 14027399313) (lf 14027399313)) (node (lf 2007221) (lf 135253218738246) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1105927) (lf 3244303) (lf 1105927) (lf 1105927)) (node (lf 999886538786652302) (lf 900814494413422636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499763) (lf 8264916051025648255006) (lf 499763) (lf 499763)) (node (lf 14564368585) (lf 936856485035114564) (lf 14564368585) (lf 14564368585))) (node (node (lf 24740957888523) (lf 3440961) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318121824393) (lf 14228414548) (lf 97318121824393) (lf 97318121824393)) (node (lf 614467) (lf 7822284272944942678060) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 90169349013516) (lf 1876131) (lf 1876131))) (node (node (lf 114908697043081) (lf 3482023) (lf 114908697043081) (lf 114908697043081)) (node (lf 25841409253391) (lf 8265006115321614434320) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311039013061) (lf 123159530176596) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638012073) (lf 8560027923010472411158) (lf 15638012073) (lf 15638012073))) (node (node (lf 118207768879251) (lf 13087473688) (lf 118207768879251) (lf 118207768879251)) (node (lf 16308953267) (lf 7896161310237346398232) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 738675561106538518) (lf 64327403610133) (lf 64327403610133)) (node (lf 1112522164304265398) (lf 134156391448686) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 11208351879) (lf 11208351879)) (node (lf 55528894341157) (lf 11677491246) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548349) (lf 109961766567966) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 1071984265065775208) (lf 6510321693) (lf 6510321693))) (node (node (lf 95118293049477) (lf 3342663) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 6641512492847125954576) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 8265006131814288850990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 91268994875406) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 131403384971431) (lf 7379400274593406222360) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906513093) (lf 1098963530357309448) (lf 15906513093) (lf 15906513093)) (node (lf 1941733) (lf 96768163708966) (lf 1941733) (lf 1941733))) (node (node (lf 7896026205551489900678) (lf 963877533110681628) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058213) (lf 6641584557038233780252) (lf 12685058213) (lf 12685058213)) (node (lf 1098997070630109332) (lf 13153894427) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2105577) (lf 7305793448880598712356) (lf 2105577) (lf 2105577)))))) (node (node (node (node (node (lf 90117) (lf 17248919741) (lf 7969885242734605287460) (lf 90117)) (node (lf 48929945346057) (lf 13087506460) (lf 48929945346057) (lf 48929945346057)) (node (lf 103915996881045) (lf 92369446043676) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 14496235547) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 7305658333200028598407) (lf 3408159) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 954862087988478004) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074909) (lf 117658348077086) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 7674476113383164837896) (lf 6510338079) (lf 6510338079))) (node (node (lf 17043571204107) (lf 3211601) (lf 17043571204107) (lf 17043571204107)) (node (lf 15772016811) (lf 7895891089861657165840) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 8265096203806836424750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 130851414065166) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004465171) (lf 1335363) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010555477762724118670) (lf 6346391613663047041048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13960249484) (lf 698140415009931276) (lf 13960249484) (lf 13960249484)) (node (lf 1648378493627318318) (lf 127554489745446) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1335435) (lf 17248821441) (lf 7674737355146901635140) (lf 1335435)) (node (lf 1269787) (lf 963857187447791646) (lf 1269787) (lf 1269787)) (node (lf 16577388711) (lf 7379508363183486566428) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002144061571222) (lf 1044925283906158628) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 110511187370119) (lf 3457321) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218610196615) (lf 900825483422752832) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228309039) (lf 8264961092519480180776) (lf 4228309039) (lf 4228309039)) (node (lf 12987084341976450695256) (lf 118756383326216) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 11745239183) (lf 3391835) (lf 11745239183) (lf 11745239183)) (node (lf 90673421238059478307651596) (lf 86871082516496) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 7896071254737473241142) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 96766955749396) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339658901) (lf 954842291477438480) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416572945) (lf 7379472332187444281368) (lf 35737416572945) (lf 35737416572945)) (node (lf 130856783495310) (lf 10403037198) (lf 130856783495310) (lf 130856783495310)) (node (lf 1675403390463279156) (lf 114362363281476) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 9463472261) (lf 9463472261)) (node (lf 103364630364300) (lf 900827139132686376) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953493657) (lf 8265042150715703230492) (lf 12953493657) (lf 12953493657)) (node (lf 12691760790363645214744) (lf 882802294390292528) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1138699) (lf 3408183) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 963880284506996808) (lf 26940786647049) (lf 26940786647049)) (node (lf 1441222253865320508) (lf 7822203208151649861676) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 827459) (lf 9002902895471056437256) (lf 827459) (lf 827459))) (node (node (lf 26939175837705) (lf 3260777) (lf 26939175837705) (lf 26939175837705)) (node (lf 130303739076749) (lf 95667175669776) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745161) (lf 116561118134336) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 96767089967126) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47830433718291) (lf 900803493190197272) (lf 47830433718291) (lf 47830433718291)) (node (lf 864788446912512144) (lf 8264961083723387158552) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 5839167571) (lf 747682760227078164) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 135253889826896) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1543626759) (lf 3277077) (lf 1543626759) (lf 1543626759)) (node (lf 303139) (lf 963864884028997667) (lf 303139) (lf 303139)) (node (lf 11584834534455200006170) (lf 7084360459103108497438) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14564270233) (lf 1107993270875504708) (lf 14564270233) (lf 14564270233))) (node (node (lf 9887652990688889487364) (lf 3178821) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879653541) (lf 14362632278) (lf 11879653541) (lf 11879653541)) (node (lf 1613893) (lf 7896161321232462676012) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 7231862344203410636812) (lf 1990891) (lf 1990891))) (node (node (lf 7674638247921714299016) (lf 3309941) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 91277957943850287122169870) (lf 109960827043856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 698140414741495816) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 96768029491236) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782161559) (lf 774708756574732316) (lf 118209782161559) (lf 118209782161559)) (node (lf 64324987412517) (lf 123155503644696) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974708232082422267924) (lf 936833944711200790) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105591) (lf 7231871364596804927524) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 155659) (lf 17181802684) (lf 8781695104366632828964) (lf 155659)) (node (lf 1261056275853262856) (lf 783715955963707422) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1499191) (lf 7084324429206577840156) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 15972810779) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 40133852274697) (lf 3522847) (lf 40133852274697) (lf 40133852274697)) (node (lf 6641602578041397330052) (lf 12080930868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581245) (lf 7822194198753371848744) (lf 1581245) (lf 1581245)) (node (lf 15101321431) (lf 7674485120582419595272) (lf 15101321431) (lf 15101321431))) (node (node (lf 25840603750407) (lf 3424597) (lf 25840603750407) (lf 25840603750407)) (node (lf 26941055131661) (lf 6641530507245635469328) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512007) (lf 8264961099116549947444) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 7231862345302922264590) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004465157) (lf 756694357259911184) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959783715618958) (lf 7895918115857467949080) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730823) (lf 792718755963994124) (lf 16040730823) (lf 16040730823)) (node (lf 7986913395) (lf 135251071254566) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 8560262135479863541828) (lf 7158066364012550996100)) (node (lf 1302683) (lf 10940039198) (lf 1302683) (lf 1302683)) (node (lf 135801968320663) (lf 98966515908636) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 1107975678689460260) (lf 1777753) (lf 1777753))) (node (node (lf 110511187370117) (lf 3457325) (lf 110511187370117) (lf 110511187370117)) (node (lf 6715398561535624495238) (lf 963875879145463872) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 516143) (lf 105564391079976) (lf 516143) (lf 516143)) (node (lf 123710025179345) (lf 135249057988616) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 96217938911367) (lf 3318163) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318390292621) (lf 8264898028930557345808) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745223) (lf 7896107283534492270646) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 118757188632596) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525670533) (lf 10939924496) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318524526737) (lf 7084333434206809341976) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513262256791027728) (lf 882790748645785614) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1675403389523623988) (lf 134153572876356) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 10000375941) (lf 10000375941)) (node (lf 10551816850382935736334) (lf 783720904101576748) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1482905) (lf 116558702215196) (lf 1482905) (lf 1482905)) (node (lf 14564384981) (lf 1044931880975925296) (lf 14564384981) (lf 14564384981))) (node (node (lf 5033287691) (lf 3391803) (lf 5033287691) (lf 5033287691)) (node (lf 10920688686960707141640) (lf 963886874261880867) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12953575601) (lf 7084360466799689891884) (lf 12953575601) (lf 12953575601)) (node (lf 942187) (lf 8781623031379431981064) (lf 942187) (lf 942187))) (node (node (lf 79724190736521) (lf 3244397) (lf 79724190736521) (lf 79724190736521)) (node (lf 8707709976289488486540) (lf 98965710602256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 7896161336625625464904) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 130851950936086) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47832447000599) (lf 954870333587488792) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 7896071238244798824472) (lf 3557187603) (lf 3557187603)) (node (lf 16309215443) (lf 936833944576983060) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 140751984918616) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4764917767) (lf 3375385) (lf 4764917767) (lf 4764917767)) (node (lf 1351843) (lf 810743601377476654) (lf 1351843) (lf 1351843)) (node (lf 1564851) (lf 8264961087021922041886) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 1071965573368102982) (lf 761883) (lf 761883))) (node (node (lf 95118293049483) (lf 3293509) (lf 95118293049483) (lf 95118293049483)) (node (lf 15637749925) (lf 15033720928) (lf 15637749925) (lf 15637749925)) (node (lf 97926681115941660810297348) (lf 8264952088618760306734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 9076536751577721241612) (lf 1990819) (lf 1990819))) (node (node (lf 1204243) (lf 3277175) (lf 1204243) (lf 1204243)) (node (lf 105015240155303) (lf 123154966773776) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906121) (lf 792718755695558664) (lf 128107668906121) (lf 128107668906121)) (node (lf 200118431989860) (lf 118758262374436) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 100615985488007) (lf 819740898585133084) (lf 100615985488007) (lf 100615985488007)) (node (lf 11363716799950764785700) (lf 7084261378811794538524) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 134704470319301) (lf 1098963531296833558) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248985321) (lf 7231916400593078714404) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1204357) (lf 1720445434319323198) (lf 7674638259462424887334) (lf 1204357)) (node (lf 10268893321) (lf 878307491057238046) (lf 10268893321) (lf 10268893321)) (node (lf 65424633159703) (lf 8264916049926136627228) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 16510050422) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 79791760605864921497911300) (lf 3260709) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 864791188510081078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 7895990182247599030312) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 7305577260705321746440) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961448981879765196806) (lf 3408215) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 59926672416805) (lf 8264843985735028801552) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430036103) (lf 7822320306140008218676) (lf 14430036103) (lf 14430036103)) (node (lf 16443547845) (lf 9002749776382260445198) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840614172431630340) (lf 783715955024183312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416622125) (lf 7379454317788934766616) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845511) (lf 972862741059141644) (lf 16040845511) (lf 16040845511)) (node (lf 16443662547) (lf 114361021104176) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 8707836089169320017990) (lf 2483101701)) (node (lf 10478020865789331144716) (lf 878296496611885096) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12282405017) (lf 8264961085922410414108) (lf 12282405017) (lf 12282405017)) (node (lf 53332287348809) (lf 891803996086911014) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 110512261177481) (lf 3211569) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486322024707295297670) (lf 12885426211) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575583) (lf 7896161319033439420456) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564909264) (lf 7969786148149640167432) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 6420178585566483398790) (lf 3490145) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915728511141) (lf 7379472327789397770256) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 116560447045686) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 135249863294996) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822122132367603810436) (lf 878287699444989976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 8264925054926368129048) (lf 106114751766697) (lf 106114751766697)) (node (lf 1843409) (lf 1044920335231418382) (lf 1843409) (lf 1843409)) (node (lf 16443662517) (lf 118760544075846) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 13221666949) (lf 13221666949)) (node (lf 105014031999119) (lf 864785690750451747) (lf 105014031999119) (lf 105014031999119)) (node (lf 1384601) (lf 7379454321087469649950) (lf 1384601) (lf 1384601)) (node (lf 14564384969) (lf 1107982275759226928) (lf 14564384969) (lf 14564384969))) (node (node (lf 765696608578928779) (lf 3350935) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 92919941079177) (lf 1008922871206674499) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231151792) (lf 98967589650476) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892581) (lf 7969633027961332547596) (lf 1892581) (lf 1892581))) (node (node (lf 114908697059465) (lf 3244399) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941189316623) (lf 100065222246416) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906183) (lf 123158724870216) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257865) (lf 6493992586751244533782) (lf 15638257865) (lf 15638257865))) (node (node (lf 84023517546408279781031942) (lf 10200834072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 7896107267041817853976) (lf 12148170899) (lf 12148170899)) (node (lf 64327672078421) (lf 1098963531162615828) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781975) (lf 130857722298476) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 11208302727) (lf 11208302727)) (node (lf 1351717) (lf 1008901984982138926) (lf 1351717) (lf 1351717)) (node (lf 1466523) (lf 8265006123018195828766) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1044953871208480856) (lf 1728667) (lf 1728667))) (node (node (lf 95118293082253) (lf 3227975) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289417) (lf 5829855753602429288464) (lf 128104984289417) (lf 128104984289417)) (node (lf 13490495621) (lf 7379562416274619760686) (lf 13490495621) (lf 13490495621)) (node (lf 7852597349) (lf 82472901722126) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 131404458762415) (lf 6641530511643681980440) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443769480) (lf 972862740790706184) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 200118431940652) (lf 134151425392676) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 7895918115861830975622) (lf 954852741669879836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170917) (lf 8264852999531353325596) (lf 12148170917) (lf 12148170917)) (node (lf 134704470204565) (lf 11141341222) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007273) (lf 9002803831672416895012) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 1204359) (lf 8657838145) (lf 7969930285327948841008) (lf 1204359)) (node (lf 119307280490633) (lf 900827138461597726) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282388647) (lf 7895990175650529263644) (lf 12282388647) (lf 12282388647)) (node (lf 118211661586583) (lf 792723704772952100) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 84122371432583) (lf 3211559) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811084653856798556166) (lf 1008906383028650038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 8264952085320225423400) (lf 4362592311) (lf 4362592311)) (node (lf 53332555800657) (lf 91268592222216) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 96216999387271) (lf 3211609) (lf 96216999387271) (lf 96216999387271)) (node (lf 59926403915789) (lf 6420178585559972954128) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 116560312827956) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 7969786151448175050766) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235091) (lf 878307490117713936) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622097) (lf 92369177608216) (lf 35737416622097) (lf 35737416622097)) (node (lf 130856783577286) (lf 1098963530625744908) (lf 130856783577286) (lf 130856783577286)) (node (lf 2007157) (lf 134152230699056) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 85837127663780156267462668) (lf 819747502097350696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12282306713) (lf 7896071240443822080028) (lf 12282306713) (lf 12282306713)) (node (lf 53332287332377) (lf 1071947981182058534) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 7379454313395251101828) (lf 3391797) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112241189) (lf 954873083104755784) (lf 57727112241189) (lf 57727112241189)) (node (lf 864796144030826654) (lf 117659019165736) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589619408) (lf 8560172030501967134728) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 44531361898509) (lf 3309923) (lf 44531361898509) (lf 44531361898509)) (node (lf 130304812916909) (lf 7379481334988652527632) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 9002749779680795328532) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957885309060) (lf 819738699561877528) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7084346957107568115856) (lf 7822230218754297856024) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101206673) (lf 1107970730014720014) (lf 15101206673) (lf 15101206673)) (node (lf 16443547861) (lf 140750776959046) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1006706695) (lf 3326223) (lf 1006706695) (lf 1006706695)) (node (lf 999903581552459926) (lf 900827139401121836) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499755) (lf 94568603549726) (lf 499755) (lf 499755)) (node (lf 119311307448473) (lf 972885282054144068) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 24740957921293) (lf 3473729) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104984289447) (lf 14227767363) (lf 128104984289447) (lf 128104984289447)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 96766418878476) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559501) (lf 3178869) (lf 114910844559501) (lf 114910844559501)) (node (lf 61026049810471) (lf 105562780467216) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035269) (lf 123159664394326) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 8781388851895389683734) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87421443301511) (lf 734173611149213724) (lf 87421443301511) (lf 87421443301511)) (node (lf 16308920467) (lf 8265096191712208519192) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 747682760361295894) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001717) (lf 135255903092846) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 13355835527) (lf 13355835527)) (node (lf 88253503491431971867082756) (lf 13087653934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575925) (lf 7896161313535881281566) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 1099005862830047336) (lf 6241820701) (lf 6241820701))) (node (node (lf 10537246853) (lf 3260747) (lf 10537246853) (lf 10537246853)) (node (lf 3154485291) (lf 6715299469142098378768) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 105564793733166) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 96766553096206) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161436819) (lf 3441023) (lf 14161436819) (lf 14161436819)) (node (lf 131403384971407) (lf 7822122132363240767512) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027366541) (lf 1107970729612066824) (lf 14027366541) (lf 14027366541)) (node (lf 1941677) (lf 107763280150566) (lf 1941677) (lf 1941677))) (node (node (lf 7896026205551422750854) (lf 1008895937198424092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058197) (lf 6715371533333206204444) (lf 12685058197) (lf 12685058197)) (node (lf 1098995421161226388) (lf 13154607172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105561) (lf 7969876235535350530084) (lf 2105561) (lf 2105561)))))) (node (node (node (node (node (lf 155653) (lf 17181868268) (lf 8560181053094384680996) (lf 155653)) (node (lf 48929945329673) (lf 756694358199435294) (lf 48929945329673) (lf 48929945329673)) (node (lf 134702859460757) (lf 6420241642551826022428) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106488855) (lf 14496784472) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1122313) (lf 3440927) (lf 1122313) (lf 1122313)) (node (lf 95119098552453) (lf 954862082686738484) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094009373) (lf 123155906297886) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 7969624018563054534664) (lf 778327) (lf 778327))) (node (node (lf 17043571204103) (lf 3244369) (lf 17043571204103) (lf 17043571204103)) (node (lf 8633859947400709554314) (lf 83572547584016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 116559910174766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 135249460641806) (lf 15906709733) (lf 15906709733))) (node (node (lf 29139004497941) (lf 734170311808974864) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 7084261376612771282968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15839395980) (lf 10403020812) (lf 15839395980) (lf 15839395980)) (node (lf 16040943791) (lf 129753513033766) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1597579) (lf 3162371) (lf 7969885260326791331908) (lf 1597579)) (node (lf 237595) (lf 963877533244899358) (lf 237595) (lf 237595)) (node (lf 16577388695) (lf 7822230220953321111580) (lf 16577388695) (lf 16577388695)) (node (lf 9076770979996205891734) (lf 1062939682415673380) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 110512261111943) (lf 3375405) (lf 110512261111943) (lf 110512261111943)) (node (lf 127004935774343) (lf 900827140743299136) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228309023) (lf 100066832859176) (lf 4228309023) (lf 4228309023)) (node (lf 12987084341976450695248) (lf 127552476479496) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 96217938911371) (lf 3440987) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238057828838834188) (lf 6420223621556246741008) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933703852103) (lf 8265006136212335362102) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986864231) (lf 107762072190996) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108525703317) (lf 954870333050617872) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215841098488869093392) (lf 7822194189957278826520) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 738675560569667598) (lf 1712209) (lf 1712209)) (node (lf 1675403390463148084) (lf 118760409858116) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 10000343173) (lf 10000343173)) (node (lf 846763051944411276) (lf 1008898686447255592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581237) (lf 109961632350236) (lf 1581237) (lf 1581237)) (node (lf 12691792317210438467608) (lf 891809493645049904) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1006739467) (lf 3424567) (lf 1006739467) (lf 1006739467)) (node (lf 57727649128485) (lf 13423108168) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806492703664705601584) (lf 8264925065921484406828) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 876647) (lf 7969930263337716285448) (lf 876647) (lf 876647))) (node (node (lf 44531361882121) (lf 3309929) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936768500368374268044) (lf 7084360451406527102992) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 8265105220901695832128) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 108861718052886) (lf 1908841) (lf 1908841))) (node (node (lf 17044108140551) (lf 900827138058944536) (lf 17044108140551) (lf 17044108140551)) (node (lf 864788446778294416) (lf 100065759117336) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430150867) (lf 792718756500865044) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 140751448047696) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 3162391) (lf 2617368583) (lf 2617368583)) (node (lf 319523) (lf 11543085091) (lf 319523) (lf 319523)) (node (lf 1564861) (lf 98966650126366) (lf 1564861) (lf 1564861)) (node (lf 8265118743802991411352) (lf 936857584546742342) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 86321394720907) (lf 3195205) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318121808009) (lf 14362001475) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940565910847266882) (lf 116559775957036) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925315) (lf 7674584201973245181964) (lf 1925315) (lf 1925315))) (node (node (lf 936845489248256140) (lf 3342709) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318524510375) (lf 8265096187314162008080) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668971721) (lf 10402988040) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943787) (lf 107763145932836) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615985488019) (lf 783715955829489692) (lf 100615985488019) (lf 100615985488019)) (node (lf 64325524299813) (lf 6346391615862070296604) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400518164) (lf 972862741730230294) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577798361) (lf 7305658340891777351716) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16376496316) (lf 9003056033251550101540) (lf 77978150488493595035746308)) (node (lf 1261056275853246472) (lf 819744752982736926) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 30239992635415) (lf 7379472334386467536924) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 15973179502) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 40134926016521) (lf 3178789) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412526040113757855906) (lf 12080144436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685058221) (lf 8264916056523206393896) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 7969633025762309292040) (lf 1843423) (lf 1843423))) (node (node (lf 81604190059559036492267526) (lf 3490133) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 6715317483540607893520) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 100067638165556) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 7305649321597894688782) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801187861) (lf 878294295977984016) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959233624260750) (lf 8264852997332330070040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027382927) (lf 882790748511567884) (lf 14027382927) (lf 14027382927)) (node (lf 7852679219) (lf 140748629475366) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1089541) (lf 3227907) (lf 8781623064364780814404) (lf 1089541)) (node (lf 1269907) (lf 10603749406) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 7084369465202851627036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1153011674963247140) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 110512261111941) (lf 3359023) (lf 110512261111941) (lf 110512261111941)) (node (lf 8486322024707362447522) (lf 963877535526600768) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 516127) (lf 7822320299542938452008) (lf 516127) (lf 516127)) (node (lf 141302345490649) (lf 140746616209416) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10671480967) (lf 3375457) (lf 10671480967) (lf 10671480967)) (node (lf 130304007577771) (lf 92368640737296) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166964745) (lf 109963377180726) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 127553281785876) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136348821) (lf 9664225296) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 7379481339386699038744) (lf 106114751783081) (lf 106114751783081)) (node (lf 184723389874192) (lf 891797947900542990) (lf 184723389874192) (lf 184723389874192)) (node (lf 2007283) (lf 135253084520516) (lf 2007283) (lf 2007283)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 11074117765) (lf 11074117765)) (node (lf 10551960965571011592206) (lf 878297596391964716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953395353) (lf 8265105201110486532124) (lf 12953395353) (lf 12953395353)) (node (lf 119311441764505) (lf 1062946279485440048) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9597722763) (lf 3440955) (lf 9597722763) (lf 9597722763)) (node (lf 10920940892388331929608) (lf 963886874261880899) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 141300197744817) (lf 7822230229749414133804) (lf 141300197744817) (lf 141300197744817)) (node (lf 876611) (lf 9445705818034183798792) (lf 876611) (lf 876611))) (node (node (lf 97316511015053) (lf 3260781) (lf 97316511015053) (lf 97316511015053)) (node (lf 8707709974640019669132) (lf 7822239221555506102288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013063) (lf 8265096218100487585864) (lf 119311039013063) (lf 119311039013063)) (node (lf 13282128667113555558440) (lf 135249997512726) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 30238650327059) (lf 963853888912908312) (lf 30238650327059) (lf 30238650327059)) (node (lf 7717953587) (lf 8265006119719660945432) (lf 7717953587) (lf 7717953587)) (node (lf 14430134419) (lf 972862741596012564) (lf 14430134419) (lf 14430134419)) (node (lf 13798700558169410289718) (lf 130857453863016) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4765048839) (lf 3408153) (lf 4765048839) (lf 4765048839)) (node (lf 1368227) (lf 819750800632234030) (lf 1368227) (lf 1368227)) (node (lf 1564843) (lf 100066161770526) (lf 1564843) (lf 1564843)) (node (lf 12765570287955020955674) (lf 972891879123910736) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 10537246859) (lf 3342661) (lf 10537246859) (lf 10537246859)) (node (lf 128104447385737) (lf 15033172035) (lf 128104447385737) (lf 128104447385737)) (node (lf 11953940565910645915652) (lf 98967723868206) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 7674638245168773726220) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 97318524477583) (lf 5829873772398985314328) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443769540) (lf 882790748243132424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1639370194860933164) (lf 127554355527716) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 118209782210711) (lf 864780749122306076) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363716799950764785684) (lf 7379409283991684235292) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 117112149942421) (lf 1107970730551590934) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248985305) (lf 7305703376888051138596) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 1335429) (lf 1720445433782452286) (lf 7969786164642314584102) (lf 1335429)) (node (lf 119307280507017) (lf 900806791724818462) (lf 119307280507017) (lf 119307280507017)) (node (lf 11437260579116744491030) (lf 94568469331996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610110881991) (lf 17180917787) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 79791760605869319544422404) (lf 3309861) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1368103) (lf 900819991971561526) (lf 1368103) (lf 1368103)) (node (lf 1548461) (lf 8264925063722461151272) (lf 1548461) (lf 1548461)) (node (lf 1826975) (lf 8559955857719852957704) (lf 1826975) (lf 1826975))) (node (node (lf 87420906365067) (lf 3424599) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926672416781) (lf 85771570872336) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503777927) (lf 8265042163909842763828) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 9076536752677232869390) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840616371656237060) (lf 878297594512916496) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 26941189365777) (lf 7822176175558769311768) (lf 26941189365777) (lf 26941189365777)) (node (lf 14966907023) (lf 1044920335097200652) (lf 14966907023) (lf 14966907023)) (node (lf 16443662515) (lf 118759067680816) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 9003056061838852423768) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 783718705078321192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1499317) (lf 100066027552796) (lf 1499317) (lf 1499317)) (node (lf 53332287348761) (lf 936839992360697894) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110512261243017) (lf 3244337) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 12886237248) (lf 1384489) (lf 1384489)) (node (lf 12819292335) (lf 8265096200508301541416) (lf 12819292335) (lf 12819292335)) (node (lf 123709958062288) (lf 7305793433487435923464) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 7822194185559232315408) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 117659958689846) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 140747421515796) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230220957885309074) (lf 774708756306296856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318390276241) (lf 95667712540696) (lf 97318390276241) (lf 97318390276241)) (node (lf 1712273) (lf 1062934733740933134) (lf 1712273) (lf 1712273)) (node (lf 2007269) (lf 127556637229126) (lf 2007269) (lf 2007269)))) (node (node (node (lf 13221798021) (lf 3162383) (lf 13221798021) (lf 13221798021)) (node (lf 122606218043535) (lf 864785697394393132) (lf 122606218043535) (lf 122606218043535)) (node (lf 864791196094234776) (lf 92369580261406) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 14564384921) (lf 1153018272033013808) (lf 14564384921) (lf 14564384921))) (node (node (lf 1155085) (lf 3375425) (lf 1155085) (lf 1155085)) (node (lf 128104447402149) (lf 1008922877850550356) (lf 128104447402149) (lf 128104447402149)) (node (lf 565315) (lf 7822239236948668891180) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 81373255860236) (lf 1925349) (lf 1925349))) (node (node (lf 114910844559503) (lf 3285391) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026184060967) (lf 7379562399781945344016) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125705) (lf 8265105231896812109908) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257833) (lf 7231862349700968775702) (lf 15638257833) (lf 15638257833))) (node (node (lf 87421443301523) (lf 10939990040) (lf 87421443301523) (lf 87421443301523)) (node (lf 16308936883) (lf 8265042148516679974936) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 1107970730417373204) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 135255768875116) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 13355786375) (lf 13355786375)) (node (lf 29140078370853) (lf 11677319203) (lf 29140078370853) (lf 29140078370853)) (node (lf 1400987) (lf 105563719991326) (lf 1400987) (lf 1400987)) (node (lf 14899888282) (lf 1071975468972752984) (lf 14899888282) (lf 14899888282))) (node (node (lf 10537279629) (lf 3260743) (lf 10537279629) (lf 10537279629)) (node (lf 15637749897) (lf 6198790635077291409424) (lf 15637749897) (lf 15637749897)) (node (lf 15369674949) (lf 7822284274044454305838) (lf 15369674949) (lf 15369674949)) (node (lf 7047258181) (lf 6051207674188580175886) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161191059) (lf 3359103) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221903) (lf 6715317487938654404632) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443753096) (lf 1044920334828765192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941739) (lf 135250937036836) (lf 1941739) (lf 1941739))) (node (node (lf 7896026205551489900690) (lf 954870333855924252) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 99517816152213) (lf 86871887822876) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098997070630109380) (lf 11811553307) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007257) (lf 9076590807967389319204) (lf 2007257) (lf 2007257))))) (node (node (node (node (lf 1335431) (lf 2105569) (lf 8560226095687728234544) (lf 1335431)) (node (lf 14563877013) (lf 954852741804097566) (lf 14563877013) (lf 14563877013)) (node (lf 12282388631) (lf 8264925057125391384604) (lf 12282388631) (lf 12282388631)) (node (lf 135804116066455) (lf 882795697320525860) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 92918464454791) (lf 3227943) (lf 92918464454791) (lf 92918464454791)) (node (lf 88859811120682653817520134) (lf 1008906378532118582) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 98967321215016) (lf 4362592303) (lf 4362592303)) (node (lf 70925010280529) (lf 96766150443016) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 9731956871) (lf 3277145) (lf 9731956871) (lf 9731956871)) (node (lf 90671650296583557193433100) (lf 6641539514444890226704) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453701) (lf 117659824472116) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 82473304375316) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626131) (lf 900809545336029200) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416605737) (lf 6641602569237720039448) (lf 35737416605737) (lf 35737416605737)) (node (lf 122059750949006) (lf 1107970729880502284) (lf 122059750949006) (lf 122059750949006)) (node (lf 64329148440629) (lf 135251742343216) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 103914386137229) (lf 864783498371137576) (lf 103914386137229) (lf 103914386137229)) (node (lf 1499305) (lf 8265006121918684200988) (lf 1499305) (lf 1499305)) (node (lf 48933972287513) (lf 1098969578946330662) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 7379454317793297612932) (lf 3424565) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26940786663433) (lf 954873077803057219) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 123156577386536) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 7674737322161552801800) (lf 843877) (lf 843877))) (node (node (lf 26939175854089) (lf 3178857) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304007577741) (lf 7822203192758487072784) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333810761) (lf 109964048269376) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 9076536755975767752724) (lf 16577781959) (lf 16577781959))) (node (node (lf 1237015) (lf 864780748853870616) (lf 1237015) (lf 1237015)) (node (lf 864788446912544936) (lf 98966247473176) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14027399313) (lf 698140415546802196) (lf 14027399313) (lf 14027399313)) (node (lf 16443416757) (lf 118761215164496) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1543577607) (lf 3178773) (lf 1543577607) (lf 1543577607)) (node (lf 999903581552459918) (lf 954857689941966892) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516147) (lf 7084333437505344225310) (lf 516147) (lf 516147)) (node (lf 14564368537) (lf 1044942876092203076) (lf 14564368537) (lf 14564368537))) (node (node (lf 24740957888517) (lf 3506497) (lf 24740957888517) (lf 24740957888517)) (node (lf 11342766217) (lf 14228676692) (lf 11342766217) (lf 11342766217)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 130851279847436) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559497) (lf 3195253) (lf 114910844559497) (lf 114910844559497)) (node (lf 61027123585063) (lf 7822320286348798918672) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455598217) (lf 698134917183275016) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 9002749780780306956310) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985504407) (lf 711654507528044572) (lf 100615985504407) (lf 100615985504407)) (node (lf 8929043885775664726162) (lf 116558433779736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 792718756635082774) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896681) (lf 140753461313646) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 11208417415) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 819754099167117364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575917) (lf 8265096195010743402526) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 1108013062084804712) (lf 1826911) (lf 1826911))) (node (node (lf 11611119757) (lf 3293515) (lf 11611119757) (lf 11611119757)) (node (lf 11745468587) (lf 7084234350616960499728) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504451858498) (lf 7822320302841473335342) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693605) (lf 108861181181966) (lf 7315693605) (lf 7315693605))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 7895909108658213191704) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906513037) (lf 1153006725885853704) (lf 15906513037) (lf 15906513037)) (node (lf 1957999) (lf 108862791794726) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 1008892084880957468) (lf 1253401) (lf 1253401)) (node (lf 12148056213) (lf 7084306414808068325404) (lf 12148056213) (lf 12148056213)) (node (lf 1098997070629994644) (lf 13288128539) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1908953) (lf 8560172045895129923620) (lf 1908953) (lf 1908953)))))) (node (node (node (node (node (lf 90119) (lf 140753864851644) (lf 8560262117887677497380) (lf 90119)) (node (lf 1261021641035644936) (lf 774708756708950046) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 134702322458773) (lf 6641602571436743295004) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 15570526312) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 40133852209157) (lf 3473695) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692598437) (lf 1008905283517022260) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 6420241649148895789096) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 78074452492296) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603766799) (lf 3375445) (lf 25840603766799) (lf 25840603766799)) (node (lf 1417261) (lf 5829873768000938803216) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 117659421818926) (lf 14430052551) (lf 14430052551)) (node (lf 16443580645) (lf 140747018862606) (lf 16443580645) (lf 16443580645))) (node (node (lf 46731190542357) (lf 734172510832263184) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781442908838841073806) (lf 7379409281792660979736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15839297676) (lf 738675560435449868) (lf 15839297676) (lf 15839297676)) (node (lf 16040911023) (lf 130853024677926) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335443) (lf 3187075) (lf 8560181070686570725444) (lf 1335443)) (node (lf 253979) (lf 1008895937332641822) (lf 253979) (lf 253979)) (node (lf 100617327796375) (lf 7896017197248293535772) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 1071946881670430756) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 92918464454789) (lf 3391789) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617059360903) (lf 954868685058244672) (lf 100617059360903) (lf 100617059360903)) (node (lf 516151) (lf 7896071247040891846696) (lf 516151) (lf 516151)) (node (lf 12987084341976450662480) (lf 130851011411976) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 10671480971) (lf 3490139) (lf 10671480971) (lf 10671480971)) (node (lf 90673421238059478307602444) (lf 7379454313390888255504) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874311) (lf 105565330604086) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 108861583835156) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235077) (lf 1008885487811190800) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318524526761) (lf 8264916047727113371672) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750363153) (lf 747682759824424974) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724904574675183108148) (lf 127556503011396) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 11074084997) (lf 11074084997)) (node (lf 1302559) (lf 11275624488) (lf 1302559) (lf 1302559)) (node (lf 12148088985) (lf 7896161312436369653788) (lf 12148088985) (lf 12148088985)) (node (lf 12691792317210304249880) (lf 936845489918836784) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 2885787659) (lf 3506487) (lf 2885787659) (lf 2885787659)) (node (lf 57727112224777) (lf 13422362691) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441222253865320496) (lf 95669054717996) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 942183) (lf 8560262102494514708488) (lf 942183) (lf 942183))) (node (node (lf 44533509398541) (lf 3342697) (lf 44533509398541) (lf 44533509398541)) (node (lf 8707709976289488486564) (lf 7822230214356251344912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502125765) (lf 117660629778496) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621353597059760200) (lf 114359276273686) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 30238650343447) (lf 954852741401444376) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 7379562404179991855128) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 882790749048438804) (lf 16309199059) (lf 16309199059)) (node (lf 7986896983) (lf 127557845188696) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4764852231) (lf 3277079) (lf 4764852231) (lf 4764852231)) (node (lf 352291) (lf 11544059948) (lf 352291) (lf 352291)) (node (lf 1548459) (lf 7084369466302363254814) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 972886381565771846) (lf 778333) (lf 778333))) (node (node (lf 95117487743115) (lf 3227973) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104984289445) (lf 14362894422) (lf 128104984289445) (lf 128104984289445)) (node (lf 11953868501719538221060) (lf 117659287601196) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925283) (lf 7969732107153134878732) (lf 1925283) (lf 1925283))) (node (node (lf 936845489248256136) (lf 3211639) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318524510351) (lf 116557896908816) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311039013001) (lf 738675560167014408) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857723322538) (lf 108862657576996) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 118208171532435) (lf 810737553593761820) (lf 118208171532435) (lf 118208171532435)) (node (lf 64324987297813) (lf 6641539521041959993372) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 1044920335768289302) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023657) (lf 7969741127546529169444) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1106053) (lf 8658018415) (lf 9076843009546522525732) (lf 1106053)) (node (lf 84122774184073) (lf 864780749256523806) (lf 84122774184073) (lf 84122774184073)) (node (lf 65424633258023) (lf 7822194192156302082076) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 16375832692) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 79790579942186610048679940) (lf 3195173) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412490009117514285188) (lf 13087703092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058205) (lf 94569274638376) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 81372987424776) (lf 15101321375) (lf 15101321375))) (node (node (lf 9961376916589078724614) (lf 3539285) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 59926403964965) (lf 7084252365015470014480) (lf 59926403964965) (lf 59926403964965)) (node (lf 118210990497927) (lf 8265006135112823734324) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 7969732108252646506510) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980732527781374738436) (lf 774708755769425936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 86871619387416) (lf 1450033) (lf 1450033)) (node (lf 16040845521) (lf 891797947766325260) (lf 16040845521) (lf 16040845521)) (node (lf 7986896979) (lf 107763951239216) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 872488965) (lf 3260675) (lf 7969930297422576746566) (lf 872488965)) (node (lf 1269899) (lf 13087522846) (lf 1269899) (lf 1269899)) (node (lf 12953510069) (lf 7822239228152575868956) (lf 12953510069) (lf 12953510069)) (node (lf 48934106603593) (lf 792724804284579878) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 92919001391241) (lf 3457327) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 1008911880586788928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575607) (lf 7896107275837910876200) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 6493992579054663139336) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11745222791) (lf 3408225) (lf 11745222791) (lf 11745222791)) (node (lf 130303739125925) (lf 6420241635954756255760) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 7896161326730020814902) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 130851816718356) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136283269) (lf 13087408144) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318524493969) (lf 7822203197156533583896) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513262256791027728) (lf 936833944174329870) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16443662549) (lf 140750642741316) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 13221601413) (lf 13221601413)) (node (lf 10551960982613777399830) (lf 810742501865848876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581225) (lf 117658213859356) (lf 1581225) (lf 1581225)) (node (lf 15101272279) (lf 1071953478740197424) (lf 15101272279) (lf 15101272279))) (node (node (lf 11476770955) (lf 3473723) (lf 11476770955) (lf 11476770955)) (node (lf 97318121824421) (lf 963886881576763476) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953559217) (lf 7896017206044386557996) (lf 12953559217) (lf 12953559217)) (node (lf 942147) (lf 6493893502061884063756) (lf 942147) (lf 942147))) (node (node (lf 114908697059469) (lf 3309933) (lf 114908697059469) (lf 114908697059469)) (node (lf 8707709976289488437388) (lf 7896026197850478526480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 116561655005256) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059530792) (lf 140747555733526) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 47832447049751) (lf 963877532842246168) (lf 47832447049751) (lf 47832447049751)) (node (lf 7717937171) (lf 105563317338136) (lf 7717937171) (lf 7717937171)) (node (lf 8929188018558074372242) (lf 1044920335634071572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 135255500439656) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 9597689991) (lf 9597689991)) (node (lf 1400995) (lf 864786796906020910) (lf 1400995) (lf 1400995)) (node (lf 1564827) (lf 7822284265248361283614) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 1044949473161969744) (lf 1827027) (lf 1827027))) (node (node (lf 95117487743109) (lf 3162439) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879653513) (lf 15033983072) (lf 11879653513) (lf 11879653513)) (node (lf 14295834821) (lf 7084369475098456277038) (lf 14295834821) (lf 14295834821)) (node (lf 1876069) (lf 7969786150348663422988) (lf 1876069) (lf 1876069))) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 131403519221927) (lf 6198808653873847435288) (lf 131403519221927) (lf 131403519221927)) (node (lf 7969930299079227113608) (lf 891797947497889800) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1639370194860933164) (lf 129753378816036) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 118209782145159) (lf 900809546141335580) (lf 118209782145159) (lf 118209782145159)) (node (lf 93091568025196665124454420) (lf 7822131141761518780444) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771141) (lf 11006148635) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105589) (lf 7969786163542802956324) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 1597573) (lf 1720439936224313406) (lf 8560226090190170095654) (lf 1597573)) (node (lf 14563877015) (lf 900809546275553310) (lf 14563877015) (lf 14563877015)) (node (lf 11437512784544503578662) (lf 7084333436405832597532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415303) (lf 17181139072) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 79791760605869320014209030) (lf 3326245) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 30239724216359) (lf 954863187500105782) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548445) (lf 95668786282536) (lf 1548445) (lf 1548445)) (node (lf 1843297) (lf 82472499068936) (lf 1843297) (lf 1843297))) (node (node (lf 96216999387275) (lf 3490135) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538124849165) (lf 6198817656675055681552) (lf 33538124849165) (lf 33538124849165)) (node (lf 127008023044231) (lf 109963242962996) (lf 127008023044231) (lf 127008023044231)) (node (lf 15369543845) (lf 9445471634152094990350) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321931657363) (lf 810737552788455440) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622121) (lf 7895963151853741735960) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040648847) (lf 1062934733606715404) (lf 16040648847) (lf 16040648847)) (node (lf 16309182643) (lf 127555160834096) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409392645) (lf 3326211) (lf 9445777919608686968920) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 878297596123529256) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953510057) (lf 7379562406379015110684) (lf 12953510057) (lf 12953510057)) (node (lf 48934106505241) (lf 972868789379727398) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 6198790635083801870468) (lf 3309873) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 12885450816) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819292319) (lf 116559507521576) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668568) (lf 7674728314962298044424) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 9346855575561) (lf 3539297) (lf 9346855575561) (lf 9346855575561)) (node (lf 130304007577765) (lf 94567664025616) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745221) (lf 123157516910646) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 6493992585651732906004) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230218758660702340) (lf 783715955561054232) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766673) (lf 7084360455804573614104) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 1071941932995690510) (lf 15101206729) (lf 15101206729)) (node (lf 2007253) (lf 130855172161606) (lf 2007253) (lf 2007253)))) (node (node (node (lf 7231862348606289805445) (lf 3211535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855771350710796430) (lf 878307491996762156) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516157) (lf 6641602572536254922782) (lf 516157) (lf 516157)) (node (lf 15101272277) (lf 891820488761327684) (lf 15101272277) (lf 15101272277))) (node (node (lf 15944059559947) (lf 3408193) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879653543) (lf 14227767331) (lf 11879653543) (lf 11879653543)) (node (lf 581699) (lf 100067101294636) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 6051207673089068548108) (lf 1876163) (lf 1876163))) (node (node (lf 97316510998665) (lf 3309935) (lf 97316510998665) (lf 97316510998665)) (node (lf 61026184060943) (lf 7822284257551779889168) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 117661971955796) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 7305649325995941199894) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615582834835) (lf 10201096216) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388627) (lf 109961363914776) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 10403102742) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 140753327095916) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10134610055) (lf 3391773) (lf 10134610055) (lf 10134610055)) (node (lf 29140078338053) (lf 11678277678) (lf 29140078338053) (lf 29140078338053)) (node (lf 855787295240175770) (lf 7896107270340352737310) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321749) (lf 1098997066737025112) (lf 6510321749) (lf 6510321749))) (node (node (lf 11611021453) (lf 3293511) (lf 11611021453) (lf 11611021453)) (node (lf 8560081976655523119240) (lf 6420151563962208682000) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14295801989) (lf 7896071250339426730030) (lf 14295801989) (lf 14295801989)) (node (lf 7047258149) (lf 90169483231246) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 96218744414351) (lf 7084252369413516525592) (lf 96218744414351) (lf 96218744414351)) (node (lf 1486246156182241290) (lf 1071941932593037320) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 15906726061) (lf 140748495257636) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026202252887867526) (lf 963856087935901724) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702322573461) (lf 6346436651858344083484) (lf 134702322573461) (lf 134702322573461)) (node (lf 972894631594852500) (lf 11812429872) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17248887001) (lf 9445525689442251440164) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 1597575) (lf 2105537) (lf 8560262124484747264048) (lf 1597575)) (node (lf 14563877001) (lf 954849988058832926) (lf 14563877001) (lf 14563877001)) (node (lf 12819292327) (lf 95667980976156) (lf 12819292327) (lf 12819292327)) (node (lf 9076798002144061571270) (lf 891802896575283236) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 110510650499207) (lf 3309863) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811120685952352403462) (lf 12215148598) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 7379517376979811090472) (lf 4362592287) (lf 4362592287)) (node (lf 106390194929471084095537232) (lf 107761266884616) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 96217938927759) (lf 3342681) (lf 96217938927759) (lf 96217938927759)) (node (lf 90673421238059478307651620) (lf 7379409277394614468624) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964805) (lf 123157382692916) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 90169885884436) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108525670547) (lf 900827137522073616) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941055115281) (lf 6715389545532692463640) (lf 26941055115281) (lf 26941055115281)) (node (lf 130855843971214) (lf 698139315632504846) (lf 130855843971214) (lf 130855843971214)) (node (lf 64328208916533) (lf 140749300564016) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 86321998758028) (lf 900812295390167080) (lf 86321998758028) (lf 86321998758028)) (node (lf 1499289) (lf 105563585773596) (lf 1499289) (lf 1499289)) (node (lf 53332287234073) (lf 1107976778201088038) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 7379454317793767399558) (lf 3506485) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727649128487) (lf 954873085252239432) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047702576) (lf 7084333445201925619756) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876645) (lf 7969885227341442498568) (lf 876645) (lf 876645))) (node (node (lf 44531361898505) (lf 3211625) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915460010125) (lf 7895990169053459496976) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852041) (lf 7896161332227578953792) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 9445705824631253565460) (lf 16577781927) (lf 16577781927))) (node (node (lf 17044108140563) (lf 878307490654584856) (lf 17044108140563) (lf 17044108140563)) (node (lf 797232803100295312) (lf 7084369463003828371480) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101206673) (lf 10403086356) (lf 15101206673) (lf 15101206673)) (node (lf 16443547861) (lf 127557308317776) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 2617319431) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 954857684640227372) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516139) (lf 95668115193886) (lf 516139) (lf 516139)) (node (lf 15101272265) (lf 1071964473856475204) (lf 15101272265) (lf 15101272265))) (node (node (lf 80999653353768227677749252) (lf 3522881) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637749927) (lf 1008923977362178134) (lf 15637749927) (lf 15637749927)) (node (lf 1630403) (lf 105564659515436) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 135249326424076) (lf 1892547) (lf 1892547))) (node (node (lf 792713258540826760) (lf 3228021) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 61026049777679) (lf 7896107262643771342864) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 698136016694919176) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960523) (lf 7969786155846221561878) (lf 7449960523) (lf 7449960523))) (node (node (lf 118208171548823) (lf 878288799225069596) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 8265105198911463276568) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 882790749182656534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023669) (lf 135256305746036) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 13355901063) (lf 13355901063)) (node (lf 88255274414891845003001860) (lf 864790095440904244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575901) (lf 116558836432926) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 5239505895649074839560) (lf 6510338135) (lf 6510338135))) (node (node (lf 6346382602072256233604) (lf 3342667) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611234443) (lf 7379382255796850196496) (lf 11611234443) (lf 11611234443)) (node (lf 12027664485213765386246) (lf 109962840309806) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564549) (lf 114358739402766) (lf 7852564549) (lf 7852564549))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 131404458746023) (lf 8264843990133075312664) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906414733) (lf 698136016963354636) (lf 15906414733) (lf 15906414733)) (node (lf 7449960495) (lf 114360350015526) (lf 7449960495) (lf 7449960495))) (node (node (lf 13745439023113) (lf 10940022812) (lf 13745439023113) (lf 13745439023113)) (node (lf 16443154597) (lf 7822176177757792567324) (lf 16443154597) (lf 16443154597)) (node (lf 1761367) (lf 13288824902) (lf 1761367) (lf 1761367)) (node (lf 1153056760913527000) (lf 8781532974780047196196) (lf 1153056760913527000) (lf 1153056760913527000)))))))
set_option maxRecDepth 524288 in
private def p34953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc87e519390ee220a884d10911c9464611e81b8a31f00d487a518b80a6462a8c6c2650e5e0a727bec7351ef9462e2af84f8a3130d4c14d51879096461646988f9223d460e26b872b0c06140a8c0c36f215145fe10f82ef017d45f63c587cc928f251c4504339801e007c38985ef09f10cae19c832b08ed45ee84688f0a2f324ac44f46e38dc61e228bbd0eb127944ee19c823d227545d61aa829aa1eb135437f85d509d5189e26f854b21e91896312866f0c4d45ce32691718b8a188a8b7c7910e261bb28b6c5d709d545ae38985ef21ed414e26e9052a2d3104c8ac494791a6251c3a44ee5806600bc77251678e5618242815165a28601848b1c945012a21264958848a2c3085403880bca2bf1cf403a8518a2b309948ac515d913a21664b48858a2b7004c00781f0a2b31c8c034829c90cf2554433515785ea15ac05f51558b7643728a9c2270d0212b44099041049d454634885070c3d422e040908aa29f06942fc41f98d1a1ae20fac1f9003607d28a6ce8f1d520f9c74c514b84d601341455149893e1a0c867514782e206c28a2c02101da416a455c9591155450e390874ca2831c5c149513f8bda19d289ec7610f1144ee06680fea273049c01542b3896e12e415951378dd600aa89ac17103e544ce36986d50f1144c64698946a25f1c8c03688278e9a209c49e427d84c600e418d827ca25b05c40db512b819a04ca894c6910ce941a611590690ce9449e0cf84c684b71a5412d497b883225ec462c96d1189097625c825c848708a412151258d1e1ad2891c5c70f3125764b8895c85ff09bc17f802aa1fb018487e51219082209e41388ef0a01447e397850189ae140288ec3730f11446e26b806d0a0544663d49117912625864aa8960a22b11a423a8344a22709b439d86eca223413c420510f88d219d2886c2dd0e7601cc157510b8126223e447910992e2210a883c941116b25a445a51058e96440e14d9101a09e24f2458c96f116143fe8758900a1fb135c280809321f723bc4b78840a1f301bc2ce490b92da242a87bc4dd0ac243d602484f8a1e70034446896f104943c61319087050143be24e84c0a1db11fc26144e989aa13a227ec4d709f943ae4b788eea1d343a48758f83056e3db2875c2c5057e3d82874cf631f2e0aec7bc50e784c609f2872c06f00ea1672579cb0315f6073c57950e381021672870c4d50dea14cc27450df90a2224286ec68d0d691e4e3c98674a1b71bd429b874ca1b31f0c40450d782e206ca82bc4b720ad433e86786a2a1ab13bc2c150d3844e12940e3824ea1a31a94867c4c5219b24cc49a88dca19708ac12d469f8cee18e434f50c98f6e2032863c60f037720ec44241b5836a004c0dd40c184d6011c38a83ff05d20a4205fc0c1001e02fa415c071017d20a6006882b1051431635290c3902a42e64ba892c90df25b44374f7d84da108416f82b0908f429c4234efd8e3a1d3a779c05d00be018402d81431de63bf47a28f911efa01641b6826d05ae108415550978dee09f2779c14500ba016c84b8f470b1a3bca44bc4df112d425e0a1814500be016c02c90971f263bfc7bf836d0842425284bd09700be016c85c805904da1d0416b8421056142a6136873505b60aba004c009000242a2860c3d908ed42fe02981b6923b25bc49e48319062247432150bd845219d285dc17103ed42e62c68ef8a12f050c0a2806100b6425a85bc4dd04d6015401550b58b8a19d24b1d0b10e99217e4b8885e92a325bc4a84835906a258a859cdb70ce942c6856893ea15f24ac47550ad92e2223a855c5ff0c85225e30c854d0a3120e60288407036d0dae41c889681a708bc069436586d60d9423b50a98dea1d3483e84eaa14f255448e50a58b66160a84dc58d0b160e2241fc88b0d4a20fc49b4881a1362202851c77d0711428639f82b0a13f09b4159509d82e207c284dc977125942660d5819f0055066e0cd81a70055425e7c98efb0b1a3e4212ec695045604c412e509584da1d0415950938912134a848c8e710a325a4428508984524222847c8e910c72554431494b92d2252a846c97111c9422e3a082b0922325dc488491790ee24ba453c973114d245649a8916907720ec48a48c7922e24d4463507b845241ea844c4890485421e475892b112942162439070a10723944b8891aa10322f44b68878a0ff1d3483ec8e512e224fa83dc497048541e617e8384835f06bc27b85fca0ef10b4238c471071941d607d8242a0e709bc1388476a0e30bf41a5506f892a1dec406506d85763dd2835c8d710ef25cc43b4283850612341a2506982f2096a833c8d7117725cc45d506589c219d24cfc99f133a00aa831c3c907d941862e1860e87a30f4417e848d08ed417e2e08674a0bb123c0d184c6a0b7090c11f848f036d41661e48418a0af08ac0ee825aa0ab0bc41e150538e2613e2828c88d209f25bc44c504d92fe130446fc83f11bd24e641389390da122be4ac88ae915b25dc456504b82e200aa824c22b04b9411e2e285f8a08b2354821c977110141064be8889926a22224bac97712e940fe4ba897711a920f611480fd0926090a264c49d08fe08941c984c501b6237411c883d10f9090611481a50481131e114824088af132422b84c6a07b089433c847f046d1aa61138683093e093a353c6a90cce1a9a81dc49b098d40e63b384750ce9) (ReplayFast.packedGroup 6 0x400c91850ffa1fe16ba801cf6920060ad416e9226a46701c41779231842602f2917c0711ed2146482d8739042602f4177922b1ec63bdc7b68f611ee248b6032896aa4573db429e8f6aa31b01941a9915d853645740895179a2f24632202c4050be948a601b85d709cd489e77b8f671ec23d8c912c06723a146968d290a0a44700dc4145221856a3bdc7b68f67243f019c8b3c72122cd48760b8913aa43719bc2ce5219a0b6485e7b685271ecd484e77e920d9ed614947b351fb92921daa8f1c0e500554746850872f06a646928d8c68f209141fe01d86f520fe438284bc11122ba0a6a801d0972006149c80351a591f2228414d519f8b3e46261b7916f8e760aba7fccff9200614747fd4ff98a6214947fc51678a0243ac49e874ea2cb218c006513b83e607dc25b86952091425e29e85252009416e3a085189dfb1ccc28c4977840246c23c9d0650f2521a6100886892e701f490b497185ae47ea4b7c52f22c925b6114905a91331c8c44c496b8e463bf24b4c55f23a12566021921292ab01bc906493b80b6478a49ac73123ad24ce02f91889257053489d492989ba45ba493c06d2349249626b9166923b098c84b4237844a08da125c2270495094611382508503098c140427b84c609ea13fc26304fd08e611282388477089411d4233844a08ca11ac2250469139626a84e489cf135427344ed89aa13b2127c227049d0936113824c853f099414f429984ca0a62281c4d70a050a6e132829a8a0b135c28248e18a6e2472445c8e1111521fe470887e90e7238443948fd926a23f2486c9351265234e49a890c90e324d4438483791a620da42dc8d310b5212e469884a919f24ac4674833925620ca47bc92b11ed214e49588529147256445148bd92da22f247dc97311f520be4b9882e91ff25dc47f48c192ee2302491c95512d524164b48904909f25c4427482592de2092368c93b0da119b6494866c9243249433648ff924219b247ec9270cd923ee491866c8aef23fc2bb48d191f615da467c8fd0aed118e4688462919b233423148cb919e118a417c8cb08c50036417800c905b20b40064825904a0032419c833001920de41b800c86cf019c1b35157843e455a8c6c06d2319457e26f915ea28314b48cf42b384da0aca88fc26b22814436136910c84fb1bf413e50a180da447a44bc07f112d05f6116817c860b09bc18242af84da0aba156c26d055908fe114823e848b08a4122429384d60a4a148c26b05210a36135828c851f09ac14742ab84da0aaa28cc4df0a310f7613883dc8b9f13842e7428b84d60a2a12cc22b04b1097e115825e84af08ac12b473d80fa428230ec73d0c393df603e8f7c865b09bc19650a980f242a284ac0812129485e13681f5023e0aaa415c2d902a220aa90ac1d50055484e177921182ae02da08ac1150055481e29b9206a41f0b74845429d8e460994902829c869f01cc13682d906da0aba1a4c34908ce0d3a841d0f52106191a906c2ef02a202da8b6c53722d9482e3c186bf0e9144160a8917ea2070314088491d807e45b244cc2bf220921f638f920522d1185e2aa84df0c2e457a1e8c721113224748a1437f896a0f421bcc87d08c624d446842b185ba01cc136910d0e760de41bf82b091df01cc16e91969143234c450489984ca135c44c88ef053a140c20585ff03ed0ac6158841b883611da77ec2bf04ca3bf41aa9102a20b09941aa9104a41301242b09160a40f00fc86d907d22d94816880874ca14309b421590a0a40720a447852018d22188a8ffc26d08461cfc15651fd8d2a166a8fdc26d05620abc20d8364a32f09b48cb51f9925e24264b98908a3ef0f7c0c9516d89aa1bd48b651f585ae422a8f9c05f0e9a47748f451f1a0d612fa8f2c4d723c91e4e3c9867502f2173a275c4d509d547be132829c865b1d8c19651ed826e024a8f5c7210a01422e136908aa3d300c41028094a3cf04a401551e58c0a140a8bac26522e9422e210908aa3c71c8c8c451e18dea1c743a551df8286024a8cbc73f232d44c642591310e954776898884aa3b7442404a51d982da08040e851cb8432472a2f4c5e90ce916562ca86748c3b137c03f861d0a31475e179875aa3ab002c08850c58d0243124a4c9711291474e8c0859ea3a3012438490f70cba02f28e7c6ff0bb61e9a42ac96f10a9254e4b48952a39b0c5437d91ac916322c41d2421b8436472e02280bca3171c248c551c9824602fa8c5c5f1231523264bb88c908c5471e0b682010bae00fc0c951c5840a1764321518984ca0af48c451c3a3320d9a8e0d1bd012146fe35e8500a37b212c46988f909ff135c27f518580da46148c651bb84da422a8dcc20f017946168c288a0923f20d43d3486982da175c0e8864310d2234c48f51b78fae18928dad17b21e913e626e84f8a36714048ccc11110b223ca472c8e512e201b48cc48b1916222628d8c03f0bae05b427581d111c621964b78864a35f01848c3d187012946b63ae876ea35710040da425b84b644aa8d4c16d03a142a61b690a8a34f1b7c370802aa34b135c2099167231a45e68bc88f6a3471c9c3c143678e4e1402196c367065a034418251a180c214028cfc061230546762a4875a91d709b41584835906a23aa8cdd10901214666478911e8133461c0484097812e000404c519788460ac285dc2112175462e26e918aa32b)) (q (ReplayFast.packedGroup 6 0x2415a851b10fa1d4403180ad22ce3f9243ec2b50a3615542a58ee31e123c3c78580690e461bd486d887d053a250c78a90a70fbe1f8c7898f170baa2f4a771cf611daf018c3918ac11fde3fac37a90db10fa0a744a18ff5214e1f7c7f985d50fc63fdc5e9c69d0c8e072c320400985de002400544319dd248ba004c2b50a36002421887519e121d44786443197a602b656087511fd9002605280b5015a0ad428d85550a963b5c77a8f091e1e3c2c39186f5240e3bc40b890bb081610c414e81b70ba2002276bc2b51ec234ae5608fef1a563faa560cac1245d34ae39180650dea436c903829d127a102c827922f1ea642ec79b4c9f927a31a687590a097a7487c7f24751a14243ac3a84ac1a09e1d4250cd0a10dea43ac49e914291431d8449447e5928a1d3a005c00b00e63fe43f282e111411f9600580731ff21f94450c0bf017a010c82d925c8fcb3b8c005807320b64882377c6f30e990a7e01d90e0842b104c8be400b9dee3d840058ff9042a3b8c3778f41214223e4450872f00ce1f949238a1908160a7a4b5c6ff09d51f965e9896b039e0a7e14f83531ec5002e00592491ecd1bbe7b082151ff23b8c005924905e63d9c03380bf02ae04d439790a111e223cc47c908d10b2228437787e50b3e491c39889350daa2864205829f06a21e2250cca1918ee071c6954a198396072463447e597a618243028f750fca3daa377ced7018a04441af8f5b126a1bbc3848f5503a700ec27441c38396140a005cef7042a3b8c0e1800b1eae3fe456090e91431002e7b082151ff23b8c0e18ac1017e04d464f8a1902ae3d9c8008063214223cc47a885910ce402c08781130016031414b81d31dce18243f48eeaa0173b8c0e48d50a0032f4c30486051eea1fa47b54c9f842a3d02560c1c31dc60bbc15a922692d7491c5c341c39dc63fe410a8f6900ea400c4b580bf017a04d40168049008601140e14a19993e49446294a159fde181c7fa41c3a48e3d040319001158231dc50c81c3142a031476c4ac180c63db47b081bf03923b647b2826515820314920500180c6270c7b08ed91ee2497c062835f10ae0442629cb93195e07246294c9f972632bc0e58c9e9fff1bd444c496b842a3b8c03a900305de25aa7f1c35305353b8e7fc8f691dc63f8c784807320b6490c91b804905c202f27f1c2151dc63bd49068ff91ed21ff491b8f11246601d48af8723009245ac78a80bd1e26104c15a86f3128e4562771cff91dc601cc82d8fe300e60b8405e8043017e474c0b24fe39dc601cc90c8f68905b20b40884ee39dc61ff49064f5d82823d8a7a8c7230e5e40125a7cafb03922d3a771cf69242e48347fc82151ed201d48af8efd2006146438d8f5100c63d7405e80bf0092010c09a8fe31dc603147ff835f20020444209885922014006807853320013ffe80585331ffd46361a990969ebb01d477e920d1ed23d7491d4ffb828246327aec2ef1ff201248b580b902ca15fc3fd88049ea33fec7ac8f511eb601248b5806506be02f47ae82b50de6251c14d520d9ed2483403a8efd24553fe610f8ff8a427122426351d18966095a7fccff9242608549294f579ea201947ab8f591ea60afc8e85253a4b23542928c4b704ad3fe610f8ff8a45b0f4c0be4ff9842a484c92880752006416c77e8ff924a6055c4b5d22d00c63db47b08f7112d63d8a916cf591ea23d6c9168f52a4a701d40219252a4a3498478752139ed2484c92892571ed1496e170807301753fe610f8ff8a48349048704a15821e285441652579ece14747b2525180ea3bf491dcf650a663db2416c85910593fee7ac85331ea93fe677b8f691ff649249288ff9042a486c92d87070bea3dac7b38f651ee6495c2ea8d4aa473175c5ae4ffb8432494491c8f69247a3fe410a859f24763fec0b2926386de443291cd251042a01d482d82191ff73d047b580631eda3c7c7b28ed91ec223840b6803709aa031413292409ff33fe403a8efd24723fec2999006a4a3494477b52619dea01d48af905b1e2a3c242098607087e34aa92dcf69247a492410a859f126a059492d5251843e49423a8c93d0e9f1d4435e874e9dcf3b5c3028ee6a4a3494410c8f69247a484c10a925b015e026c0b2859f24c246247b052619ece135c85088f124bf01941328f1f1db23d040b68037018a20a292ed19f02c9496e5af92599ece495e7b586051e8149563878584a0a717cc8295251809201d428c86d309f2197403a90030a321b4c02485a10cde49440b2925388a602ea928c04909f20bbc8e5924f8f6e17e2924c0751df9484e02492490e1213e432e921300ea48347b45213a492012438484f90cba49249098f68a49b24d42cf524b9c3e19d2924cf69043e48aa83bc4b520ed491e34a8258a37f46fc27452458e0a1d6a921cf0d0a3a3c2a920c82511c544ee009913aa47f40147f282bf1fd948f677b813b1db148ee5af921b21ba17dc5b08b5d0c5a3daa10ac215002601c4109913aa203227414f4ee9a2024582771cee90a663b8a91cc53d0a623ff210ac07124620bd410a5235a086093a917c06506a61c8c14d50ffa1fe42828b0c6f50e95400e39c8518842b01c4801821522c248bc91a52379e22149c7865235887a07d434a859ca45f146439c922ea4673c442998f0a9fc73fa42998fe2a45f10f40fa86950b41400e038922f2466) (q (ReplayFast.packedGroup 6 0x84c05b4f4189ae480c3b14f3d808e0a2a79dc6f712c53ce601f84d502da45948e34f37906e23e42824f178d22168278ac07305b202da789c6910c3d3c4603a855701753c3e34a90ca9e1b218c4494f0b8092158c05d4f09891e131a771c0410dee3b5e3a5893f1bdf42342744d2b8dee1d325e9c72322c110c6391843095831c8c160829a928320bc461841892471cbc0368355234923be1c0873b213d04560b8811522691e3e1c0916e8ec701ac8f2472b8f5a1bb2365c78b21ea1f3449188e88013002477b43318662033e3b180ce8c8b00ec32246998d4623ec49746458b5a240c480908d21d646fa320c06706ce0d5c8cc45af87b2448a2d4c3030dd9139e33785a0842b41f43a740ad8ce21672005d17b06cd002600480ad00ce002c28d8f6b0ad615847b68f650e421bd42808113a1d624f43a34009815a019c7b484fb001201cc005851b0c56139c2d485af09c615b439a82af11d60d44205864511de3df46f78f7524b2460c08988f5214e19042ea82148c8b02b427d80091ed2139c2d48073233e3d72089c69d0d321a6c033872b2306180c47988f510b2254c491811302221f3406586cb0f1e12b447d8979234620522d7c4e700163d942b18f6c8b530b847b644e78c5602b40338f6909f6002c28d87450e4215b428088f321d6241449e887d09ce48f42bf8f6e89cf3da4005851b0e421d1c2d786f30d3a3dcc3f78f76831f13ec2cf40ad815a16a47b340cf819e0c120b5c81f16b502b605686451ecd02b67b38f69031e0504004800b0a36152c27380ad0b5e24144a08f650dea1d1c38f88ef1ee902b62a5874100e60b748dd82af096a102c26f8141071e09b46f88f6502d602b484588ef056210e47a08f750c0e1254673839d1a8d05ae37a83510a362b047b8838900861c741808747005624fc49e816b211a215443288e11e3e48747a080630222000c275863b17a5139e004800b016a10fc8dd418f8016063c2738f668b53002c273c5551ed5063e00480730016146c7b4818f09ce3d7491e8f67231218042ab854b23763dc40fe8f6d1eca102c38e86f50e8e24fc4a0908d120a238478f820f1e82018c2d486f5127e24f4846886521c213940028bd38c5a0742273c4e71ec52b0628d8f670a962f4c7b244e7801201cc0c7918909ce167c322c00b0aae3db22d5d07d0e8d139e7b4800b0012063c03991890a363d9c2a58f711eca1c7437a8747169e25020c7c2d91ec502a625984d280133bdc7b08f6900123d74054800b0a36063c2b585631ec63d947b5806721420d4c47988590222000c478908d21ea08563f98f72831f002c28d80a9031e489415f8f6c831f00247b1410f8df6031401d831501c6424427440ad997618d45cd40a99ec2002c08780090016063c28d80ad0aaa02a20c7c0090016146c7b480a900ea152c874862b1eda3b5c69540a9a47e02a2056cfef200e0afc56040a99fda2b0480240099dee3d8405680091dc6002c2b58f6b1ed2002c13280650a36428447a90a71e123c34478884f211a135c2ab856b042a063c05481571db23c2c062803b01c220a4273823102d617440d94215a47a010c300801b00e23d0492c82150c8a190410085d10baa3c7c0db84011ee5085634e87f91eed063e7b4800b0a36428447989051e123c3439785570b56063c10a4f0d8a3615ac7b590a111ea429c478908d03fa3c341078f410c0a190c32285d50d3a3dcc3f58f769e1b3c3432386450baa175c3018f3b0fba3cf2786c69d1e3e3ddc01f90f50fd63dca785cf1f24523b62784c5631ec9063e038818e9deb0f7c22a4ee3801602b4087c5571ecd02b608780ad00163b8c7b08f671eda146c85090eb127a3d447b286f50e8d3bc626883c29dd713441e24ee38ac23daa087cef71ec2002c056862b0ada00247a88f6d0016146c7b4810f247a3d9c850857f21d63dbc49e887c821f3da4005851b1dc6043c10a90ff1ecd0856315800b0a363da47b3869d24b23d048508f7711ea248c10a4ee990ee40f210ac7e30fde3dd410a8f72821f01c4300923d1ece135c85088f111e6216403282651db20314087824703e644d40b592231e3d3b8e005821304323b8a773c6f30e8d3b8e0fe80650c56146c7b48f671e3e49647a090a111ea219c85391d90c8a104c34e8f750fc63dda43ec6f10e8d02b67b080ad1ded107620e81f6815b002c2aa8f6b001601d428d8f6910fa02b44ac923d1eda2f4e76c829f11ce2d3e48285ac95e710042fa418fa27602da056c00b042608647b6806504ca07f426a851b1ed202b406a8f411bde3c7c01f88e10bae05b447188e9104a218c85380cb031d02b628d8f411db202b478f487d8016152c7b2460180864842056c03f018a02b20c7d1c7031e191c32184830cf208e434c860111fe21d2056c4d502da175c41288e309cd0026005875900163da4177800901591d460b9842c815b146c15a8f111fd23fc491290050a963ff42aa900706a6050403280b5016602b47ac87510e5a403c3f190110d3a16bc4808855209e044c14c82470816071c57947518282019415a8fe31ff6463444d8003211a43d480687510fbe403a3a8c413087a2d3a056cfe91e223fc40a080a5016a02cc2aa854b200e3ff4056872d201e109485d87df1e7217f42eb8b66815b3c447f48ff1056a3fec123843d03e90026177800b1ed2) (ReplayFast.packedGroup 6 0x361c1a9831314994da62348475069636d418a8a66a6cb29a49b25361845a08bc9b053678b2216129b2ca6700554d8e8888092a6c30a3c13586d700554d7e24f84c2a6bb4d442b1935ba6b60adc1618d68a6b7386415e8d66a6a34d4416282bf1c314d4671182b71c7136d62348475069608b411793510056365c1358e25062216142da8591131e04e46da535989c6161a9abc15302654d56116822f04da4d4e015935189ba161a9a7c72121f94d36856893f0e912936116822f149a292c015534b8626361a9a4c095250601846bf858d1b1d09360e4824ca1b3124486c48318c0620c48c1525d8e82020492e534787fe0a329a2c26f04da0e0a9a1c67925414d0683d804b26114cfe34082250cf223ea1c5c40707154cf618083888f8313742c047b38f661f04376533b896e1a4c0f690ca84b31a4c0ef8258a6731a4c0ef90caa66f19e499153358cf24c8c48b86a2a66719e499189170d494cc644086a6a65f1c4c82984f9265b03ec122445b84a20c9e44086a286430c9c22d8320a65725d482184ad25f609443be81010b454ca634885a2a64f171434885070c92454431093258f8a06f48a95323890a036c11c5321903a1edc98fc49710114c76345864f0d694c6e2e186310bc14c663b492e2a61f11f41c9930ea62f16d42c1438b8e2a0a4a1c3c38b08da0e1a98ac69103b219543115313834a08fa988c391261f0bec191530d834a17da985c0f520f54c2624b84c6a60f03d411f473f8e7e0ab2982c76925fd4c0e2e6817ca603144c2ce52ff8916202a954c48b25514bf641086b6a5f712b43448814a5f31c4414746e38dba1b8a97bc30907d14bd6210807d21390c9606a8324a147040485148a59192229418f52f38e220a32978c29706c14bbe2da8164a5db1c54388880ca5d703d484452e9875a134a454c8a907e14b9e3db8808a5cb122c40f929aa5c7125c40552e1903a1ada454c8bd11514b7e230830907d54b7624b8240a5b7035483d52d982fe177a96bc5150b3d4b5640e92d38f722022968c4a11025245633092c88c1f048c1c140ef922a183a073c0ef01cd4556330915481cf039c01552cf8232034a966c70f09f1231e4638418a597125440e8808a593207495752c7918a2212962c0790711243e43f890ea5871c4414852c1a0f60cf440552bf8b8a188295ec0f320f5105e14b8416a57716ec35d52b98d16194435b52b78ca2437295ac07900554ace41192b18cc24abe34686b6a55b1a342dd86b8a5270ba494952ab81ee0d2a954c82310154a9e41184d2a54b122c94d52a3895a204c8208250a543061411b529f835a131a47ec8fd12f94a76345864f0d6d4a6e1d884b109a54a663e588128477063411d52978cae1ada94ac11f07114a4e02380bc922b24544be52918e2a0a32947c05105154a3625a841b0719140e02f852d0e5e025487d8502a5171c0c80646478bae191c853803f11d23fb2944c20f22694a1e3859285808e0a3a924c55724914676384919ca507016c09e808ea09701dc82552818292025a93fc72f053549f68068143221549ee0b983dca4f30a4c07e81b4a4ef01e447752758dee00cc4218841215a413c48e827f1582120417d88caa4e700cc0a1910b24a53bce04a8ef3012d232e391805f158247bc1e484a306c622bc46552718e4634aa937c70b0eb5476e8ed90f492d7176c4b5526d826a43f23c7c0790f1d49ae391874ca3c70f7c13f5191809646440dc907323c549a62c58584a4cf00c429c8feca4cb15043a752298e2e48a2930c2c30e020f9c047888f04fd480e0289202a4bf1a4c82447958f2a0f728c8c04b2321497638b805506fd496603e842111d5100e02884030516124c8a3525780a21c5420382908c17244c30552538dee4032921c0930fcb21243f252418e4214bc019923f8dee488a91ec02f21f91d963b28304a4771bdc38e8963201947b6017805b23d948de0b883fd036d48ce168908aa46318642a3905aa4570b8c1ff8290a453015427c5227805e1c740a29223a262024a910c5890ce9185630a921f8c2619d2786cf0d04fd487626882d70789486638e8826a42f01547b3505380a6414a908c70120193d9e16a8f66a2eb1ca48ba520d8b5a2414422520385d61c2c8f2c3fd0521474e3948932a2cf1ca4017813722cd46fe38184e8a33f1c9c8cf51a38ab61d6a8cfc02f028a43f28ccc7330eb53c367868192a31b1ca414d517d98d221028b7c72900be04fc8b3c35f22cb024c8afd1110535456603e8f66a2770ccc4b886d305220a3c1f9832906ca11dc20f82aa86670ccc1fc828aa20f1d041575101865211da82ac3710996415287fc02f026e436e02d836721f6024219fc3f9067d424603980bca0fb149c3a55011909a038a807c50122f613a2805c0652015403601c831121cd402e0628139231924864858920a00b1c541485001874a441c3a74ffd83b205f27fdc2bf06a632427fcc07124613fde176804700e63d9a7fac70b051d3fce2e291289fe317149004fed8bae13aa7f5cc6911193fa616285371edd0cfe19f828a9fcb181429285029edf1c0c873908709d53d9e39a870b06ff23ac157829106fe0a3a7b2c71705213d760df8824963f2d7c57f81c9163d3d6e38b828e9eb3498c2cf4f57866a0a3a7aac20111eb1d8c3028831906223d27a0c16d018a00dc7a04f5180e2)))) (q (q (ReplayFast.packedGroup 6 0x48ec02f805b00ba39ac7198dad1bc21084477539f845a08bc9ced0b70b054e6e16492732476016c73a85971b614e6606c8824a72f00bc164925324e648ec44a805b00ba212477981fd270637a42cb8da08803100404981fd00ba4e5a9cac2c9271e137c116822f04d61c4485b802b1b1a00b40288d81272a100481c81fd272f4e0c6c1539590862124846894512d647848b08d9b1b321c7c39187611b3a36243c89112a71f08b41178d8f271e1c8403090b71b1a00d471253938292050c6c85391805e4d529c7cd871b1e4906030924096ab024c0308dfe966716342a68df708ea11a42378389271a2c9c59d8e4d0e82427c1688437068a2d541c98b32a71b04f40a18d7ea69319c42cd51b380da2262320c0c5027219028d5c0672365108e162925280af37dc116822f00ae108c6ae8d6d216e359c1629253215a24fc117822d216e359c162874e8847108c6fd51478b16395a211cdf7059208b4114822f216e108c6c386f700661d3c49f8945215a212413f840107be07f410182051b063604858c053228d108e2118143045e08b485b82c90fca00bc116822b1de6024c0fe820300be37649b38e189b9342c49bf4401a6921002211c2c924a642b49c74401812e3bcc0a48d9080af37dc21182c90fca108c1648215059200d437a84e311c213ac87a85d10802050c779809303fa015c02f82291c7a46ac6e140578802050c04980611de6080c0fe822d045e09b49c882d12726372402b938ca72708a41159392880308a46c08d9b080206d40fe8211012a01746c15391845208ac0a18ef3012607f4101806127224e4e97a81b5080237aa9c8cdc9211636f2211c6f51aba00ec21182b5058a0afc6b38d692722238487a8d6124ae35e29c8d1971af61c7c2d54423a7221c6c38e871f0e4635dc6bd8d690846465c84f927705a20d446af8d6702720c44800539180761bd411682290e9a481c49f8d61211a42b427590f5251617446bc8d67080201440dc538f927e1d3a9c6c4df00554e2e3b09112a7130aec70d53878c5608b4339822f1c864e146e285f70bae08044e589c700554e1611682290ce606cc579caf303614e0e116822b0c3207ca9c0c6f50dee390c02a8e1aa6ff1c7c3a6537d80c2017c02e8e451c5e422c6ee5137856a0b1c8f28e1a8dd308b411786e9226d4dee2ea8830a6f3392426f8e4509ba390c33886730fe61f9c72885f51ca6187c2ea8603159d469e116822f234d4dde33887310e66166a9bac4690fe21fdc4045359a6b209f20c0c1811bed4d56164934e83030604704503980ba07fc0474db5818a04e407141819b6a06049aa8d64916737fc2908e06830306046c242af829216446c84181855e36d40168143207216144598181226216446d9513180c21bc4164852f0e42488a0c0c06109ae050c18a802d018a44c49ba8e5d00aa014c7118dcf04c60b0c13e888d1122225441288511092037c0c0808ea6eb050c291810ea2631bc4164852f0e4244c48f648b3805a162c0a183151cd20b249ba8843113622cc1d283510b0e014c6e485911b5a48bc9418e3303fe1cec84f84211bc14dd6378822d0ce219cc117908d215a09f492590b71cae14ec27453658a82165c7345359912a2124779503988d21fcc40648b789d2442404942af9b6a19c4339903908ea11bc1578385116e0ad49b282c305924d642c35373929e42bc2745359802a005c239867300aa4d647115365916e0ad423a846f055e0e143388673207236d400a801708e64d942c384e31b2e0b146ba93598e6a1c248cb86ed0fe61e6245bcdb5005a22dc9ac8d9706261bf4873889112964dcc6bb80491cbd4dce6cb86fd062646b29b8c0471be14d4e85688b29b2f365c02a80491acd365e6b680471c3922de23a846f055e0e141a88db5005a4d4c6cb88b70dfa439c446889112a222d41d2847508de0d440a481431b22366484d875d0f061c9c6c7536f9bbe4db6210915aa6d7163473848b7805a365c6c38e2702860e9445988b71292213c42491cd1c3a014c6e09369011e001c0715369845a08ac0fe81ff1bb24d9e21081f0855f4d4c1578df08edb1a0c22d42afa6ca4d4c3b682b526b60b0c16282af0e6a35d23b6d36726a638343ae8d970dfa09f4448894b0ed94d9e9b28db526a638346cb802d1b0e357437e82c321ce2234827936726d2362402f9174a6d3361c37e802d0586439c856893f111a21949b482df1b294da638e874b0a3614ec29785431b1a363c6c980532462416c84a8d811b0646a62ff840b00ba07fc8d4536788d211d41a58c8ea6af08bc1159356a6cb36d49aac0490b0d4d2e1ab8139074949a639a82ae9b6b4d4c6da4e25812647748b04db588d211d41a58db51b2e08b411793649b2f38949a58d969c4b0c4418a8e249c9b39341ab83531c75393633886731b4e0d548594db59b6a11a423a834b045a11bc117822b1c9a362c7278e1b063616142c384dd005609b41c28e2f149a0d7c6d485b5026536d62348475069608b41178db51c9a362c9a98e1b063616142c384dd005609b47179355056a49a413e8e45111a1cbc036904f053608ac50385910b6a36a4083898ea6ab09b471786e10db228c415d91a31c954d4e116822f26a536d6116822f1b6a4d4e85b85869b6b11bc234847506964d549b383831b6a08b4117936b26d24d4a9b5cd891afe) (ReplayFast.packedGroup 6 0xe0c9c98df306a633fa459c181014e15e46fd8df700ae029c0c0857913160ad46c2916d08ea11bc01d8df106224a2c44888511b6a22ca8b6cdf11bf63836020870326aa4a2a459cda326ae16442c6838505c222ca6c3ce0d1b0e148429b8e669c1b395c72e852b1cb5361e9c88e6899131b5c36c802a93174ddc05380571bee11d4234846f191209ac136834526a228c44c583111b0e4d5c2c883849b0f09b46c4846f268a35fc1a98a34931708a44f0826b1b0e036c2da898a99134e5c234847500ae4e540238345008a00b49c79377014e37dc9b88d851bf636fc18884231122225445a90af22da38142b38c891166162c2c68e0d2696368a9cbc057272a011c9c78df7058a37c29cad38f00ae37dc116822f0056292416282bf272e02dc36b9394a72f4e3c6fb822f045a00ac52486d7014e015c2de82bf058a02f49cad1a71be237cc148843311d54e4e4598dfaa723147c739538f9c0e4dde0538057030211d4338846f0e0a15a43ad87310e6a1ccc1c293570b454d9e40f84d2a6c314843909160a6ab421c2744f3b9e76108a9a4c5270a66395a52cc02b09be1672053c057014e09b452c525389be166a86fc04726c12cbe6ca83111c45263e86f8d8c814f015c6fb818108ea11a4237822f04564e7c1a28b2f26ce263c1c293490266029c15a93510e0a4ddc526c5570eb5029e09a80a726aa3612053c0a71499263e597898f24a54e3633886731b1e0c449255367965e37dc4c792531be60d5470652538b2e37fa8d0cdb306a638e28a3ce1906a63692597c46f08ea0e0c3388b2f0dc21b9c3c485a0965f015c52cca330b05029e59780a7190d28ce116822f09ba0124015498fa28e11a423a939f068a380402b8df7030236148d0858326a2051c116822f009200ac9298a591be20c4451980b3131d296652c9355862237c2929c46908e6146c2938525259a388c73985ef0be20c4473d8dcf08120f9c52751a18302015c38293770b06158c17a875aa32b327c938514789ba160a86fc3111c393d7623a846f045e08ac0998597070928ce116822f146228cc0154ef3857a4652481c22d045e0e2c85b8d76800f147401d85ad0c8a240c003884f01c53b9690680929ceb1eb43cc4e718e0a11cc33987610dda1fcc3f387989bdf024c88891749bd308b4114805107fa08740d8405780ae209c7034d77805e00d46c648318bae20c2599cdfb0a4637fa58ccb4316b629e61c98b3694eb25ac8c78dcc93231c9c87e48efa1be038a413c4690fc31fe43f988088a9b153429685231cb5153672b85391ccd0e2e019802f1b0d0abe028838a85131f843ee880880af060402b8289055e15e42c5854d0a7614bc8a3454d9ade14846b642af8512015c6fb822d045e100485b82af1aba359c6b8831100720b149298527112235bc42885971b6a357a157c46908ea08bc1168057080242dc1a282890a3637dc11585430592150429793931cda36447728f691cca098c18892530b2e400c446889502c636bc30c884913222c64062805b1bc63d74941428980ae08b41178289055e42dc200c4010a76150472c44019ae214cc6b642af8512015c6fb822f04560abc6ae8d771ace35c418882c524a6051c44888b526960e946af835102d204ca157c22d045e150c164853b0a8214bc9c98e591cda36447728e711ed2399426e831124a6224444a88b510920e941aa8e3504da48c40158de300a640e46e5428980ae37dc0c08289055e14ec29784010af23632200c4011c1a163416485791c3a36ac188925326a64d2a200c2c90ce219cc9258e6b0dee494c38e934c855f0a246fb8d5d1aee359c38e86f7058a4d34929428980ae37dc23a822d08de08bc85b82891aba35dc6b685211ade16346af838902720d5c2da8b42851308bc11690b704d637dc164853b0a5e363472b84df005616340288dc7028600bc72f8475045211bc1c48dab018a016c1ab8a79192e307c53a828919da060c0c288291086023a02bcdf700ae3594164938f104e0abc0178143080215349a788ee8a9b10046b28df700ae4e3c41382af045e08b485b826b09be00ac0288143059211d4237858d21362ccc4208849209e21944a28def0a9a39d46db805b127638ec3a0905b112e17fc6f44e75a3c233fc1ab8daa9bd336dc6e88de9127605b40ff8e3b03a2102c84f4def9cea478472d4de180b601746d888971b412cce0178ef323da024c0fe8db100ba4e0c6d048ef828600bc117822d216e0b241158e6b1cae47844a288491de6024c0fe805f00ba38cc9b38de0880335946fb8057271e209c157802f045e08b485b82c90802451c37a85910b1636b48f68def108510066b28df700ae4e3c41382af02864e42157c22f045a42dc6fb8d931b1a10041578d98880308bc11690b71b1a00d437a8df705921c748f08401127a363c87591a0855f00d42c58d8f26aa0abc9c64827a71e37dc6b282c900ae0604413802f02864e544778b3327363882599c58b0b6a2cca9cac72100c249040498849128a45842bc8e1c904f37dc1648d931b0e1bdc01984011b1e1c840308826880337dc164858b1b322ccc38e81350e964774200538f9bee3594164805703024e4c9cb8d931b224e3c9ca8d87006648342005397845e08b49ce8df71aca4e4c02b939111de37c49cb939aa4770e0470c48ef859219c4339924b24e6)) (q (ReplayFast.packedGroup 6 0x181c73e8e631baa1bd493386cba11e471a124c223045208ac365826704d2298c4fb8a21090a092445246cb8d9637544238d9c8d97016c2fe822b106a373c6e98dc71b024d4c38f918f0baa1b2c26a80c511da31ec0e68836906b211c6ca8d9b1b1a4d4c8c7878b1069211e101805b026e031479c8e5d1cc24d4c8e288470121217633886730c4600b46cb8d731ac235746b18d5f1af613548e385d702da0314031860710ba2b2c412486990d24e1a519d38f00f2438a434c0a71ad236fc519800f00f24eac8a08135026e21a46ca5141856a32240538d690e7a4e246df8e731466020473486050a5a388c019820300ba4702519c2b51912029c6b4873d271236fc71180331ce6080c02e86710ce6465c73e86231466450442080910a3614b482d8e68a283181c101805d056a43ac42a8865228239a488391bb06a20db420593ab03a347540e84a33814e35a46df813514664eac09b813f1b2a15f4737473d845a19c4339822b00fa1cf4210908b0c3e07ea871c155146536fe1638df0991336fc0538c8923321ff48715199856a11a43888337268e3bac40450e3856a19c46b4938f273a19c48718d6890d308a4117886899130ad4644800f25f236fc05386710ffa35a404080790b3932266df80a7056a11a4644919925f20cdc0269347101213449c2c3bd024605828ccc7fd056a029c6b491891b7e19c49c785a0991336fc3879385191135a68cc8d691ae94e160788582a6a3012c0b04dbfa75a4e1c9c2815b056a4d4438892f9066e01443fe82b5051a0f7c117822d216e240c6fd8e071b7e0b0429d8df3232e4d1c7098e0f0f1625ac41ac835239d4d469a89386a75b4e1c15a800f25f24d429d5cdb3058e36929c4cde7058e37629c3c0a71ac94e160538d65056a4d443888337051a11141e253518ffa37c41638e06a333466471c82b91c45466616082c71c3135a66b482bb1acd2f6639a9244946708bc115836d0265267e10780b690d30cf407f48318e220d0c14740a7856a19c433980a703fa086410f821317b2267c13691971466188c8cc886920b6361c6eb8dff1c0a36fc6fd8e1300d620c2434c26d1466084c10f8219045a08bc28d80ab234e00ac47584df0816375c6ff8dbf00d637ec702860510d1466639a843f11d5267e413899ea1bf052c0a8805697b301bc039807517b2267e15a899f270a4e1c6f84bd98ce24e22053c671014e46645ec806f00e601d40388ddb1bba0afc9d54bd9a332029c15a822d0456015c02180bd234e437c9a88dd703e607c42128bd8a6a30ad49a892591bb237741628de6a1bf0d0c86f53ab9bce4e2637485a2a3330ad49c380a7045a08ac6eb807103e607c421284211be246649c25387808e4be28ccc6710ce62f646e087fd0c3d2f6633886730aae15ac30f40a7814e003c0218057008a012415a858302ba02fc2b3855117b11ad635c87fb0d693706382919897b319c433981bd0c4217dc6ff8bd91c091f863dc8408814f06f415a87e11b82029c4aa9387017a18049c48582991308b41178c88a71319c433985630ac228cc2a5862104da4e14004538780ea029c4aa87e101594e166f982bb1c0d029e3f090e5014d4d7603780ac814f4d746e087e1037a0ad43388673017a02dc053814b27124d442ab856b0c424e149d58009056e4e1c7245389845a19c4117826d14b14d766e087e1056a439405e8a3304da4d72872c67121c94d469a89388a6bb158c9ae93899c964e247174dc18fc20ad4338871125f20a3c1a18dc09e8319c46e0d0e500ad1f866e0815902ba015c03984690fc2267a5eccdbf17b237ea6e0c579037a0ad43388673017e02dc28d85670ad2154402c806f00e618849c285f72756370438892f9051e0d0c7a08e5d1b9e39a45ec8e729e83099439182bf1b52362c7248e451e8237126e0c6730bee19c40de86211b824eb49d78bd91c420aec73953af9cd20aec70f53ad9c3a0aec72e4dc19b9e0aec6e052f9866e4be29d5c6730bee19c40de86211c6e38cc7188dc317b318142eb820117b14ea688491e8a4571c5491553a791c60d449d34f0d8e020f9c78653a7a09e0a6a9d2c02f23da03140868840a7471c2c173875aa0a3414487353a182b2010c05d539f845a08bc136808100554e768c485a0a217442c873538f86da01e48c4938ea7370ae404953978e5214cc15d907ea12f0d7c3949096821b099442a904f05360a6408686c9039a209291fc2b90a821c8c91f53958d1209429b2c52926c94e4637882c10e954e3e33891070b3538962008e251cb1390672a82bd1c814dde72782bd1c754dc682284c2a6af392c2978e44a6a714ec2a18e5aa20f0204883522791ae12fa8b6c5410dee0b1c9134a5b9156236a31bc637039237924cfcdf71c0e0afc6f9498b931638bc1648e3893170af41608e4a9167108c458d35307491dde294919e8dd3007400f87311ce10a1e1aa88b122e90a1610186050a05060602b8df71b0a04e40a18da300de359202bc0a700ae0a140c085791316146c15a8df71b0a0ba48b642858302015c0538579131611a423a88b3068a0a148d3828704d61ba43bb86ed09be0bb49c98ac89167060402b80a70af2262c6fb822d045e22cc1358711008e0b4c17682930056137c4cf844127262a941d08a5a933f137c2bc822d045e4d5c9c9899ea6af11d423781531b46) (q (ReplayFast.packedGroup 6 0x25142bc86b2851300b402b815f00f207ec7048163084a0a2403b8401005e362c6c7838b1b3246cc37987df1b351006391805700b2060401680931082413c560840106aa43f47224401805a1c8c0c090fd1cd50a2602b80590302392c6ca8e391cf200bc6f741fb82be164402b815f00f2058c0c0840103f6392c7348d951c7200bc77941fb805a058c0af84010512382402b807700f206040fd872121fa00bc1c58737227907ee016816300ae01640c081fa8513015c03b807900b20d4408d86cb1cd238cc1448ac08d97015c02c818109ae1b2c6ca8e39005e1cbc8b246cb80ae01640c0808504520a245608e2f1b12376c939802f1c3226a458a8b63012615cc42088451bd222d46e183a502da4e62144c05700b2060444f88490512024a200d3651cde14bc732438b9b2a360c6c48d9d0a5e249a144c02f1b0907ee7348d8f1cca00bc2a0924282bf058c02b8059003e06040168e0902be1c440fd8e691c8a36b46c780c5080247b4420904f10aa48bc719811106a20d5c73587610dc6444a0fdc05700b2060401681fb0a5e1c8491e87210a5e00b46bf912105110a9637a84e883f7015c02c8181005a38247258d951b6600bc0fd80931082413c1528de700fa38e43978932854b38247258db31b2a015c0fd86411cf206040b18085037a020c39d82a506a244f2152ce0903f60164016802f0126210442a910282bf058c02b8059030200b4704838b084a024c42190ad02be39a4722938d123a387a0afc15f030200b41c58e0902c610949a78057010a0bdc152807d03020164016838b1c12058c2128093108243ac42190ad003a392c7118d951b66379c945927d0c82249472e87011cf239f44508e7a884b109429781fb83f614a473744259cd210062a0853b1cca15e472b41fb8a5e148c2bc8e5c82bf00b40c0808502be2cb20b1c18100ae0214016808100f607ec17b840102c62cb2200c08500ae02040fd82f708de01ec23a838300b200b4704858b0af2100471c8e191c5e36242128e308803015c02c84011c9e39e47138d991cbe109629d927288030e2c88a805700b20604212889f1092024c200835f190e1b2c4c7853b165d1b2e725853b1c851096394917505360d7c6d441fb80ae01ec040807f00b206040168e0903f6162c2bc84251c9e390c7178da91c96362c29d9166884b00b421286cb1b6e36cc6d38fff1b551b2e14488411092413c4a286b31276474c73c46b39c7238ec8f08e30884b00b470485791aee1004212853b26a638c46ef8de91276371c44f8849207110962008d771b2a379c71c91a11cba031429c86b2880336cc29d8daa83f7015c040807b00fe0164007818103f610942008db30a8236ba200c51b010a00b470486cb0a8210042a18de31b2238d49668e6d005e03141a985f1021a372c42090388d9736546f38e39234239bc01780c50a7e1ace0868e73108237a481c8dce884b01ec03f808100b200b42128d951bce36cc71c91a12749109603d86710b42007470487610e22007c39c86ed00f601fc0408059005a10946d38da11afe1c8c017809310822124827894522d21d2c6dd86f30f2236e2212c081005a0a24420904f245e37ca144d1ed1b0907ee02b807b010201fc00e802d1c1238bc6d48e4b1b1637747238723005e15048b791ed1c9e210c42088490ec21ce4846904f128a0a7c8b48e431ca624a43778e50814f38d41a98dae805b382415a802d014e4e1c4c582890492015c04082b5014e4e1c144824900ae262c03c81fa85130a2472582c71c350a2616482c31c4507ee9c386710b461d8405382b508e619cc4c5873b24b207ec16482c31cd236cc7118061027a1c4412480571b2a007c007802f018a444c148828f07fe0c1c3cc91ff06a2044442b884f1b6907ee05382b526ae37747228e4b26fa0b1c3908e1b0a021c4412488f900ae06046c5884b001e00bc048913703fe3712053c469051207ec15a824900ae003c3828291014e35943598e53057a38fc3748735086a1092359c6cb014e359439a873126ee1fe435946cb83f60ad41248057001e1c1414880a71aca1fe43748435084a4ddc359c80f1c81109623a846f00f20e241564249809a20c20fdc0a703f61cd41248d671efa029c6b186710ce61ff43f987e70c4635e46bd80a71ae6181c15a87f91afa19c492286b3084a35c2359c51b0a9e156c6b78d6d00d6249402091b48493029c0fd8735056a19c433982491efa376402e87f90ffa1fcc3f386231c4238a471582030c0e491428d86b30a9e156c925937b1c391ace7108e2d0ce23da4212c6b30d3a356a124c2b50586092436587f908491b2e23a846f23fe4b148cb442584923954727880f1ca5092639a826d1ce21ff49bc41fba6b638bc70d82b91ad500b64138e091912029c15a822d045621a4139871125f20cdc0289347001e00b414683df04921b2c6cb8d751ae635846bc86f50a6e3fb42eb88e910c6429c4b091c7239e358c3c58d7b084a07c40fd81fd21551b2e70382c11be5092670488690e220ad419b828d07be4d1c64492f900aa01442fe802d001e0134139838f014e19c4339873d1466465c311885d106a09246d98db11b3e36e46d593530d96463a41acde71bbe36f46f28ded1bd61bd493385d70f16247a124c05b049239cc72d8d931b9a39dc9a9813703fe466c53a42498492) (ReplayFast.packedGroup 6 0x1c4310822b16762c9459f8b1b014218dc57b479188e6015c03a8e090dd30a2403a86e88c2f08bc11480ff060e38241a1802d08020e2c4184473906a11cc05d845301710e06704822f045203fc183834303f600b46c384010702388c72e838b8e060e2a239ce090afa43920fdc02d0f2207ec03a855509be20d49cf822f045a00ac02b8e090afe15f48d385190c32185c239846f085a1f7c02b8835106e052c6fd8e010456211c0578533142e2a544e081c71bad211e2378475070628fc51a8533014d20de10f80b883f7053c6b287df1c1220d40fd883700ae15fc6fb885d108e015c0168e090ce216740918343070121761158671045e167486f8132908f4d2473285211cb120de9ae81fb8fbe07ec9ba8e0908ea11bc2bc857d0856015c039806f0706211c41b8df6908f01bc6d1483780e64e4c6f98ffb06a6027459d47dfa6ea381a0fdd375005a19c428d87910ac2159c41a87df1c9639a441b81fb1c721674151c67121be0a8c2cd41fb906e08bc115806d244a36cc86f81fb026520de039806f1c7248946d94835801e010c02b47df906a1f7c41b4343845208bc1a147df813e1f7c02b48379c1208a41178f4106870d0c07f48359e82146c01686710fbe100487c83809063395c71892251b550e06114822f01fe0c1c11686710ce608ac418802b07021bd41c5924b1ed21c8483e893d135e1cdc8958c692476166a1c0c6710456395c70e87210dee1d2c4d7893d0e7a31a48958e310702166a418c22b04da02b48958351104e1bdc1c581639cae058c71848278ce219cc9258e1902c701b40b1438b80820e2a200ce1b1c86010420047df8ce2052c2ce40a7814e391a3c8c14f1ac91cf672c81411b551cde7b481411b491bbe020870321cd1ba6338806f0b451b2e116822f146a28dc015442b8afa0602212cb4f11390a8e117822b070201e409942898e0a11d423787610e621d6c3c482890b220a8c1c142898ce20a243c44401805a3824114822f01fe0c1c1a18e1b0e060e2e274908721cd0a26097859c83f70d440b1414f904e053a0b1c72f2349057e0af8af9030e2c2a0afc18d03122bc20a7ce0902be053c70385410a760a220a7ce0702be38240fd814f006a0a220a7c15f03f610040fd816302be00b47048425029e016403d857d1c8e0e2c71a414f884a07ec0b1814f0b1638d402f86cb005a162c2cb838b9b5e04f49b1893a829f109437a84e303f6058c0af802d029e391c2be8e08829f053c726838b00b610ac359c13d012510ae4208849209e251456086b28717369c1c5805f1131053e04281011eba0e2c09a814f0e3a38d402f8e24884b07ec0b1815f084a37dc377802d1c1204f421586e9127d1bbe2cb858b1c8e04f46d7442582be058c26f939f009a012c37a81fb005a1bbc2128dcb23c2162c6e84425805a058c0af81fb1c12109442186e9a11a20c2365c58b1c8d109626f939f0096013437a86ef0e82024c04b805b040a10942cb842ba3c20e2a212c05b1bc236ba1c5c6710ce64dac85941fb82c6057c016838b03f6013c025804d084a1b2c21585970dd21bd43a786ef801e08ac49f8945211a42b442484eb0126025c02e81fd0dde4db46de46ef8dde4da2374c22b1c3a371c37b8e5f0e3a1d2c4a28849012e40e40fe936e8857013c365804d0096137c0168e09085638746e38dab0dee016c0498843109242b44a2827f0e960f9c38f871d1cc2398c3748e5e8857013c365802d21c208ac476908d109624fc049809722c2016c02e81fd0e3e36846dd842b22b51bbe0c4827e8dd31d843c8870d22251b2e0168e09029204fc7218da90b2e393c38e91610e7a24fa212c1fb001e058c2128135029204fc7ae8da8884b057c0fd804b001e0e2c0b1802d084a024c04b805f00ba07f46e18ddb2706081471b442582be07ec026804b009e00541c58163005a21244a284250d96017c91f46cb90922514421908d09be00b47048e310d66370c3b0873912d6458471e871f0e1a38fc3c886ec884b38745e98e1883f70e2c0b184df02be00b4704822d045e4e7c2bf86e9084a1b2c049884310824234827873721c23874718826b127600ac03d81fa8d9708b4117805900be00ac1358e18884b057c1c586e902c6137c9cf802d0d961092374ce09045208bc09a814901fe1bbc84387368d9738242bf802d10862124846894521c249c471844258126017c6f9438b82be1b2c704416382be3824212816307161b2e01a857f1bf510061448e08871700b47048229045e1b2c3ef838b026a15f407f8831060e0d0c47686e91ed10e2e3ef838b080120c615282888fbf00b40a487df10862d523efd08d0fbe43846fd47df8afe3822365ce09005a003c027804d01e21b2c84682a51cae0a2470e814924811b2e36588f123d637fa365c22f0456018402f805b1c6636b41c0813282c700b47048e4500c21b2c0b1809310861cf684687378afa15fc72390e11c851bbe0168e09060e0d0c48e8e1a8d9701847048163026a00b47048229045e1b2c2be80ff0afe391c18383431c86438470d88ed0dd30dac48e46cb809e390c9c08721201d10960af8e090ce215f42cd44019c1215f4732438b805a4d3a144c57d0afe39620fdc57f1b55058e01a857f1c85057e0168e0900ae060402c816302be01e40fd8425051236247198e3b005e467c0498e351092))))) (q (q (q (ReplayFast.packedGroup 6 0x304a6cfc06f00ee088210bc217219506566cf897e8323141c2cf4005832a00140c84deda082093a6f5c877074237a646b84c49bcf4bec85193949bcb077c12f4db98d1236e26f1c1db2429378603780ba9b9b37346844ddf81fa0912096c12d22710d8646088ad052e0d826eec64d0b8a453a6edc4a904a1376609791e6824b04ac09241a983524cb220bc8ab10f50d8620b846106c137560ce81a90055374e83584c483bb077412f4dd1a08a13126e7d04504a137360838c849b13194c6c44dcb87363422092c12500551e66865906903ed0f561ea87989b8f08246e2c87111b92bae5758aef0dd9370e1d183a1191936fe7df8f6905763dfa2d4d0730b5211da6dec39b074233126ddc04d1fe936e608382509b6f252c4484db3a6e2434a6d8d045097d36be24683f3220136b61d1839b192936ae121857d1f2536a603982aa9b4f13bc2c04da5874233a232dc4ef0cb617f26d0c1ad04890f0e32c83c29b3f237c2614d9d8cb64c326cdc49f04a136662d890d49b2f16c42c24d95892603f41a54d93892603f48384d91809a3d5a6c7c48f253d36360e78687049d362e2788718878713bc2fe434986920d3417e83c28fab1f443ea86ec9b13141c3124d87858649f26c1c04b24f1360601e92608c8b14743224d7f85a244ea215c03d085506062b48180814f149c0534d7d80ca425a6bdc723272135e601c93589aef120496f4d75858a49ca6b8c0411fd135ae03391c29ad3149c90c4d678e4241f26b1c2d522b13586299907e886314cc2184d5f80ca459a6aec0112289209e33f882683f729c40fd4c938de64dfa0a7c701029d29e61cd8a789923173498a424d8d0e0932643c0312071043e09c810e98a71a249514bd9892a4b025aac48325412d3e38491a2967f01ac7f24b3b858e4902597c039237d10760208f6e82ef05dc20e4b2980ca3f8a2bbc4d90aed233e26c88ce91a3136446849938d12264a4c7c4a7131d0d0e03a8342964b01048df42db85b62f6258fc06d24fd2c6e399919c962f14e48c7496b807e25aa585c21125e92bde0389288867f013419f433385c60cca57ac07f24612b2e15f922e9257012c4954ac1896646c254ac72706ae1d743c14a75845241d2200c4890481097e34a825e87ef0fdc2004a7189be4e7a531c0551eb5296617692869487020482d4a3780aa447a519c229092e20343bc87750cea172c3764a17895a410c4ba8a16944312cc99c4a178d12264c12787c5037a188a4fbc4c70486033484c49a984921c441488995835609124c9c4ad1025263e3429298931b11f41d084be931724fc9bf49698cf64c8a12fc4b90262097a49dc81b12671a043514929a4aa160a493c0f52625249633f86790d45247e0f692509143431c12748698d0e0724127485d8c6a1a9a423c695106b048482448318d4642e440948278c5a41823efc3850712033495a47378e6e16823cac053227e4b323c8c8190e7b1dec4054737a25601ec2cd46e980e60b6405d4637808e0b9497c46178e1a4e2a239c0330dee25ba215c5d907ce064a200c1730f290e0602f8ac0868715449d043418e220d0414742a380e60b844b44289a4921a4438490b50c4d07ee3848549010213e47f98efc83031cd4170875a82c7361409b8da2829f0f9c13f40a780da4862050c4ef0ae90276902829a813716c42ce4057829e3594050805700de437a02bc1fb1c12026c28d805700ea027427186e91b0d027670481fb0136015c03a8671013a396c2bc859c813b38240fd80a10136015c039809d00e201d409a80a70af2027a053c6710ce607ec310846f08ea0e0c0168e0902c615fc0c08e65014e378c3028c928303016428d802d1c12149429e8dad1b1e38cc73480c50512425c7354057906a08b411780570afa15fc0b184df273e00ac7008dfb08de11d41c185311c9236c471b835314ed058e0b18e671cca14c472b416382c6396c2928e5882c7147c28e8e6c813f37ec702851f1bfd026e050883503f600b4704822d0ce208bc04d80570afa027c52c8df71b4611bc136934514e20d4c6f940a5845a08bc5218a3f0055027e41a822d0ce208bc0598a5908de09b49a28a351be6368c1a98df6813711d4338846f0ce608ac03a809f00e601c404e809b070618846488c5308e5028641a802d1c1208b4114822f0142146c05280570afa03fc1a1857f060e10040b1826d0056137c1c082a305c206044c64163906a08bc11480a500ae03fc1838e090afe0d0c050851b005a08ac215912b1eba0d44413838b02c510ae0528057106a38241a180a10a3615fc200822f045203fc183857d005a11d4116846f07060604215914713262654015442b805a028428d8e09106a029402b857d068615fc117822901fe0c1c2008181045a185c26f89ab0055060639e838b0e6d0296050851b106a07ec0168e090ce219cc03a8073014a028c03780710c4218dc0c0842b068615fc30b80088c6f11bc23a838304562c9457a8b1716520724239c8311bb902860fd802d1c1211d4338846f0ce611cc02b818100ea01cc0378071070618843c886370142392c7228ddd1c921f7c3028b5e814300b40fd847300ae0604237807308ea01bc1c186370f2201d4338867300e21884704822b23421f7c4188b2701422c7a418cddb06a636823efcd870af2029c293853d1ccd18de03a86710ce6) (ReplayFast.packedGroup 6 0x740994797890606145ea8b5487bb1e5c2e683dc92d325a465e4505892a1dec282906e92d331cc4b4844f1cbe041468f87911a923144250847b0986235c43b88d512ea410c24a83a71b1a31f471f92fb02021df41c382d10ef6395a63ec49518fa1dec8644fe5895a3f92802c3c907d53bae1d382a1096a41e20cac4a10329397e12e8c729b87410c4ba8cdc9a4b06f412f40a18eb219640504791892a1e42687c80707df1e6c1f74c739a1225a4687839b18e625a439ec4950e7931260c48c489a1f3bac6a44c73820a347c40c84ab08f6131446b887718a236346ac8c138f6e41ba5e1ce5916a91eae0c687aa92f7072c4bd496992d233a25d9cdc311a92e363db8e5e871b410c4ba8e3f25f604041c64969997a314421e8bb3200a369422980db090a04146398d1f01b6121460988d511ae410c43b8969046605fc0c28b8d17862f6c64987b71cbe2f7a639cc731a1e34945e68e23030a220c43b8232982712846095047837a1f143be9076871b1df41c650418f3632525d9c81f1766122c7b28cbca00b09745d94f6589624ba2739c7790f6a2012395c80b10121dd43bc872a97672ecc6744cf98f6e201264ac76910092ece0828d1f1dd636f4628848101b639cc64a8cf9094212fc46b8877046606142298bb29ce712ac17d80db09023d9411981851ce62f8c46b898d08a632a27b2c4ab10ee235c4c68d489dd7113c65e4e73890a089443b88a7105e08cc1f0831c9ce30a8483b437b9ce621e2068c37b01a125ee25387cb12f6263a438c871117d38e61eb84769bcf1c2c14847af8f5e448a6e1d0431c7d1c660f1869122e513d627a87189b1b120c33d818d046d33762568de682f705ec1ee4c93894a3632646c877046d2fce02a8f6497ab21e445e83e88833073c3438419258e093a4adc8bd11091eae84083ec8e3f004c00d80b68a0b0d2c1a3804d2009041621a81048733138426e85f4820b0e6412e87b90f5641ec22284910732390c1ef81351b4a202440c87f90ff61f8c2248eeb1db63e6c7cb8f951f3a2fcc5ea86f30f161c7c256868918261e8c46a895b208625d48759395049e4bec08081050c0e1df41c3850523763e425eaccdd01b630f24b2ce2317c51eae22484450896390c09a8dc30f5612441ef87b9263e203412483c51ec63e6c3fc87fb0fc61c047cb8f951f3a1e2c3d1895b12ca43ac1b58e391d3a00cc73847ab826a390c2258c8d088a370c24883df0f72203440483c5049215f42bf8e9d0ff21fec7b1857517aa324a3d2c1871d1d1b063d586c10f4940e623e831ea01f0b8c2044fff80de15c27fdc025002e03fa7f6c689095a093a7f4c4910f862032374c0430dd138fe2569394825712e471f812b00e2095a7f2c4c3208a388a7f1c50d0ae53e4e18080ed01a53dbe24d84be9eaf2f8c0448cbc9b4b36946a44dc39b863d5c66e4f5d8efa04041c34f5b89de17da7abc39f195106560ca88149e830c04069438584de09b41c24f39a58e105278cc7850f0e1bb2776c5c50c923b3e27785f49d6307ac0f2802a8823129c34489930822093a744ccbd073e33a21ccc43507313a066f78c50992700cc4068f9b0afe15f43808f8f1f2614d49aa827e88833a9474d82bb1d310e66224844508961244721839907be04d41dd87b91f363a0483d8edb101220343f187f90ef23e747cb878b0de61e8c4ae893f1926110474e4c93817e36a428d8c93250a43a2740ce43073204d422283bb08961ee47cd83df0eca1fec3f187f91f2a3e747cb878b0de61e8c4ad895d21d624fc71c8e9d0a862f8c0448c929c7302fc71d851b00b201d48c18f908ecb1ee4248880881a303443b244418882036c5bf80891801323671d8043003203fa220cba7011232321ccc399088236f271bce371c7204dc09f8eec9c0f381c73c41a9891e06a273ec5cd0ce939ee81f8e788ee31a5483287709cf311f42624e77910a39ce43782089ce30b1c13f4e678f7a399a737c4cd1df5398e03f81f69b7b36f47318cf89cdb1ee498f4e6b841239a60bf93089c8f1a1c3188e469ccf06b472f44639112118a732c88510de081a067c0cf08ed398e1cd839519b9105e20b83229cc301dc0f84e5f8c96411a662c06f016d316634a905697e7316406d8bf2873333141ca83991919331664a839f198939765ec8f9e9cb709746424e59a0d6130a450c6871141395e17e83a7068d394633d8e509cab076c9234e538cf611fc728c187046d390e3dc906e9b5b36b4654839919f1123624683f31c85393e0c3931a9c9b005c01481b29c9703ac0694e49825a491a3d8c5090b3d0f562e587cf0f620f52723c5c3114137b625686891bda4bea722c6550c49390e19784769c83432c03b90489c7f02dc71d8045048938f67bc8efb06be3e6271dc043016d38e67448ecf028a3c6271bce891d0204ec7584e358a0e38ce348859a9c63010c05c4e2f8d0e12b44c781cf1bd9387634a90cb1c3a412240bc7c5102d38b603988ea9c573bbc75981371e3538a682092fa90d723044354e278c7a0832712c1bd2195388e34490d28e7f1cfc84a82ab00fa1892710c49b09852f56044808d17a91dce248881925a51dc609690488d7f1dcc35f87709c3f1a445214e1d83aa04b270dc5871b2e48a270cc7870056376496b4e0986061d9a703ca5b261d37be67489691ab1304e25f898d08fe)) (q (ReplayFast.packedGroup 6 0xd4c04e51c780e6011c16980ba8a03206c96844e98a3a1bec280800109d14716398875aa3871c2c1738337051946fe3ae831b0edd46e659b8b2d073a2d6a04ec723013946d622082c705823d828d3c04526a1092e24f847b079212fc12588d4a34b061c1bd8e50a347127c34190d0a343124496a50f18d1e12cc865491b838e39dc869488f8e0643c2140c03d0e020a023d3c3130586223a363c8f50c0a1b1c32187a712ba246a8cfc071008a46e28cecb291b6a214444e519b805e0af48ef4dbb85ce36ea8ccc0332735465e02f82bd012536ee19a8dbaa31f17fc88d51838ad2475a88dc72f223545a601d93732399459e4b086c09ba7374c81e4a7594ea347a8b2cbdd17c618e45eb50f1a1e213b2841c5d52105445e88b86c0a2c3245c350515b8bea19bc35b48078916201a8acc1c7094a0c9a8a7c81d263d20864108808a28f2d548c9886892f70f244bd514589164a9a86ec5b721b92ece5d98456a283207c97f50b38f7242ca823c81f208d42e697d90b90d4d44f633c8b14a27719643a9856c8ecf1dd43b347bf8ef21efc4065139890608da89bc07924d1425684a859ea24712ac418512191be115a239c2c708e510c615f84309abb08a46ae46e982ae1ba20a7c03d029d3d0624193429c1304a47a047858f0a382223ac47500ae1da4234834a91970b0446547df858249d21e8c06d07a10e161c287de821b018c086511f8d124caa08ac0770229445638e920a92ef13544bb5113a22634e431d8bc6a22718fc31c8bc8a207129c67743d388fe0f4a80bc2c5056e405a843c485210e220a861c68121861a8a656d1030c7e18ec6565103972a18e45c95101890a08e287cc877214543b65678ac30c5a2afa567c6330c722b3a1e9ce59047106660cc83d2a09b041c8264ed3893e21a2746c49f21d9376e0838dda9d0738dc09e813902823a0a310c6910c4139fe0a481471cfd3a16341887510ee410c497825102821a92715ce2b1d0a3a340a18ed2a12b3c5c28c50938a822c9a5afd09315fe18d45af4b5da12a2d72872c68121a1438e23f90d0a1bf1b4c28c4e85827204f474250c7890a08da859c49110190d1e1358346a12718fc8494da1891e3682855ce9d1f2e0b047bc47438a121d0a5aecb5d15fd37566ea84c6a14711fc11c434784de0d1a84bd0971d72148475f50978a5e14ec81250958c7e18e458050938c662c0a605c76900ad0f4e2e683d2980b424c605839b1809424e1d08395182d423e8478bc90c6a34fa847c63b0c5a2f2a3d9c4910f662032418c681106103c6078802a9ffb1c4494243d387a63ff2843c8770471420603a804701752206440824e864f1a0c193824ea0ff0d5c1a98f86a0fb03d412150758d06127c352888104a141869b88250a09b12a43b6445b8d06127c22d4f57921a1a9a5aec63b16b933764ba904305fa0eac25a8cdc9e7336348c98c929d13048412c424b8952089c125496581ee22962da8584882b12dc42343b7895221a2079cd1f082a1224227812b16d620d4642929b044e12b468484391a6e0f2445280f3076e0914849846d068a0d2c02892c2914b32f453a8ce909020e4417d93191149105668f84391d1220d42278c51197a321469b841508a22f8a016d305005910561e481851d32105415c89649d330f2424181851c46256c1f44415895a071c20a4e8982562daa41ac695096620d2460c79b1011105679c8e228497410c46088c904960d6420a4e818792415a447c095111e439a51bca3705261c442c04e618042398207cc0f903420912732c7e721d10086010801b0265106625284188477120c33d823a9c4b033c1df4811834220426f7d04d131d377e34a8e249b73124c6ef4995892603e44ca4bd997b202a2095c73d025536962558db898930614624412b820a04ac68f4c95a63e314253aca7519790fae979914b146e161a095c12b08f612846d28e89197a33a413a84bf11ae21dc45388bb192a4c7c971879b0ed20fac2309038992b33a46288e8101b61edc64a83209a1f09d47bb4a7584ea33a24b4d29125e6201a095c1050256347a4b2c4a70d12071c732824e88c709d47b1412b92d2369465e8d4919d209d424084391a6e0f24231931f0f360fac45c904309123694082813508a225947ab8c85025629d41458e9888c7369409a83bf0152118a4b4c9691b4a3a240828c511a3e3524674827519d2036c0828d1f0906122c9738d591bde063443d8879115622f4190831d0ed21184687504789164b9a6d2c2b51b49373623d83ec9b4b25a421e9075208e4c7c3cd849725ce12f40828d1f1a6e356423d90611b4a41f4642845307922f8c4b281891b9941f617e8497045212e423b83f7261141860828d1f079211ec98f879b0942418283cc691142d204607d823e8e5b1ca43968810a0eb25a498f879b087a411c6e584a1020a347c69b847b0792418625f88d7117639a41f64e55825a3954015505b83124c6a82bc2fb090220ba054c4890151411e2278d489b9b220c45d83ec88c704146748d091b9a347c642848105f612ac71f822708c50ece9849341036d033e971931f092e08a4259907b2612134c21b83f7075a0ecc0674e5f8202411a72bc8a7105e0f8c18f47718d2a08a48398a7520d21dc23ddc49508ed13d63dd84f498fb06140d88f228f57120c3d58d8c98e7041c6d14bd58046) (q (ReplayFast.packedGroup 6 0x29426f8b330b3216743468aef0d222b9c26e85830f122bcc51784ad13be18ac3be84e101ea4a4464492fb218625f433b888915ba21a46ce89d89913277c40c87f5263d166605286df0dca1e242cc81231f6a4ad2599c0a509ba4b02504d1610471262602b9064814b16cc052458f89be137459940a593121b7c37287890b1e277c25885a509be007c00b84dd0b62282440c848b09a6202c83287fd075a32249c980a494132bbc31586a7125a097426f911f145d262636f86e50f12097457785b50b1e16944ef862b0efa137c26e888f0d4e24b44ba89890b623f2c3fb8fb50fda419483793931ff628244f880db1b093f2e4478fa715913d160c38dd29413137c88f8a089c9b137407e858295e7137c34a81310b39277e26f84dd13be4abc5798819263e3ed42c787f30ad92bce3be86e50dbe1e244ef92af04ba4b245778fb50d222bcc97d8a2e95e728bc4be888909ba13842568ae710d227646ce8e4d0cee2b724efc6e50dbe1e242a68ac904ba4b2457784df0052007c26e84e10b6215bc96181230162026c3488af303e617dc7e5881913b22b747a2863b1d6a277a7e5c4dd09be15b49648aef0ff249547e552c389ba4ad4960c77b0b014ad626e8ffb0b054abe2a68ac89c9b49548614af38052005c26e84e115e63932953c67924bd3efe769904526bd3e8e75e84df09ba3e8c7d885211f7d4a8e4ec92a18c762b7294fc67908fe468a7d3c4dd1f4e3eba94cc6790cee27d2948c9af0b4e2b2284bc029002e137427087b7212d433686684c296672ccc6b252898c761a8448b8e50a50f21dc728527f8312246a92fc6a1122e3d028a3c4a9228d1e5e13a83c90f2d39b62288497005239b497383b2a4a71ee48efc81f263d474e0d2865d1f75425e86c81b10bf5243e6c6890f0bc1421607a8582a05f03d46d05029a3263632811c0f5048940662da85809f77137427085f69f6b08a48324fb3a0d608da7d3c4df1f7649f42908fd09f4b12ac86149df936627e40e489de9e8f3ab415c8f8c9e273f2c7d785d71e693b1692a86a28a031a042804ec385da0a424c4d2fb13112b7e2708ade9adf0ea48424adf845635ba56ac2c5056e406242dc4b324bd1f9e42d81108a9b2b7c2a68ad50fcd153656f854d09be0bd4762851f1d853b1626f84dd1f4e14ac7d04e9f8dfa474a3f3ce9f09be1f9c761c5371f693a7e26e851f0a563e9a6b7c68f0ce92b7e56f8fc70a9a0bd46b74adf9ae6137456f4e3b8e3a477a6b9c4df1f6535be26f8fb30a361b7c36b875b09ba3f1c56fc5211f492b5628d86df0dae1d6a447c81b157115366b9854d0a5a3b123f3c4df09ba3e823eec7b707311abe020888e8a9b15346b9462f8afa41ea2a6c7e70d5e153426f851f0a6e3b043ee87b71ada18ba3f3c54d0fce17fc6b983990c5d2b3e4b087a28fcf2b9c26f84e11e262b3c26e84df212e1f9c7634acf89be1abc28f8ec309ba13842fa86af0baa2b72317cacf15be18bc56a4d6d89be138478946af89ba3a7a2a6c54d1ade147c29684dd1c7635b43574d6f8a9a38ec26f8f471ade1aba7a3c54d1d8b137426f85391f4135ce26f84dd1f4a3ecc2918ea28a9b15346b986af8d5e4aba6b9c4df09ba35cc75c8ebf0a3a3b126b9c4df09ba35cc2948535204935ce26f84dd2052148c817454d89be13742a68d729d6f12e48244dff8d1a494a356c68d0ce9027e26f84dd20461ab404f8dff0a3a1ac2356ceb709c21abc7a386ad0ce93d1e26f927d1e8d1abe27086af0ce93ade81184df1f763adc28f86b11f95408e81184df09ba3ebc7d08dfb0a4a49d47d2527d89be49f43fc8fbaa4fb49f428f87f90ffa3f2a93ec4dd0ff23eba75ec4df09ba3af47d085271f4d3af628e85331f693ade26f84dd1f5e14747dd4eb5830e3caa71dce3b09be137475e8eb50a4a3ada75ec5310a3e3af271dc5391c7549e61338269105d1ac63588e0124ea3f12938c5b924e1408e93c902309ba1abc6fd9064a4f313747d152758d5a4192938c4df0d2a49c2939c8791216177a938c1210b39498625084c2a4ab2b9c3168adc8d631ac470b86ab20c9408e26e8fae9c77137c26e853f0a5a408a2edc5db09d91e9e37e87a6883f0a7c29985aa8837107c20d4c9982b238ea5fcc189030a2ffa5c8cc9917f2061c5c8525180e6472a047c137011d492e02d813f0a82024a0e1d04f21d6070c8f7510b80c200cc8855241818a04dc6b546b78d1e1ada780cf951d4604f478041d38df6074a7a3d2411f8e3ef42938fb29e8b3d247a3869d1e9d180e3018f450c0e3ee2301c6050c063d327d5cfab1e4a17547984fab8bb2175c7d550f382da43ca921c65d0bf9298e07b8a62a48349047df852b1f61490629e85251f6923964728b24a47f1bdc1628d6689d701042754a7180aa29c492e520585821c8c0a49204a47b087c05e487da3aa423449f887c933f01c44cf409d8582017c04e438186aa0e0291dc55102ba4202322c067027619124b9c42112e548de03391ea89d324fc49e908d21d613a2918c8e512d5479602891e4a45f057405f4947928e2b2a3f2c7e5012d48660a485aca37b46f404a521580a248da905c8f723d507060e08828a40b1d2c8ee9196a3cf45f48f45179a2f2446a8f0c02f028a024a8efc6f10e91475e3e9861ea3ab1be42ea84e49043122c41051d38626439a8e7c065057e) (ReplayFast.packedGroup 6 0x2cea3fbc2ef245d1fb60ac8e308f2b04e42db46d7808a01c410780b88d63005c2d982290d1a19d435880fb025a05d48348465098d1ac611485850b061e5411f4663893e11fc33c823910ee3a146f44235830e08d2304c5850f2a160a2fdc511265116de1628311116516660628d6a864309d419040f1802e03a407840e5802e469c01580e50361163e5fc8b908a9b15342c78cb50c6a32ca2c7c63b0c6232e22a6cb95173218b45cb4399a11e0e62270c0170e224e2a26ed1ab000643f21cccd411a8a18c45e640a5a156029475282bd1f05029616482bf1d3500a61ce8456803f2d546c68bda802f007c57787f710361a0426e839910ea24b400b867908fe08e435280d50b4a160a00bc0290732235400f8aef002e19dc83f8ffb253226942c78a610b62393200bc01700520e64496801f15de1fdc40d8681014a1a8c35285a51406474c71a925480530e644968029003e2bbc3fb881b0d02005c27089f123a62afc33b86a51f963b12270c399125a1fdc00f8aef10361a0433c86a30d4a13847e590ec873300a41cc8ac889bf11ec8674399802e137c3fb801f15de25d428087c5208616dc35481bd1c8a2b9c3038609002e198c6b940298732005c2a6865d0caa18ac3fb84a1003e2bbc40d90850d0216dc01486a7125a410c4ba8251144a16642fd8aa119ba29ec1ab929f1e8d17ee3fb801f15de25d4280881b0f961f7495e89f88b331fdc00f8aef1036153431580170cba0e642db80290d4e24dc46f85fa80531534315801f15de1fdc05284df0b4a166494c80288bf71fdc250801f15de206c534847d098516de8428a2e87331fdc00f8aef10361534315851b25221a9c49b88df135e16dc1cc854c8b6f29a42c7c7f70942007c577881b08b70e8473c43998fda1cf2014c59f0202116a012c92f12124b64984401f922a005e0128017003e223c577401f8d1a4b2400b8819003e419435c86d70b1e16dc5644017802e2bbc96486b1002e2bbc0528dfe802f17ec4cd862b002e26cc31d893313e9005e4cd862b002e0e6495140178f7200a400b89cb036e4c224e5caf313371fdc4cd801f135d26fe33b90ce93371284340801f133629a41d0847d1cf2433c46e8677121a1a9c56e907f2521266e4df839b07461a042fd8a7b133624b48218975140602947da89d914923bac550898f21a62b9c3498a2e937f17ec4cd9121126d266e49d86a70cee169c4cd89f520fe27c24cdc5a51c9924ce01480171f760e643e181b08bf7009400f82310052005c2fd81b3126626fc554899b030e18ec34093351e563cd452b87ed8fda41ba499c2310052005c2fd81b309ba1f7431592a113963eac3168f130fb635b44e747dd8cf224ec49b88df1f4517ee50d84e18cf2137427087dd0f6e18ac2fd893302fe3ba44974a1b804a007c4cd86810fba1edc315933520de295a1c4c2fd07560e22509c47b098528260c390c6938b12e494a479191be4d7a0f9c45b22920d5c861401fa616007a04fc6930f21007e501809f15de007c2a6862b09ba1384118867903e61a045048fa70d461fb449788770fee40f40bf85fa8fef009455c41f3813e2bbc118801f004a137c014801709ba06cc0f989bf1552061c7928f270a423cb4447927c83e7027c577881b013e007c28d854d0cca2bbc31580a509be3e9c3fb8ebd0d4e24b4348911f0b460484517409f803e027c40c92ac803f00940528029003e284c57792c90cbe193c32b862b154a27145618abf0b862b7c50d81f3093e07244508dd71e9649d44078f4e942700946cd8aa524e2009450984ad137e029426f8029003e16e471a859f03e62ab484381010c6a0724434876d1e923d2c442880f0cb220ec4138aa89b374214564881b09be02942dc859f020238d483f8ffb0d023b1449690431b35421634a9084a10f41fc7fdcffb253142161159064a0ff19643ee4ffb8b7a16626ffc5a51bfd3f2e05284df0b4a38ca7d1c47f24c1366e0128a2f1b362ae2317c1010c5d3d1e95e8a02951f12b44348635266100960128989903e1cf2410cf8b1fb60d7c782462fa0fe38f2012c82115de18bc501867908a200942d290471ca2276456e863b13122a3a728c81f0ec9202e2428e508c5f18bc7da867d1042411c22880250b4a2bbc40586950d221994876854d0d4e271450d8ac3125a12b40e49234901716c4012462f8912009440c862f10153ade25688689cdb3d1c7bb46df82ee11da36bc01f002e159c05c424d9dba3dc418d8fd2804b114453484dd0b061b5c1268017004a1b7c07f424d89be02942cf81011c6a47f406a882115de4bac4ec8ae7145e280c1268679210d1b7e40f8e6c8daf2b2436f86d71f46113c3ad4db18d024cd2644c6fb22d1208641087f52591289697d88150d0a2892599c11f123d2bce31587dc9413206484b49df9b623b4a4c4c68124bd1f06189838a8f23047c75b46e589420e84703459989ba4212052c77d0dca1b7c26e8789014a2bcc59985991c9a1e44577868d214a1f0419e876913111e465018a2f095a19e43c890c48b332ccc36f86e50f1202945798a2f0d12277c315877d09be137453485990b3a160c34680d515de282464490b89413280c242867914112cce36f86e50f1202945798a2f095a277c315877d09be2ccc2cc859d0d1a2bbc7e58a03256a19e48618819254a223a7e5c6e50dbe)))) (q (q (ReplayFast.packedGroup 6 0xeec6c285a9073e18146ca83c48b5336741dd8135087228f41d083c51db50eee09a8015004603fc24b8135002a008c07f843904521b8436c86eb04e2102c4c6839f0c0a16a41dd498d8452263437086d90dd609c451a85a9896a16a24c6c439026a00540118d9d06a20e546eb80ff04520bec137827108160eec3028df5147a11f424e898d11aa410c4648dd908ee12dc6d28a049bb309ac7b1823d091e3c8c1f08a389baf361476d8d950775375624590729b3b36745334dd186360c547b14d9da5b6036c4ff4d95895e133c8394d93856a0f12302c26d1ef209ac7b1826d21d20ad400a801d05723a747a89157017602dc7888f0b1e863e5428d82191f223e3c03486051e461c0c4bb4d6d9462036c4f04b619c6e3a0c73f8e8b02863b42560c10516c122a6348850701351b7e259868f1c8243c4560822b09164aa48a2832d0dbd1d9e9b8824e8e3f1dec6ca470d893e0e6c6e88dda86070c0c3b34021804241ea372c6330d17169c35343f7839218d419342418242491a010c24118da35b406a83f71a6e008469380f5107a2d4c66b881b0dca1da424b90c91b25090624b883d048203d45a942418042349c66b847d07ee34dc24f83a11036131446e890d07ee34dc0108d2710360fdc69b86830042349c6c98d9d048234b45e285a71ba90fde96487f5229d0cc61c990ee86571a2c9704021903e375c01086b91a6d008601092eb16a500867128c6d0d0600841958dd5126221bc4968975208607f42448229095a38fc97d886902021df469a93290a26141c696863f0116185478b820d1d9a05fc3f68244865700847128c6d25d62d4c25686830b4a169c696832b04a221a40808d350d22141c2ce432b8d06410c444892d12fa4bec3be8e351a6a3934191c6350d4500863868d372342206498f8489098e0fdc0bf908901aa1e6c97187690452343401084d308ee0cac1c782f90662335c1d68481194a0c8c13a88a880431c3469b8819263e389425884cb26424a74228844f0fea34cc1d98d35178a4aec010871f0c623c045a9470d90324c7c3cd92e30ed21224984907b02fe03543868b5325364af46788cd70eca113c6868ca5090209d445493108e1b1c346ebc45117891c360fe8e2518da4c240bf868310324b8c98f870d0f36122454f84ad1cee34cc3b287ad0c7619dc1d98dd7196605d46ec8d351cf61a8449690431b4a38fc67881010a222ab49944e7b8b4e34b432991509c9b19dc8238d328d731a342d986b89c4b393440f825d026a12cc24484d317b2389273bc81925cd27de34a90491c8227da72ac67f15cd393641a8b529bab1a9c352863b1baa34ca724c5cd03ce188a723c635124938c633c893a9c3b036c20b93369bd711fc06d8deb220137fe3df822b0d2a19d42e385a10b3a37fc3b085eb1019386624b81ab265937fe2d0859d0ec216026cec4970f7e08a454f85b109de2b7c2c087751b3a1a5433a85c70b9238626cec5b109de16043ba90d501da03d456f82291fe634d433f84970f7e2a7c6368e1d0cde36745e28635208e37fa70ec5b121aa13bc33a85c70b921bb40158aa10a121cdc04d87311ffd364e6c98229153e34cc33b8d9719ae11f47188e1d11ba45244868c6d15ce1a9c34a867f0b4a169c33a8d351a5a17342838adf025a026a6cbc4970ef641bc07e8d97265e161a718cd93094239e270ec62d0c7234d469685b11c6a1df434084a11cf620526c9c38f07360e846788cd70ef6364a70cc6ed025a142404d4dff9a4e0724984817f1ad5378e25987709bab19e461a84970c6a34d46ea92e69bc3206c5094cb3a63632cc4344dd98f8a1f4c66e8d349baf207c24b8a9f0e5513862838620871347e42f0434585fa0e241d5838320e213841a24dd58b8a18ac40e87b71a6e17d431f84ef1a59371623f8fb31f45366e2fc90b10be935ce1068dc5098535b612e8cf09ad7127c6a0ce77049d243e33d818d121d33760e48e469967242c4424bf9884236a2055c0330572017c82891ee814702ac051802a86770cec24583c497b70af48ba4bcd8e421bd42908746916f00d429a805f116d2e6618a80e2802f03340258016972f4124232824295032a040c289ee97231cc492244eb8e06175c27546b380b61aca579c1ff13b12bbe565911125051d863b087390dd900be02d802f011d04fe7e18f05027e3aaa573c6770d452b7e27980fb0b051ac62d9912504521a3432f864f0cc21ac433a91b10b3a491c0bc84b71cc5220634188810d410dbe39d836f08360ab200bc01720952b7600b8dd48f67005c3d94ac9802e3ac2561c0171ca92afe00b8de29573005c724472b802e1caa556c0171e312aa600b8e1c954b005c6ec412d802e04b2550c0171c31049600b81248b53005c2d449f7802e27da1c2c0170709185e00b86169467005c51947d5802e1f520cdc017033529ee00b909894d3005c8c840e7802e039a08ac01702290bfe00b82fe8ddb005c376402b802e00aa530c05f0fbe26ca52bc1531bc1292603a854b0a323fcc3134a2f827e43f2512c07d04a610a484e42cf859e49723f2c1490fc9286e172923a9407011c76149f9a752499a4fac5f1217d27c603982d904352766019805d0129273e03982e10435272e597910923c126ce02f9198935f017c14e49a582ae45fa4cdc2dd247924ce3908d2a916714a4885488f8292) (ReplayFast.packedGroup 6 0x1b2c6398a04953711fc6e94a979032265c0954a8788fa1c32504c47d0cee262a4cbc81b1569262e250881b21c91f661c78a391411194632892b703be09642c68624871746841c541ad8c0a12cc25b81350dce1b841a8878910321bac0d68ab507362a7c340898b0b4a169c56291fd0a0e1f64571883d0f960f047ce498b8c0a12dc54f86a5126e237c81d41ad8c0a12cc55a8605092e19dc56c84b70f6e06b4335849910320e6c22b8a9f1516235c83783c920ae299a4c3c4b914ed16ee3bd834c899b13343488ae2899b16942d04009801211943f7880c876b09b41358f871ee20aec7e6400993160ed42668819071e00242d285bb02ba4af44c38a3d140a278494f8a448013262c19e899707560ed437386e1223a133495e88010011293e109821f0c450026370846f0db2167c0b08a49097610fc0b084e70b3e09b400a801d004e09ac05e85550aae141c2fa8009036610d43f48f211e5e3cb476a8f29272e3c924c5c4b7067a265c1da86e70dc24474527815d1315293e92386e1003a009c0b0859f149e07dc0588518949f005400e81df0a0e02f24cbc3b502a2262e523898784da09ac3fc8440930b009c37590a50d1a4b2433a859b0bce184c2e7460f84da09bc1c789b90c1e28223d0c22511aa235c4648877061a44022d4c8d5208625d452e44ed88a60ad41368015003a009c13580230f4213b407f84490362262c3f787e30ff2293c17b80b90a3616a47988f2d1e3e3ccc76a87011b9248422d4c5a9074226144cb8185130d262e0138015036209ac7bb8f9f1e6a364c77044ed8f420ad41368015004e09ac09a84490362262c7bb8f8d1f3e3cd42d487e9007a0c4418985d11dc23f5c2be857f1f8a3ebc38188b709da3ab447182f50296413c7e88acb1e0d262e3d084490fde293c21e898a949f3e6c3d08027002a06c479187e90ba209ac7b182b5141b0f9c88b814e93a33d8c7cd8f9d1f2a3c8c380878b0bb20f9c88c814e931728344da838b149e26e452889d10986235c4ff89d5151621dc7a047a188924c2c54b85d1150e26d450482b504da005400e826b1f3e3e6c7b187e30ff21c047ce82f71f2e1e2c05c87a10a3625744c54a6d9ba22a6a506c49b093a28345288a6c95373b641898eda952f009c1d94a87804e1edc1d94a83862235c253ec68321a529ae23f8e591ca5297671f8f5d25f5283624f849b141906b6138826b035a1022528c26d04de12e45574a4f88f611f452749d1950e2a6c4e88a2713df11ec7f249c78d0220524cec63b15cd1fa64ce87e9138d26764ce89ef1505282655a89c1135526e653b89b794ce0e4c55a49b5888a37542598a2b1bae375425889b51496114425784b114da29ac4db81c71372220c7f649b9895e12c453683c9090222ec1f6817f030a4c244f249b5936a21dc6ea84af14fa11441c58877004e411c1d989b9150e27ec6c68ad0937321dc1138dd5093229444dc8e81150526e633b8a5d137228244f34a7d804e29f48238451152e36341d989e8936b37542578a9f1baa12644418451004e388c4dc89b5208e271c1d98a5c9bef1a0c6ed4dd9838e3d3a6ebc79b103e3754232880894bb0f24113848105f6415c464888310ea36342288e23136129466ea84af0966293c5038a5114ba278c6c688752086388c22889b49bab09bc138848b08ee015c3b49140981737c41898df695770054013821903612abe08f838295033f9c15f9006890f14cc76b434784de09c42438347181611da51cc77b092a0d1a4d7c5c3121d1eae00f8a390f3609b413587f50fe62a04220818d04da09ac3d58f2d1e563c7c7908e8f07921bdc2a189ae95030e2c00f879b14721fd43f98a81136227ec4ce863b1e552a06136826b08a62a0422089e0950310fc229826d04d61eac22083c9147528e61c5826d04d6279c54387f50fe61d644dc8453088228e23acc63b1d69174e11584b31ba9007e00f85d30eb2114c3f4ca8113711d663f4826b04da11043fe87591ee617647b5475984da1d647c482b91d511fa651c818d13c11d66136826b07ce176451c84410ffa3e0415c8ea28ba709b41358f211576291c22989d4803f09b44ce8f21133a3cc41358f1f1bae291c0fe838b0db209b400a844f087a1fa431d8fab0ba62a1c4fd8aaf153613e400f83e509361d6443b82f711ae0e3c25f47e9933a09ac78f8f2b0fd23ccc6ec83e5151537664ff8a9f082646926ebc26b157609b47904abb9e3e0ae47474a81831a26c24f7c18513e511068da84411f060ae47b649c18742299a20cc7cb083126863e5905887170e2c40e92ac933b061c0c489e68f4b1a1c0e48d6a87174b2432b86d9002a197c27c80270cc206dc40e801d04d602e41d98d9d0f4a2704540899d13de3c9476a8e8f1e3e036c044838a8f4b4b2433080270cae0ecc32f8015003a02e44d086e10c9e146436c84f9036e1e944dc89b1031a2aea3d2c7a503122aee55d8f270a463c9255dce931d2214843fe8e948f4b265c4f3808b0f4926869648657004e005433081b70cbe207400e826b138e2a0c55d92ad0172268404587f5229936960458e269b3b0054011873d01fd365640e929c9b270c442d44bc3905e489a4c6c48317851816138826f0452125c23b43bb887a0eea2d4ca4f136a06144f143bb826a0eec518840b087229541d18d930c090eee6ce81350816)) (q (ReplayFast.packedGroup 6 0xe5c1b045a9891e2b72270c6e11541133601c8d86815b16d47f980ad045e08b428980f1005612be27b8582881f16d478b43b5881e13341da84af09c220f46558cbb191e11f47df44e18cf2300a266c6790cee300c1148ff3196d12be33b9047196d11662e2864909c1111e3db8ddc8693125c837877b01fa36e492b8348881f19dc65b88190cf21edc98f8c02876b19dc1da8cb6881b06946dc43cf893e116a1dac679173619741da43cb9b5643221dacc030f6e125c0d290c906b317f418bc57f047d098686686a2849b12543bd92aa82df16a49af40e19c7e0d5c97d408f8dce1b8417b911d005a3f7404787f90769023e0b182f7005a3f74004808f1d4e055c76e81511e0603141358f710072111c03283cb095e382c1c7802309321194130827106b209344008fd906c60c5c36584c51192235c30e878d07c621dc4488893112a21444b080e10f5219ec11b817f02de10244c0883286c700e4206424d84d60934533408f805a3f741358f7102c60bdc223802308ca0d8c1e786cb01aa41ec0b182f7005a111c1358f711fba00241b182b906b212bc7058499011d0d8e1358f7100660bdc016844705723f741e5816300463c0c0a68edd018e058c17b8f03029a41ec1b884af115a00b47ee80091c160e3c0f8849906c629bc047c08f068e2322063c30d018e103647790e6811f0bdc0168447095e22b41c7849908ca118422c84c511ae21dc0478f0306c60dc453b408f84d63dc40168fdd02c6008c04783cf9dba056c7e0803305720f2c266880d1fa61fac7e68541249647746bd408f805a3f741358f710796035483d808e87971bf4380840f1fa50d66186835914620ebc525408f818a09ac7b88033057201940168fdd04c218744468893112a10344b088491f9a023c4c189ff104a394c3f583cb079e1ea47ec461d84fa09fc7e983e3081f20047ec440d8e4601944468895209e21248f791ed081e103428d852f1fb63d2c30e8fb6899b055c2bf8ea71f520ae445b44af82c600b47ee800903e20e3c24c846511aa12bc0f88163099a2954242907d13d91336016838f08ad12be2628ab4888f1b9c370826d223a3e1a1adc35b144e40f44ed435b84a2199c341823713f50d1e23e847f13c50bde26684af093211940f8802d02c61b9c370844714a21e241a382250d9611fc26188d70e5a0d6c17b8a3486b73e641368f79096e12641ad8e3d105e094c7a1840d153d1cb651c89b88d9707c455a4347868e27fa317c703116d111e26684af03e2058c365844705ee28f2224c9ed14fe00540138c7d13790bde136826b0ff21fbc3fd87e30892274417b930b1575111e01686cb0c5e09b47bc84af0932058c011845711aa25d42238a0b02461cb477d806522b9111e1c586cb005a115c46b887711aa25d482184cd0c5e12bc0b1826d04d61fbc3fd87e313a24c2c0bf8447207a2974539462f86a21b2c01686e70dc209b43c4862f176628aa365c1f10d9628e44db46cb895e07c4016816304da1b2c5078a6f147a12d40918a91070e1df46f681c708a626f2365c4af005a28e42768a46888f126413689e113ca276c25a812313d20e1c3be92fb1bda25fc0e388df1362130c223847b13cd133623284af099a174e2298a46899b4b9c1a3802d002a009c138826b03663cd43f087e8895f00b4136826b082611367c68f77056e3e7a0dcc015004e06e2209c26d04d61fe487441f1903e122c016826f04e207c470b847683e3058c95284af0ba600b400e8027145629dc54f8413052e291c22689d503e23762209c02d077309b47c6402d82c61b9c370826d04d620642098ab5254a29dc01684af0f122a7c2278a47052e3e1c4078f8b09963992016c413156a122c40c816304de09c423b84d3005a0ee452344139032058c37386e10db21bac20992ad15d5104e25e8996877736347298a8b089627520dcc1b90f550d1e83e81639356008e1c58163152e058c0118ab481ff0f246e64023868e008c07f883d138106b68368f8a81ff008c41e8a670046181424c8e7911aa410c1dd80ff20f61b9c37081ad0d960dc488e8a2b082613346498a9e882739e446a904314561aa44ba88d708fa00844c9822704da09ac2088413105e3dfc7b0830f0afa3e12365c8d512ea410c1368a5d145506b61dd80ff004618140b184ba81ff008c3028163026a12e407f8f9f1cba0f0207fc0230c0a06b44c34023804609740b1838b152e03fc4ff45bb84de09ac2dd40ff8d960d1c07f8663145503fe3658347026a058c3ec826f04d6035406d80ff140f11fc24f8683253e131409d8dce8d97058c55a40ff940e12542dd402393fe0054013827104d6008c07f84910f72102422581b281ff058c1a381350fb2265c55a8a8b15b211fc250818d1ba5008e0b181350fb2005401187b720de0f0407f8edb01b6299a1a3c38b068d0eb623e898a82c7058c30284b114ee174c0b18605026a12c45ea86e70dc21e241368a2b020e3be47818355099638f21a3c6e70dc21b643758aea82c7058c1a389b5075a04d400a802301fe122c25890731b0a35b440f802c868f12c41d4834682c70e2c37386e10db21bac57585d31456174c0b18a770dce1b843c4813517aa09b46fb810711063be4781887713fe0d5499b8e6f0e7a299a0b1c81f091641cc09a85d317aa005400e8d9d005a134c0b18d6505de) (q (ReplayFast.packedGroup 6 0x3f3c0348f9d014e3aac15c810d0066017c3848e13164e28fc0a28edf009e033427c802b0b9219d43488efd1f7231a4420888d012a27447e4918b0bde3ccc0a78fde821b14fc29240a780de05441798f0a813b01a47ce81531dbe013c0a6809d1d5601bc053851b0171029e03780691f3a053402782bb0e461bdc3a5893d18d204347dc409d82a63b7c0348f9d029a15fc7ea82bb0e461bdc0808e111c26017c01985411af6027449f893d128a0d44856904f1092247413f91ef012a0c6418783c90946233441788cb118a235c0539059097e3ee40de8203039601ec12d8fc90996151c30a8d3a82a704040348e1102a63aac02f8541028a05668b68a6082a70aec37b80691f3a01bc0a8804902a63ee40368d691fb60dd40ac856112aa3f2415d85a500d23e7405a82131de218943018fe10d761a7465c4159809201a405c8f9c82a701240348f9d02a201bc086c54b01730bbc05d40699c26054c7dc810d1d5602e47d682891f9e0adc78285971fb60d540348135029616dc76f406981723eb40868eab02a63ee415b8f050b2e3f6c0ac8fc31c260a247e780490a9601d441b80690a7a3f2215bc10d1d56054c7dc8e1301723eb41448fcf02b23f0c15b835315961e540a0889d1dbe22d42bf83a506263f520acc10d1d56054c7dc8e1301723eb41448fcf0e461bdc15b84cd128e3c1205cc0b90dde3f0a05cc1591e0a054c7dc889702b23c140868eab02a63ee415b87290c26383476f804302963b8c7e785570171184e0ac8f0502a63ee40868eab1c2614cc2988fcf1f9249243098594912f165c7ed46ef82b23c14266c15306c716347dc41598082054c7dc82b700ca0d8c76f8159028213347e1415986a6010415b88971f8610c47e788b702b222c4377415982a63ee40868eab0aae0c4c0ac48b782a63ee40868eab0aae01d439981012129225e1b18edf00ca054c7dc82b7099b162c7ed9175113642b474f857d1fa90d8e38182b705eb0c4409c80c506c504360a98fb900660bd47d68a351f9e1ccc26685390a6a3f247e188970b1a3d347828a4b027a043476f44cd85ea3eb4381803300be054c7dc82b7099a3b7c5258f050b1a3f0c0a488b6949704f45254a3585ea3eb4381803300be054c7dc853b1132481451a8fda85eb017c0a98fb9056e0bd47e78a5122ea2b2c7ed85971e092946019889b215a279e2118e9f0d7b3b7c2bf8fd485eb00cc02f82b705ea279c78283530d66210c42090ad209e3a7c14d8fd50d7a15fc8068ede93cf054c7dc858d0b2e3f0c4f38fda85eb1ff47e4853f05ea3f0a525c1531f720adc3818a4b1d3e29447ea4a5d8a721492528c57d116e3f0a525c05f111a2254827884922ea1acc7ed8535146b162c7e1410d80820d4c15b928b018a043444642f582a63ee42c68f05056e15ec76f82f513f7162c7ed42f58e52402a0a9c9fb05ea054c7558a0f8a5a14963fe8fc882a70bd44fd85251f5a147428f8fc31f92054c8ab4a0d8b223c12292c2f50a3627ec15b80490e1213e42e88a0f02a63f0c2928fc922d6462c7ef8a0d1e65283e4fd82f5141e3f0c29291571f91283e397806d056e0e3c13985790af63f5476f8a6d04fa00e48ce888d1e0a413c8ba85911fb50bd650782f51d55283e0198a351f86283c76f81431de528d60198a2782923bca507c57b140723947d649fb9f9e27ec7e7872f056e146c29785270a4214ac7558fc31f5a3f240a98a03009220dc211806f111a3c148278b2894073f3c76f89fb0a4215ec7d649fb8dee0adc89742f5856e0bd48ca8fce93db327c6b342f5856e4894782806f13da3b7c634814b11c62c947d682f51e1527b615b89231fb638347d685631fd600e474f81599faa0bd45c841538e5e0adc0ac81531dbe3c141888039233902e605c89ed00e20bd405d49ed856e0bd48ab8fc913d318943018cae81730bd4788406980ea384c144854b1f9e02e437b8899042601a47a649e7829226cc88888ee89d313a45e646019f920ad43a2851b1f5a18047dc856d02ba278c7c592631fb61c844f380451e66238447190eb0ec60d9c7a68f0506da2fe24f3cf151ea207f410c8f4d11ea175c79949e580e6011c6bf49e38e420ad415d8f75008e18dc0608f511faa3f7c7a685d50ec623d44788201211a3ccc0e983fd1dbe0cd479e46018a3615447e186011f161c8c15d8f750c6e03047ea887d1fbd180603a86f5056a498c7ed871d083e1d1c76f893f0c02423447082191e65276e177872126c2481c49e8f3321d622b43b18f4c93ab01dc03d860293a308141018f33002e3d324e7c5c70ce9270624b880c937b13e42f386748d5719d430a86ab0cc926e601a853923b526de023909093631cc49d144758dfa09f46db91be87070b1479d40e7896a0eac9a280e6868b3d0448b8e46854f2b2412f40e7896a0bf41c182a7092a0d14073822d1c710d1624a84b505fa11d48608344935711fc867499f88fe235446b904310ee1aa41008236932f1df4207461d872618721b0c4a306c1015e6058056930f11ec7df42358cf608d22edc03f0bb5260e29891d49303017c8cd45bb892a16ea477c05f17b522b6022899e8fd71a4c72447e98ad6273a3f0c2dd24a11f7e10892148fb3149c91b428187ce0a023d5c02118691e663858a028e5b120472b46cb9c821e62333c05f0fbd187624e8e0686c3) (ReplayFast.packedGroup 6 0x29c4124837f1f723f5439d8fdb152a09ec4ab851b2415019e38b805502020e3c0178fcf1c26037c755818f05a601cc538837f1f721cec0338fdb04f6146c8f5864111e63b7c4a98249152a3f5213dc2d3238e298c977418f81be3aac0178fcf1f160d4c565889b113a227c827884f12a623dc49e81671f721f647e185790af63f5476f8139018a2e620b3c02f1f9e3e2c15f87171c26292439c91151fb504461748c9681bf1c5c02a802f1f9e3ccc709813d0592037c0ff82051e9a3f240888f8b1596227c424924b232e3f0c28d852f137a16247dc411188420b44919807d055623ac7dc83510e3614bc26e40df8592037c28d81111f7215143f28fc28223037c28d82c925062104875805b23d5037e1649283108243ac5778f8b027a384c914806d1f7244c43ec8fd5010715e47e1406d9fe6290a017cf331c2601b478280831f3a059c7dc854905123aac018813d005e3e2c03482bd1eea015418c922900fe17447a681ff02da321c42182eb10be47dc6f3402f9c260a24755813d00b602040fd8319009e3dd476f82c306220314017811106a20b7c883402f818a00c442b8859109e42b442280df04f60614017416781063e740368f051e66059c7e1857b1dbe00dc0c78f8b0af63b7c06281390ab61c242bc8fd5173221344298951112a2a547ed91c5056a0b5413e8f74831f15ec76f80c50272156c384872f0af23f5418a8b99233a213415a8951238a2a547ed416780da3c1403380831f3a1c247998141031e0c3c0b3804909f217441518f8b00d23dd41768a590f322e4418383df0f7a3f547ef86c10d7e252c4af42a380920b820b3cf3301063e740368f0500ce05041878eab006214a47798f8b0ffa01b404185a502ce3aac7ce8f0502823ccc7098fc9040a0a8c57f8f75044201546b1430f89f6146c2b1855f1d563f240188ef3040a3e2c048884121d613fc173cf7d0c05063e03685a5031d0b8617080730e6a38b4143c43f0179096e86d8fda81071ff404141818a5228ba041c06d1e0a1c247998e131f92020c75582890092158c17989351f723f6c26b80670e4e02642bd818102ba3b7c7c580bb006e031413280711e9a180c0b68f368133384c14487090ac64932041cfc900da3ccc018820501060bc47828709013215ec2ad91c516363b7c7ed8fb90a5a43fa04ccf05010a3f0c09f853f012e2c6c7dc409780b6024442090eb2142436c7c591811fb5020e7998fc9040a00c40368f0500b602140418f4d00fe01f47dc8f8b0a5a0bc404b813f0131025e384857b0ab6471476f90ff1fb5020e7998fc9040a00c40368085037a088417880851f92025c7ba810d1f16020c15c87330a922e4c5a7853f1f850436782805b010a1cd40408b4f1f72180c09f852d2381025e00780851f923c146dd8edf026e025c04186250c061cd45818b4f02c1025e6dd92f90e662d3c2c2406d9e6601b4007807700de01ec03c8f4d1d563ee47c581ff02da00c412d8f75012e3e741738ff51bce04347e489d50a5a0dd487d911a821b003c1738de707be3fd418392f91faa157c19c922913623f7c2e88fdb0df2064c8d6894b10c1025e01882bd050a1492036c0971eea0bac04b8f7500aa04347e4855f245217bc7ef830f1f3a179c70992171f160c647dc806d1fea379c18384cb1fb611d42668fc30af6295c76f8eab02860a1a266cf8b1f3a11d47ed83071c261ab42664475857a11d2266c06d12460a1c2d381048997157c38491c488eb48f4755430f8ba20b9c97c89b11fea379c7ea8fdb060e0f7c37c875d0ede459c4a6410d9c26025c7ba83191f72485c7c580551e6604347558031040a14b41878f9d05ce3fd46f3917d06eb017c7098091026a41546d743198a923bf47f99228861f025c7ba810d1d56384c90b8f8b057a3ccc102803100be14b48c3410d80aa0bb42b180bd08961e6204bcf33021a3e2c8548f9d012e3f0c2bd858d0ab63b7c7dc87fd1f920c3c75582e10092295a187c143040a01846c081698fe63f7a04bc5251e6604347c5809721523e740b482a31d560b8402480ba85470b0c0a4853f05be2c9a0b4cf3321523e7401e851b0ac615247558fb9058605244c88fdb05be1e3a04bd0a905463f247ce80971d560b840919136812f04d42d2803d010a0b0c29f820502d2025c2bf88431faa42b474f42a3826a16947ce82a31d5605a4161804f0afe07ec7ea8fb90dfa0c4c459410d80d23e740538eab05720c3c7dc85490b2e16347ed8fc3021a053476f84751faa0bc46e0430f80d23e740538eab007a0c3c50782b9235d0c3e1028524856f1cbc0348f9d014e3aac15c810d0a5249b212dc0691f3a029c75582b900661c24007807700f63d347dc82851f92157c8c5833909f23ccc7ef85d103fe05b4786410d80d23e7404e8fcf05e204320a9cc691f7104360348f9d013a3f3c0538eab057200cc02f810d02a615242af8fb91f920a147a6825b1e66014c0b882b70bfe45e488d8503081623e40fe909d1096094c34991e10c3e3b7c2e2892b0ee206ca15bc0691f3a02747e780a71d560ae401981530a923ee42af8fc9050a3d34086825b1e6605c402f8e13056e21048f080951dbe07f44e8892b226a07dc25b9072856f01a47ce809d1f9e029c75581530a923ee40868c6884b701a47ce809d1f9e029c75582b91f92017c8f34153813a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9940498f75005e3f3c15d82d505c23aac37b8f3305ea3f7c4b1814e85eb00bc7e782bb1e6600f404187130bde13e42bd85471f863ee4175c09d03023c12170cf33007a020c0338f9d009215848b582ef220a087c90480bd134a29047ef8f051e9a016476f814f018a43ca16ac0931eea020c0338f9d005e3f3c16a8eab00920bbc06f42d5805e3f3c02f852f0a823ee47e182538af23f54129831b02cd094e0178fcf05763ccc01e8295123a2234827829b0b16163441040938106019c7ce802f1f9e384c02a82e30126146c91485e701be3aac29785411f7248847e140df8a36087c05e922f00ea3f0c2938fb8812701540338f9d05c64be438b828f010600bc7e7809305823aac2b0896522fd024e0338f9d00aa1c5c171828f1c260a446d78d911dbe48ac7ef8083005e3f3c79980931d56158465840938de6017c01b874d053a24f44a2840b209e212414d8095012647b41a881fd03fe04d47828f4d04a63982041c0671f3a00bc7e78f331c263f240418eab0a86037c7dc811305aa3dd402a922b059e3f7c7c586f3058247ca16ac02f1f9e019c7ce80df1f72044c7e480831d56150c79986f7058e0b548f98f8a85ab00bc7e780831d560b1c37b80671f3a037c7dc81131e663f241028543006247d416b8f4d04422e4c883805d0a8a0db4151c13f2445044e391871d1f163f6c040811185ae462206fc02f1f9e1c847998fc901063aac10285430062019c7ce8e1301be3dd402a922b1fbe1bcc2ec896f1eaa0b047a68f8b00fa35fa06fc20508e5020e7e480831eea037c7dc802f1f9e1c8408886f700ce3e741778113005e3f3c390804900ce3e743b18f4d1ff23d442ae815103273f0c0c7c7d91e09037e0338f9d05de3f240418f751e6600bc7e780671f3a0124088854b01be01d405d81571dbe054478280c5017a1bdc01e82631ff23d340b68063031e0aec7c592631c3e290c2738a4e831f290421f8829237624fc9358f8a822301240338f9d005e3f3c28d852b0a7a3ee47e180df80ea057405c40839f92019c7ce802f1f9e020c295853d1f72286c7e1408380ce3e7406f8fb91436020a06fc0671f3a18dc7ea871705ca01241478307005e3f3c39086f10e8e24fc4a486be8107019c7ce86370e2e0b946c8858480cf00bc7e780df1eea020c0888fb90e42063c2ff80671f9214ac15184fc80cf063c2ff81111f72019c782808300de037c7ba871700aa00bc7e7856122d643dc326827b1fbe02f437982d505a63f0c7c585271ace45dc88d418f82223ee404180df1eea01540338f05005e3f3c0c7856105aa3f0c293819285ab0ba452b4193805e3f3c06f8f7500aa020c0338f0500de063c2b0827b22d63f7c37981111f721c840c9874a84f70ad491e419381be3dd438b8083031e43dc2e8856100ce3c1403780551e6624fc49e885f04f60a4405e80bb24120f7c0fe814b1e9a3b7c0b68037032509ee04180df1eea044413d8fb8854723dc4a28ee701823f7a0c7c02f1f9e020c0c7855d1f8604447dc8fc90a561c840338f0501be3dd438b805505d203041478fdf060e1bcc3a3893d21d62cfc7a68f51042604d44b98f8b057e40041a88bf921423e2a13dc2d318d23e2a0c7c0df1eea48a492780df1eea48a42e881111f7200bc7e78fc90a56019c782808300de1c5c02a85eb1fbe1bcc1748ff9052202f47a683df03fa1b1a088c08301be3dd438b805504d6019c782802f1f9e384c2cb862714923f6c3a08f8b057e0d542ca85c9154a0442041c0df1eea019c782802f1f9e3ccc7098eab0062020c0c78fb904f6146c2a192291f92179c2ca427b8b1a3aac7c5805f1f9e0b247e18149012621048278381112d063e75580831f1600bc7e78f33006214bc0c78a271f85063e0178fcf1e6600c42bc8fd52262050c0b341418af23f52041c02f1f9e3ccc01880831faa05047dc91310292050c7e181678af63b7a0a0c02f1f9e059c7ed871d01063f5437882c901be3dd40338f051e66063c2c6874b1f862514424814082cf037c7ba806702ce3c12041c0df1eea019c78280831fb6059e168878e810700bc7e782c9010621244a2857924ca3f0a041c02f1f9e037c7ba8f330106050616480310a8205244c88c871f7248cc7a640df80ce3c140178fcf1e6600f40a0827b1faa037c49f90ad084615fc76f40df9d563f3c16280df02ce3ee206fceab1f9e0b140c7859701bd09ee75580691f163f3c162803d1d3e22548568849127e059c7dc818f1a562bcc38e8f4d1fb6108493b418f8a8216347e141678a5e24ca0a0cfcf058a0504856893f031e059c13d8fb882cf3f547e7859702cd063e0348f8b058a1bdc709870f0af23f0c6b38fb90e8229220a0c2c513cd037e7ed871d1a55019e0338f7500d23e2c0178fcf1e6600f406f835106ae3f6c0a08fd5221a3aac09e818e84f71bdc3908748831f00bc7e780671eea0b14799803d1d3e225442480691f161acc6438b3b0a863d347dc8af51f9105060338f75005e3f3c16286f70afe0bd476f40df858a1e5476f857f01be3f547dc8e9f0626224485688b5127e0e940a08fc30b16059e71d8fda81bf1c8416286f70afe3f549a68e9e80cf00bc7e78f3300ce000401b80311dbe3aac06f8f8b06a62b2c44e889f209e254c47b893d02ce3ee43ec857b1f85037e38b805502020e3c70982d300e6) (ReplayFast.packedGroup 6 0x3f3c02a8fb903f63e2c0348f9d05e22c6a02ac033005e00e47e7918b1f9202142968055056a0b0c15c8f9d1f1642a439a8f7d1e0a2d3c7a6813f0406043404b4055805e00e47e7918b1f9214b403084fb006601547a68603040646f202ac0551f1600e47be8fce80ab00bc01c8fcf23163f2429680330e12014c70982850e5e3d3402a8fc30af6156c2bc8edf09f23f5489f86fd04fa0c6c6bc888d0156442c0fe904f081604d409b8b1f1e0a0d4412a8e6080ab00cc01780391f9e462c7e482850e5e3d340c08f0500ee0ada01cc0671f1601ec7e1803900b23dd201cc0671f1600e47dc8721058e00cc0c08f0500f201544478f9c80f7006c28d802f0ab215ec2bc8fc91dbe3f5403d8f75058e35e40fe807c80f7019c02c8f8a80cf006c28d802f0e460b040338843108242b487584ef00f615642a2857b0af23f247dc8edf1faa1d8c13e8f4d0fbe3dd203dc01b09e2019c42289050a3600bc7e1807b1eea479417192191f3901ee0338849128a0b04391801b0a3634aa033c05f0582006c28d8085005e019c7ba8033136602540fe807b0ab23f2403ec2031e9a05c402984ef0af625b486b407b9f86027409f40678582006c28d802f0e2e47941fe82e31f3a260476f84ef0af6360c7e181fd250100e6040803880b300bc38b82d123c9015601780531c2601541638d7f1ee9015602a81111fb5015601c8fb90e42021400d851b0e8a00bc0298e1300aa3f242b982d71afe3dd42bd8edf00b23d34101876321f6276202cc26d005e014c0b88b0b08420aac1a8812524823c1202ac061003615647e18d690eee1bc435e40398036146c70985451f8600e47ed871d00aa3e741678f75058e00cc69589451092492c782836d05ae441a02ac01b0a8a3f0c01c85471f921d0428d838f05921f94136802f00a6080c7a681711616108401582b3213e049499e403980720ad416491891f3900e600d85451f86151c7e487410a3600bc0888f9d0fca080c7a68b0b0842164c15992772091006e02a802f20a63f7c379801b1eea09ac91480310ba217c417182e905a23f247ce8eab1f16150c02f926b113224f44a189451fb6413c8538849159626047828edf0b2e005c4e886030c85006e02a802f20a63f7c3798053003600e402c8f8b05ae0b747ce8eab0066019c2f892cd1faa3a7c1898891215a252c49f876f0d8a1d2a033c01b05ba3aac01982d71f3a00e40178e131f92019c7a6805d040635d43d386bc80cf09b402981711616084403e842103ee00ac349913f00a6357486b40598072006c02a802f20a63f7c3798e110e4601a47ce82ef1d5600cc02f80591f9249ac14e893f127a2514856904f1092247413f829b012a0f8c1f284a305f6080c4a04059803601a47ce82ef1d56017c391803900aa00bc0298e13043a17c49668fd500b2019c2bd817502e23b7c3558f4d04fa35e47dc81c3111900e600d802f1c2600e47c580691f3a0bbc75585430a5e15047e48fb91f8608742f8806702ea1aaa01cce1305ba3aac2a1852f1f923ee470f921f1485006e00d8f8b00723aac017805300f6020c2f884f90ff639ca041c055005e014c7e480831e9a422c585925900fa108436990bb09f21a4c2f691d680f707f4239843f23763ee200dc0391d5600cc02a802f20a63f7c379805f003607f410e8fc90a86458c935401b80d23e7401c8eab00be00cc02a802f20a63f7c379874500363f242a1926b053a24fc20587ff215a134477a827e8037006c01c8eab005e014c70985f109f21b4c03d852f1f72185428c407b805e014c2f892cd1faa00e4755805f0e4601547098b9300b2019c2bd81751dbe1aac13e8fb9111a070c0b88f4c80b33aac02f87230066015401790531fbe1bcc7e1809d0545006e01c8eab00aa00bc029801b00b23ee403d807f1e9a020c7e485f113ea019c0d983fb1f8604fc83e90928107150c1018b9280cf014c2f889f503660fec2bd824280b3006c02f87230066015401790531fbe1bcc2978b9300b23f0c0338f0500ee3d3410181c31f9222348f189f480cf01a47ce8067164e04dc0b34067826a056c8858edf0636050202cc72300660baa01cc26300aa00bc02987e11ff2472c10c8f8b1e9a01640378075017e01a47828fb91f3a135c91781571f863b7c29387d9018a00e45c988f10382461202ac02f056a00c47ba82c705763aac027c7e11f1500c638b91e4805f019c7ce802f1f9e00c401ec72102263ee2018c08300ce3e740178fcf1e66384c01e8f8b05ae037c755804f00623dd402a871706660b3c6bf8d91051e3ee403c807d1dbe0ca42978f051e9a0dbc09b81ff04b5013e0338f9d007a3e2c16b808301be3aac0178fcf058e013a06fc0490ac2087c848404f8106013c049c7f51fbd013e0338f9d007a3e2c16b8083005e3f3c799814f111a219402780931d56012406f40938a360b5c2978fb923ea46ec52191a91e99013e799814f215a24fc0178d2b1f9d00f60178fcf1e6609940498f7505760b541708eab00be00f40278edf02a63f7c0a7888d112a21248f091ed1f863c14634836282a71fd4041403d84ca024c7ba802f1f9e0aec16a82e11d56017c799803d0106019c70882f51dbe054c7ef87130bde13e42a385591f723f0c3bb81810cce47820a9c05f005e3f3c15d8f33029e223444a884923c23f0c129815285eb)) (q (ReplayFast.packedGroup 6 0x3eb49018f7500d23e7417887f31fbe00bc58b8fd511da1fe442589b3004604d419d872a805f01a47ce82b900363eb4381862b00be00d47098fdf0baa2c5c4dc841d11c623b40fe8203060e0c6c827884b06d63d3476f89b304fe05c4025813507be06c40db83bf047a0d441b983690bea0a6423b85c7081649ea002c01b1f5a00147ea86fb00aa00bc7ce40558a4a001c7c5805f00363eb415e806913f23dd49018f32805f3f6c0028fd50eba006c7d686fb000e3e2c394852500be00d413284d51c2200bc9018f7505721fcc7ef85d5162e26e420e88e311da080c827893906d60a6c8f7878d04fe0d7482b88c320b100be0038f8b0a4a006c7d680051faa1bec799926711c643ac02f89f905723dd46dd8edf006a0814476884b012204dc782814500aa3f0a002c5250c56001c7c5805f00363eb401a802f056a0ae415e8f751f3a480c12491c3066e3ccc76f83df07fe175c1028fdf0bfa25ac47488ed10c6212c002809101b604d45d28443078900be7ed8525000e3e2c02f801b1f5a00bc7ba92031e6627e48f486ff10823f7c82783ff11de470c7ce402f800e3e2c7ed87290a4a017c00d8fad006a384c03487031f3a27e41788f33005e3f0c2be8edf1abe3c142c6832d02aa3ee41428f4d042201641838feb21cd016603b83bf078a0d441b884cf053611dc44f817711ee463a017c0071f16017c00d8fad00d23e741788729006a272c8b78edf1e0a0cf40a6802f274e0efa02ac58d21423ee2027cf8b1fb620848c6402f80362c947d6400785be01647ba8055000e3aac0178f331efa013c3fe87f31e9a23a47e48fdf02da218c215405980b2001c7558e1300ba3e740a1813d1dbe3c1402680791ecd017602c80071d5642a46dd8f05026e3b7a02cc055000e3aac00d8fad005e3ccc01f80591e0a016c02e88ed10962974048405980b201540038eab00363eb40178f33007e16347dc852300c20244421908d00bb001c0278eaa80b3001c7e180591f863aac0a4813f21523e7202cc0071d563df47a6805d00363eb429a8055005e3ccc01f8091108642344b5816880ab001c755802f1e6607fc7be8f4c800f006c7d6802f1e6600fc39a8e131fee01cc7168f7524d20d4402a8edf000e3c1406280591f8604ec0338f9d24c63f6c03780e306363f5416d851b0aae16647dc406f8e06214c428894f11ce46fc5978fd50a360b6a033cf051dbe3f0c00d8fad071e0c446da816510a2239c59791570a623f2202cc01b1f5a00fc2b492451faa0c6c0338f9d1b6a01644298fb9129e162c8e68fda80cf15a421f922e80b30c6c00d8fad007e043c6da851f10a63f2444a87f105023f7a003c0551dbe006c7d68e131fee3dd4381807324d21cd4716802f1e6642a43c78f9d1fb6001c7e185690b1a49147dc8fd51912473428f894f1f9242bc3f885db1fbd001e188801b1f5a051c0038fb92492155c8e487190246016410f8fc880b314c491c405580363eb47098ff71eea1c0c03992690e6a38b425a840b005e3ccc021806700b242a43c7837702960e14788925b016e3ee428d856b03ae3f247a6806b00a9019e2b493a080b33c1402180730e6a38b47e18f7d00b23ee42ab828680b33d34031801b1f5a384c7fb8f750e061cd4716840b00e600bc79984fb0a3a01547e4856b1335015630189768073498c7ed402f8e6a09b400d8e13007217fc02a802f1d561fa40398e2d008a49247e49269096a180c0b8820f115a2bdc213802b022a4124180866f08ee034c11e80e5080a435a017c059005e015601c80550aca153c1738fc880ab149401c85ff14860b9a01cc03900aa3aac2b487e080ab006c7d68f7d1e9a013c47490a70ffa1fcc7e48fdf0a72080c2ea8642809f006c7d687fd0fe63f2458b8fde8073006c7d692031eea01047be8f4d00723aac3f487e11f92146c2ab8fb900d613fc478908d21ea05a201cd2031eea00be7e1801b1f5a14d40208f7d1e9a1fe43fe8fe10fe63f2434e8fdf0406420a00dc02f00723aac00d8fcf0ac6013c017801b1f9e00e4755856300aa019c7ce80a7013208649174067805e006c7e7806900b1015600d8fcf00723aac018c2f305da3e740348f74803700e4755801b0aba3f0c02a8fb900ce00c47ba807111ee251491f8f9d00de3d647c5406f803601c447b894500623dd437b851b057649aa033c0311eea01547dc80391d56006c2ae8fc300e223dc4a2923f1f3a019c017805300de054410c80b680e3019c0188f7500723aac00d855d1f8615847e4851b00aa3ee4390802f0ec61f647a68f05115a05440a5807080cf00c47ba80391d56006c2ae8fc30ac23f2428d80551f721c840178067127a43ac3b187d91e9a3c1404e8f8b04da0b6400b80719f3a0e0c76f4067856a00c47ba86f70036146c02a91431f7100c600d80391d5600bc0188fdf0be60abc2039257107a02d40da40318036146c02a8fb90e4200e475585611f9200c47a6876311ee251477340318e2e00e4755801b0a3601547dc8721005e014c709817100e2083c85b80c300623e2c16980b7051e0a44201813505fe0fd423b8429144a36a47828351235500c601c8eab003600bc0b8820f00ce3f7c37980710a3601547dc83d1056a00c2033c5f31071015601c8eab1c260a242a5801b1f9d00e601780391f9e015402cd2031ee9015601780530072) (q (ReplayFast.packedGroup 6 0x2c7ea802f1f16001c15a80051f9e006c7d6807300323dd41628f9d0c0215542b3821f1f723f0c4ac8edf165e19144718f0521d60db48f58bf900d63d3200cc00b1faa00bc7c5807300323f6c15a8e130c6e092438880471ffa3e7476f829106fe0d0419787411f72123420d86411b520df4782402f800a3f3c16082bb057e3aac7ba86371f3900660028fcf00323e740178f8b05820aec75586371ee900be00c8f9d056a00147e78e130022498c7ba82c71d55006615a80051f9e384c16482bf058a3aac7c58f75008e0d04158400b856a00147e7801b1f5a002c7ce82c9057e0b147558f8b1eea006476f810f19123c143c78fda803303047ef8073000e00147e7801b1f5a384c19f82b11fb61c7400c8fb90aaa00c200cc0051f9e1c74003801b1f5a00647e1856719323f240fe82130baa23d47a64019800a3f3c38e801b09d23eb2005c2b5000e006c7d680051f9e1bd40058f8b05820aec7558f750c02011c060821f0aaa159c4aa8fdf1f723f0c78287d90c8a23c476f908d066a452c2ed83fd1e65002e003801b1f5a00147e786f5001600bc7ba82c71d561804039821f12b2159c76f841f1f85002e15a801b1f5a00147e786f51c26002c8c48fdb0e3a35fc0268edf0b56074a005c2b500363eb47098019001e01e40408f051f720ccc02c833506523b7c1b7800b03a50166199828b051e0fcc36986d506ca0ab4182841a800f006c7d680051f9e1bd40038eab006a01641648f9d005e013c3a340118e220cdc97c828d0022003c1fc83f312e20d9436d830508360aaa02cc0051f9e1d3c00d8fad000e3aac01a80051f9e013e49f908d054900f62c68f04805f001401e8fce800f01740038f8b00e6016410d8f33009e00bc7dc80051f9e006c7d69361127e42344b5809280bb001c7c582dd1f92013c0028fcf005e3ee4390801b1f5a27a48cf92071e65013e0178fb9000e3e2c0028fcf00363eb415a805d1eea0b147ce86e91dbe019c7e4821f220a48bc0274067800e3e2c0028fcf00ba3dd43f08f33058a3e749318fdb005e3ee4390801b1f5a238447190eb0ec60d9c7a68f05042620aa02ec2b5005e001c7c580730036011c13d8fc901823fe43f086030bfa3eac3128d4a809f3c143228fc2805f001c7c58073000a3f3c0178f9d009e0174030c2c504f6011c7ba405d800e3e2c02c91bb220e01747ba8047238e26dc09180e708660a2a02ec04f000e3e2c039802f1f3a017476f80431335017600d8e0d1f59013e0278059800e0b747c54055800a1d3c7e7404f805e3e747e4804b000e3e2c52185ff1c3e01cc136801b1f5a00147e786f51c2646ec883840b096a02f405d81e30e3210cc0918f4d0c463c1403185cd12ee00ac7998a691c11012e0028fcf00363eb40218045008e3b7c7998f750bae2a0a017c0071f16290c2ff87411c3e01cc136801b1f5a00147e786f505b21ba41a791bb220e3c142058e0900463f240178f33241e3d340318976805f01148cf802b02ea188a011c2d9220e0d443a0834f1e0a290c4f886191e663d340b680630dd23b7c062801b1f5a00ec26a8e1313ca45fc7ba813504c620b2003c0051f9e006c7d68723000e3dd40238023056a0afc7ce80c10c6e3f7c7ea802f1f7201d405e821f006321f47e4402f80363eb40038f75000a3f3c01182bf1f3a18dc7ea802f1dbe074c47190eb056a011c7fc8f4d0e461d8c7e4917f220a05740c9402f800e3dd40028fcf00460afc7ce82b500363eb401789a502ae3ee44f18fc88047001c7ba80231faa18dc7ce80311f72012c9128f048097008c7ea80051f9e006c7d686f5000e3dd431b8f9d00623ee48d98fdb009616447e1404b800a3f3c00d8fad0dea27b2018c0071eea008c7ea86371f3a012c0188f048097006c7d680051f9e1bd421880651f8622644fd4031800e3dd40118fd50c6e3e740028fcf0e46006c7d686f50b2e3f6c44c80011dad008e0038f75000a3f3c391801b1f5a1bd43a5893f211a074c76f80231f720ba4017c0051f9e006c7d690810686055c0a58fc31f3a10c4782402380363eb40028a191f9d001e0028fcf0576001c49f8022800f001c7dc807500d23e7400d8fad000a3f3c15d908d005e24f482780311f860a7c76f804302ae02e2018c2950b1616347828065009d00be0028fcf0047006c5e98fac800f006c501400580363eb40038f8b000a3aac011802f00623dd40348f9d00963ccc10c8055239602fc03a81571f723b7c850917b165d01560038f8b00623dd40028eab005e006c7d6855711ca3ee2025c02f00623dd400d8fad0ffa3f2427588e912c2175c3f98fdf07ce1b02005c00b1fb500c60028eab004600c47dc802f000e3e2c00d8fad2406030479992311fbd00c63858733149900be011801b1f5a146c3fe8fc90a3e3ee4399802f24de3dd2017c023000a3aac00d8fad0ffa3f2428f8fb90a623f0c1a18edf0a361ccc9228fd5000e3e2c034831b1f3a05748c18f110e0e01147ef8fab1e660f9c3574023800a3aac00380311f15001600d8fad14ba001c7c5805f00363eb401a8525000a008c7998205005e3dd402582bd1f3a1fcc6dd8fdf1dbe1fe437f896b0c8e3f84476869d10963f0c04881371419012e00d8fad000e3e2c29280231e66081402f89b902d100be02f8703057227e2011c0050e6214940038f8b0036) (ReplayFast.packedGroup 6 0x4b2432b80610181038e964862b0c9e02ac57240c195b6030431e89d6810b021430540c181822802070c9210bbd03064eb80c115b5037e3b4879b138102ae34380ab03763b4a063c19700ad031626d84d90d0a23f44c740c388fe47c45aa40c189aa136c33d818724e6394a05ec0851226183205dc4db09ae1f2c30840b3844e136c26c866d1116093a050c0b3014102e63b48da6816f235c9af40b595b6069450040ad81620582055c4db09ae072430640a781120832051c5e30cd2179204ecad51501026625082fb08fa2f0a04bc2a102dd0256821897501c1024e24b87bf1c3208a433a89cf008e0c0c2e4802b007e3e4c2d18515003d02463db83591381023e1148ff2810b136426d88fa81071edc2fa85810b8e1dd40154081921a267203ec4891bc501ee5608d1480f311ac23840738cc21ada008c01100e62de40c68bd080e706140c48c408023308c5dc81871a25000e001801080e3000c4fb406f80060a9a035c0030159005e001801680d3000c6ff40678006028a032c0030ec1018600186b080bf000c078405d800616a202dc0030f6501660018ac880af000c561405580062afa027c0031571012e001872a808f000c556404180062aa201fc003154900f6001812c8073000c0924035800628ca019c0030fa900c6001819a805b000c53d402b80061bb200fc02b0007000c0168413003d00b600f800304da09ac016844c804f11ec4c5401f8072000c00f8027148e000c0168a3909d9009e2e9826b000628e452a805705ee41cc248860f0891007e51c89b4803b434c822903a80131edc7764003805a000c004838f04da09bc13581f10d721cf401c801d147a29141de8a3113c20d1c33c825d1eee128450284c511aa1e848218975071a104425a8a3a803b000c0b186e70dc209b41d78f8d003e3c1c00e87891fb9007e00181630b6a3f1470a826b1eee09b47c68135071e04040a8814d1d5a3b8402f82f11fa215040ac401d86be29da00ac0f50d2a04845cb400383e2058c2da8031001204d437386e104da007400f814d002a447484a851b011e009c0018e9b1d0e1ca4032835f084a0a6a001c51b04da09ac0018f611df200cc02d8ee48007146c01a8ef722de000c6be40358a3600d2013c26d04d63da47508eff1efe26cc032872906be457a00ac163003e03d40a685b50062002409a838f0dce1b8400e801520e611e42488803007a035401386eb1152369c2e786750d1a06e455389f30942131446b8ad10cf243e201ed0950f120ebc52340158db209b400a826b08d237cc6f88e011aca00f43178dfb0afe432427c403d8a3609b41358df31be238046b28035a41a26ca00fcab502c616d437386e1007e0ebc01a911d003e168434a843d0975007e37086e7006a447424c846f007e058c4528801100616d42c1803d00620e3c00e82710202048483d8985068e131446a88d7208621dc1ad817f201e007c86a8ff30a32166c33787fb0bf1007e36c8015004e1bac27c8e350b9e19d433e8251003e287201ac163007e0ebc4528801100616d42c1803d006200243029073068e08ac6b28035003a240c1118163026a0e3c36c826d002a09ac2628d851c1e37cc6f888d50e02031c46483e30f1a09fc449889512c221243d489b30ba2146c27c403f82c600f42da8031270900f607b85ba807716d407a858480630bbc5238009856a00c401c84d100121f8c000838f156a115c46a88d711ba410c43b890d07161b9c37086d90dd628ac57589ff0d520eec81e8e310c0e2b640bf8b8d15c500e698581628013058c12e884700120ef2018c2b502c61b8436c803902ba055c018875b0ac6160a018c03104d63dda01cc26b04da39b2018c031077100d624e849f141500c615d8fd0805f05fc2fc40238d061c3200dc65f21b900662e2864b0d2214448eb4011903e122c395400b903a2012003c16d00c62092002c063018a20b2000c01b1f5a00147e780010a361484299853b0a6e3ee47e18eab1f92001c0058f9d0046286c0d6400b800e00147e7801b1f5a000429d8eab0a423ee403a85371f92146c0304007800a3f3c00d8fad000214ec75585331f8614847dc858b1fb601d429b8fc90a361bd410f87f70fda3e7476f92931eea40341888891116a4d2c01e4001800a006c0008fad1d5600d47e7804f00160152000c0051f9e00647c5872300223e74005800700363eb437a874b239e24fc49e8f05211a31a47dc85511f8643840008899112d00660088f9d0016001c0028fcf00363eb4709807300321c6c3908fb90aa215547e18fc9009600bc7ea87c11eea0b4c1bf87151fbe08544c1402f800a3f3c00380190e423ee42a88fc30aaa3f2438e8fdb0016006c7d6874f127e423414f8edf005e3dd402090f51fbe1eb430b402f85a6092200cc0190016006c7d680051f9e1bd401d8edf00823dd416982491faa1d2c49e90eb127e423401f8f3324ae3f7c00384e50baa47ec7e4875d0aaa159c7ed8fb91f861e3c0c740118016006c7d680051f9e1bd40088fc3005e121c6b0803f00823b7c7998f75066a0b941fe8f3c805f00147e787230e3a00e47c540118016001c0028fcf003600447d640198016006c7d680051f9e1bd476b40118ace05742a88fc913b63ee2005c00b1faa004400c8eaa802300bc7c582b5000a3f3c70982c9058e3e740088f748033)))) (q (q (ReplayFast.packedGroup 6 0x4e609c814720e9064e1cf8462831f071c4404073903a01ca075c0eb018d02f62488769100202f20c0c0bb00d105ce3e18491035e00f403441438d1e12cc36f821725f9044e984819720f64d0401280ed00a903c62568227208625d420888c8818b0bf41a483a70e3d02f62048273207102ce06a83d280eb172c015400f8166114405990470226136c26c8075001e4cfc4bc8681018a02f433c892f0d4a169411286991392050c31c80e11385031605e80b3094e10e44dd40bd80ea003c33c84db09b2044c11286810d3218ec0b9887f16aa02cc06284a701e202f454240f1a08e02ca062c075001e19e426d84d90226089434086990c7e18ec05980c509b6136403a800f02261a0433c82250d3202cc0789047028503c600780750cf2044c26d84d9267e24bc34086a50b4a03c2087c7bd1dd903168238abc816703140598a2d00ea003c33c81130d0211fc08740b380ea1a04089800f0cf2136c26c933f125e1a942d282250d32220c4bc8a1125f602cc71f877d155605de0808f16818b031420a8ab700ea1a04089800f0cf2136c26c933f125e1a940b9887f11ae0602062c17700ea1a04089800f0cf2136c26c933f125e1a940b9887f11ae03140c0c47f0942428c26281471359031603a86810226003c33c84db09b24cfc49786a50b4a08944bc8a931332129c06285a715560384551417780ea1a04089800f0cf2136c26c933f125e1a942d289790d2a04844238499102a1df42d04113822621fc0b9c00f00ea19e411284db09b21a0433641138226411c56d800f1b1a20643b28a8c8227044c03a416f87b239d20b4c7d30f9e00aa0b3c0d50ed222920b1c695024216d42d0415b82fe2e320acc5c520f103ce40f80f281cb1934072414b8a0e16c471941458b7a08a434888a915be19d408c811d0b9a007a00dc693045216c4454867515be173401e400f8036003c576413d8b62369a07fd06701fd003e500800f029604f44eb863b15b5050e0a1863b0289050e4e48635159904f6007814b027a050c3168ae482871a0456681590d3a1a6c05980ab028505665668633157a135c984907b032e03ec2d8850b1f6104f6984907b032e04f40abc51301f504f6984819702ae04f40a98e44827b41ec26a84d70fb604f44e04157a5c6135426b907b027b15fc7d04137892e04dc997813d047d054e0f0907b01f703b407d801e829b1c1c38289c08297003c0a5814c829f13bc3df85b10106142489d414da5ba275a0a5c635011e2b920a4c4ef0b7a160a0a2c62d139902ce26d84d9044e23f425680b28287288c3168a1e819b03341108d9f0086007a087c4db09b2089c47d80b681e325e4070c8150efa38d205ac6930b8a42f2007c00f15ca02d403a8a0101e2005c51682291fe6089c34089d715b6494c0708189151903c603a86811402125c087817f156e206c078907d04523fcc4d18d97028504de0299053259a2702087d309140102d609b8ab7016a01d4340810f140102d650080750d0202d473480f0816b280405a93088287297c23e8144826f01d440d86811402003c0a1930910361a040bf81a3034a03c4542847b107a297c09b81458942206c34083a1098a235446e8975121a2054353877d0b4a169c71a8abc81e3135426d80f08287135426d930925ba05fc0788acc828309649849341032e00f209fc79b23bd04f62bf89c0826f4c2c4d1412d8ef641c200bc69310b612cc83d9309002e432a092c5cd03ce0674916411582fe408a071cff300d608bc1168dfb023a038a086c12300d5003e500930b001d009625c803904ad003e007801b004a2064086867f021e044e40d8ab6821f206497184d508024c2483d817f0afe37e456d80e189aa136c26c867701c103c633b85df121224bc35140258036009457640aba61241ec9a080aa804b03c433f84d509b62b6c33b80250d4503c696e800e815703b4063400f93ae02ac0e4800f13ba072c4f584b71bbd003e055800f0392072c0de80f1143e043c54c40f1839203c4516410f896e3c3a078c1cb045206f470c87ab096e1a5412b80bb817619d2067c79b20dd02f62178a98815302a4259848904524b8c0678bd9065a0efc23b8173007102ae0558a0109ae136c33f860d123221cc73540bb8b9200f2055c00f003627f4569801b017628a40559047156102ee00d8d8f151202ec54e8497096e01c205dc685094e1f2c0e580bb0792231a042c7f50ff62022007c00f00eb006c576400f821e19dc34285d10bfe1b3c26a84db0d921b0c36684d709b203c404280bd120e177c2ee818903fe1a6440787a312be25744a5893f0ed6044c007851b0e8e01d42a3854b0a923b1a03ac0751d7e157c76040758ac2158c818400f8036135c332800f20663afc02492cc801f01d47658ec92006003c966407580ea437c31341138036135426b81130cca40b48128eb900ea400a089c4d50d921b0c26b851b0e8e044c8128eb90aae40aa089c4d509ae044c3fe9026822715542a98eba821f17442ff801b09aa135c7018dfd021e37e2088c81b0985043e2a38664821b04ac4d3401b8d72208c00d8ab681e3136c26c868511fd021626d84d70109039e2df9124817b136c26b80bc81cb3fcc2e2822f045a03940f08513257d0396018801f09ee17da071c4f7003d02ce05980c18c0e264a00dc91500362b1c4eb80e3145a) (ReplayFast.packedGroup 6 0x19e417540ef931e072c077432391be07da190c8751222209a18cc18506f50c563e58cdc862721ac0cd43118cfe0c8a187cc5b073a3152182c04d163106ce0d98c270312311a17fc4a1142502f61c982fb01790bde250868104c10bd623d839d04ea40e423083e880e312dc03840ef8f9603ba179d0471a350bc63e5883085df411c68042eda68244b498442eb895a0fda174c4a907ed0b9e33b826085cb127c6d9428788fe19e414382e112750b8e3be819485c31e4449b42df88fa36ca16ec5a502ed0b6e40d8bce85b31e6c240906285af08841d942d583e244e4169c18b03060012168c39f06410b3e40d8cde8357128422d411b8356067c08b811b003d0b2640d8c74850f11fc143935e858f11f45f242bf8d060afa161c1c71a190b0622783be857f18ec93f42bd844a0de499142b989563a02068c0d10b350ade14e88748567141c15742b18a220aba139c2730c7e18ec67e42778d2e459431f8276855f1a4488f40a988a202a20a7c659029d04462508110850f19e44cf404d809a0a1a028c39b00a1013609a804c80cb1b8c032428385061cfa136c48304d907663168e5482a707640a942a7894e0a9a156c81b0fb905be3e8816e8557127c3b342a783962682152c4851c390a8e0fe858e853f19e435040558cee015214ec97501c10a6e31d91588533245c4ce42938cf211fc130417792f2220c97d8e3f0efa05da0c8c4ad0a0e1a44821897504a2093c08081bd0322486c3be88170c510a4621a8cf0851f24b449b88df012a115a145c393175109ae340848504d50a2623e8330850f33ec028c39519bd013653c83a1198d01161498051009a08fa021c043008901968998064850b1f8c3fd862485030a04590418f8c76063a141d10723fe1084312427f84fe3da2140cb1d1b1a2c1a13fd01720260aec80e427d8ef60cd42c38e1b1fd22fca072c69101c909ee5c0863b1895027604e8fef202a0aec80f427984a2464c89c426f8ce609ba13bc63b1a9d09ce5d78639175909c6966858280ef44ac03b81e684df0f7423b426d879206141f6426b8cf24a22132c81b16b5098e6a1863b179d096e110803e80ff171430f807f22e109561cd90ee828f19e40a3425398de318c6c68bea849319e433b8c38847b2c3c6c68b44844308b473e40498092014c11042238f6a00aa10fcb8f0c7631fa10ec73d04371fbc8374211842215b20afc15f16222c040c28b4683df0e6c5da41e983de07a400f4219894224dc46f8110842f1df48614215933a2d9a109c4a10956440a108c7530eae00aa107c5110fa61892022c045047d078623d8e20824f0784093420b87ae1eea104c6910c424c9430f41f98c7609820fbc4a11bc1079e2898624824f076400f40c7a67211ac12c81df024e015c063930283831a0c41f8df6829b05340bec4510045053611493090046494c82383b302ea450484486750cfa15f440f8439029a2da40be81f9025505f6984817f02f906be31d8ce282fb320c5f08d3512362f840b8c63b1aad053603e802281534d04909881f208e494c05483b302e2474209cc4e10055008e011812d903a1ae2075c47b097d020624a92e680ab11f486740239ab62da401680231a8e313c02a8081094208ac07585a50b4e354434a877b20de369c85987931aae347412f818d03ee2a6a075c4950cf211fc340898b035e1a941c7892f10ee428c06a812c805b206c6a3402396d2351c25080eb0272339c73c88dd121a008c46a90430d0200b40898c8304a2040412781bd12ea20543be830325ba112c6ab867715ce0eb431c85a51aa22b7c2cf84e70f6228dc285907b01f6065c0be83db005605343da87791b1506e613b8279037103ae0628023805a2da46a3883d0156008a059d309034203ac83d4055989e19e4641805503cd008e6738c831a0e11f4011400d90ce0032016cd5b16d202cc6a3802d0103206c6738c4f094219e46f5402d9a8e206c5b480b30272020434084a1261241ec07681c10b4a169c5f08ce71906354473c88d511ba410c4ba890d04a24bec4ce81010efa355c2cf850b005902066a38b69016604e40e0881b0b4a169c5f08ce71aa21a5434084a115be060473c8d57010223720e0cb690166351c24b881b02722f8467384a1075a39e433b88dd1aae2434353862b0c7e053c6a84181892e08a40c0419b831208220bcc1791cc503e60bc85ce8167356c5b4819b03ee0bf407c838f1a8e206c5f084a1018a313c33c898d1a3a02cc141419b96d220f40cd81c117be35140958c4d1902206424f820a8383066c41e8b691a8e206c0e0419b84ba066c6ad420b94d6304c6aa419b907a2da40cd85a50b4e351c5f08d07189e354439e877b093a11fc6d388191e8a355a0cdc83d0e7a1dec40c90b317c2313c33c819a83f7022410541c1989e079c641413983f6339a07cc1c11a8d01566278c830272198a012c2fd092603e410780250072392c02a420f832e131a0fdc3a11a8d07de683839b1a8d07c6241823883cf281c33140f9892603e20ebc0fb2111074e46781ba837306e40dd41c39bb6464c99b41c1874632ea007c0d50ed21872003c00f000d00160078004801b003c00641bb801e1b420dcc00f106506de0078828836706140c38d1880e3124c03841af9a0e0e6c4c541ad87420eb20cdc6810d4a24bc43b8d1d1e82313a0a3c663140e)) (q (ReplayFast.packedGroup 6 0x1eaa064c3590ee6032206bc395067d03260a080d7019105ae3b482a481931a5433c822504561a04255816b052a0d6c33a90c322461a8c2e0877f125e1a6443b890906be1f1c1b180c91c862ea2064c187046a4c6c2ef80c90dfe2b3c46843639c8633921afc21d19cd0a560b587c320de411c66f416b8d0219e40b5829506b71a5c728839886ab18d40b9c62d17b905ae34090d902e64cd40b541738d2a08ac33a85c90c5605cc2d285b126662d7a06bc69504563fcc33a85c101ad0d1e497890903b717840e9c79b103e202206bc21d0cf2089434084ab03b633941a390c322461a8c34c877f0f0224bc59b8ba914ca21dc4848187046a17842ef80d70f161bfc0e943478c761d9440f8ba083b71a0433c848503b64cd4351892f16ce4a1c58241db83b62d9c3b2863b103e2bf214ac6a3266a24bc43b8b6710162c120edc681266616942558681266e0adc13b4141828202b440d834703b605049858b73052a309c077835518410d1e40d814102421a542da85a10efa11fc1a3429582821a4c090829486a70d4c31a863b1a010d4e5d7862d176102f645380bc86930e4c60a41db86b205020eac7ab131e313a056ce8902421a5412081d503b616d42ce805f0b4202b480143478d0206521a1cff3004507b667281a51895050610e814103da112c5a5414183da05041a18cec834b19e40d24343a0ba307c33c8cc7034b128440d8dea828307b4225881b097a0d0c0a0802319a630ac144930911ba069448681d91a3505061a1814118550d0e33c84c919a50cfe17d82a483df263c5a641ed897a07b45de8b05176a07bc16d849d0f72124458284bd1c8620345d4876905120bec30e82a50d02235446e80d5170225d44868695048a36840d48815033a2f743be803d03b22b9c2d180230a0e09da192c677035907b619281ed086a2d2a0f6c81b064a10d4676849d07361a040f68635065e30ac24b883d19a611f414490cf11ba19dc4868d1b0616053c68b41ed8d0212f41158023043a07b43eb8ff319a6362468d847d04ee26fa197c67913550c9611583251696206c5a18b53097a390c182832f11ba1a04077890d00463fcc10a4325864a3434676881b073612f4115845711ba243434080ef133a008c7f98d1a864b1dcc25e822b1c860c14250832519e240ec34080ef11ba008c4868693133a42d46824325865e237448684bd064a008c72380ef0f550c961158693216a0c92197d03b0512335a192c8d512ea0c2c3408815133a1df40a58d4e862718ec672430b8c7e1a2a184c49f13bd05862da92cf068e0582101cf2b1e3a080c747408781ee021a0c8c6890321001e003901081ef03dc3bd88a4854f0a9c0e5863106250b2e24088bb25ee20ba0bcc7690649021e0bc8087088a35220bcc08701e635220b2c2b912f102be0b08165015e0ef208fc4b9023e08ac34a825f0b6a0d4c0bc41b78b7a369a0a2cf23251e3d8a075c1452045021e1978e5b19d2021c69b80eb17c64c2c6288343044e128423e83c90672356c0db84bf073a114c65e41b791aa235c46488771b1a35645c6817f04660c2c16540eb8d12089c250847d1fca434c40c87731106410c68f88bb11aa0f24075882f061235dc74c879b1929021e197806f087e32141978ce9010e10d46288c8517c612d468f81b7030a089c250847d097e030c46a88d70cf6410c1658d591fda3adc1e387b7037a356c77687d70c9610b48db8e1f22e1021e21a84a119d211f468f8087097e06de1ce81b6810f2f8c24b902302fe33a446b88a71176021c40c843d06b64b8a197c349065e32149858c51044a0d6419f432f869234dc6748d0905f611f4113833f0ee60cbc144434986920d54642435b8ed20bd465e434999d234241a4849d08fa0d6c25f8be311ae10cc674847d06920bec453816717c610ec53a435b9a1212741ad88d5208638fc75b81010636356a1aec69104410d6e0758e790ee6347a1acd0b306af048434a85b50b4201942ce406f823e247c34a825f0b6a16840f581e50b3a017c8018e090b0613cc0374355896e048434a82570b6a16840f581e50b3a017c03288a4817b0f1c05e4167a072059c18e43538cea186c2ce41798d2a08ac09082570b6a19d40bc921a869f04044cb431b8d220a5611086910b6a103c2ce80650a260a52186c02b09ce05ba165c8bb10ee08cc1f483ed06360c34396429580be16120a2c69101ea08a42da81450c11016e3bc805a836f10f465e4087886a021a06fc2fb0512296c81c408788161a2424f8ce908fa347c4c38a13032a0aac6ad88d511ae236c3be81bd0fae410c45388bb114638fc08080871ce241dc65e8a75052a0e7416581ff05ea037c1f840878d1211f40ca849f142623544ba89930e4a410c71f82ab037e07140de88d7130e356c1138ae91a12415c084808f1b120f346ac8d530f9a062431e89671ae6021c0db4045892e4bb40224349872633a21a3c11d003d0d0e2258d1e868312846f7433f9a1233a468f80991a6d0cf68148e3e866f11fc19b40ad8b7202b2134c26704d2232219dcb0107422e92145c28b179d0256250887510ee02546f443398792106219bd1f11b1902661c983c901310cd679c8b8e86674a740a1420b85fa12d410543318aea1ccc2b7432f81e2235218cc31916a903be31a8681094e1f2c077866910610cb625683148653) (q (ReplayFast.packedGroup 6 0x51c24f808b04ce03c2108c44b0031049e34084a1024d07567f680051c7d06be16086a283530e8c1d08bf6833b073c155417b87560bf412640199c86006204dd0c310621db472f832680ef2e2c3198b8680b7169c04d40198ee61ee4248805b101a1dd421a8077003205ec0ce80211c5e2f820cecf09033a06a41ef801d07aa00ac01f85110d22011c2d1417b83aa2e3a00cc077086a07545c7801917c238bc5e2401987be00740ea8e5100b612443dc880d0eea10d403b8b8f07aa00ac00c8bc5093e0d444e98ba9170219e40d2808b11aa3e8a087c35316f100663418511008e0064157814b179224b48898ae680ef016c1ef801d09221ee44068775086a394403b8d8f1e1205fc0ce8211021e05ec010849f0d06071c6d98d6b08fa18d40d7417b8d2e0e6414d8d2302f6348214dca7d22b2222433b897d131e34fa087c68303520f54015810f093e00840e38db31ad611f4189410f8d06043c690899d056224b2087c1c7021e37b2108c1d51b1e0844340835b0942008414d86770c76098423e8c5a853703bc63d421183aa3c240ce81a91b1e0f7c00e83d500560a6c2508c5b043e31fc34082108537319c63784a70cee18ec861810f8efa1444348803f0b4501de24884351ca201dc087829b05be0d7c691832918590d7e1af8e2f18750d7e53e9043125a19e472391590c7e053c69d429b85be0a6a087c077086a394416f8c3f1a4e0a6c33c810f22b20d6631f8d3c85bf1a0c143849f0f560b7c60a429b8492349c14d8d4280ef10d40ea835900ee320a1adc36318e10d663408e5103aa31d45fa84a1052618fc10f810f18f10c0624284172201045e180811701d2034a052d0e9250a02921a9c1231151016e36986d500b50a7e7028ff2831f12940c7425b91521a4412d409b81360a7a145cc8d125d07d62428679046d047e037811e83ab0f7c12e801d888a007208ac11d0232017c257801e80ef03bc63640559c5e2efa00ece4300ee017401e801d00aa045421a828b05b612a45c08bcf08fe131446a904319262f1208ac4a90c6a07244348773064e222433c897d086a17fc0ea4055852a0b245c784350cfe18d41b1849d065e03bc5f4401d886a017402a84a90ee601dc00e81f51b1e04520fac6770c5a0d6208ace2f1781007602e805509521dcc03b867f05d221a46c786772086222446a897d022a0e3c0c3801d1cf2335208ac0770c6a017402a81c9007a17fc0fa84911e860c141a9902280ab1dcc24880771b1e10d401e805d052a01541af83c1022a0d6a02ac67f00a90d6e14a863506b60d8c0108dc720750d8e0778c6686bf017401e82950cfe0d7c02ac0550c5a2e221afc03d0bfe07d402e82950c6a0d6c0428f5e86b7072c0104359864e073c010435382fe12a433f833f8392350202acb8517062e2424e805480ef111403b42c7a5d60532138c4a905821db2122c6811646316c99a8bf483cf12a40f941a385f60e44978418f8cee063a0ccc03b01ea09c2093d0cf065e0b1a075c6790cee2fba03bc77300ba00f403b8d471906390c67382fb08fa0a2446a80f1086a34d205ecc4b0c72311203bc03d00ba066405e8077089612443dc880d0ef20f543ba802b0a22390c341849d01d616d418d8e3302021df4714825081d71a0c0758147050e2c12075cb15150e305203bc03d01d6123c3dc880d0ef21dd40b483d50056202483d857d0d2214442ce87fb00ed02f60cc812717ea11fc112849d09221ee4721880d10120a5462d8e7915360bec46b817f017a20ba093c1991cce31fc33b848f093a1ee4721880d052a316c3bc877508fa1a040b490cf0c56049c10f419998ea066425483d509221ee4721880d19be1de43ba81c300560064225833e833331d47338d43091e1ee440687790eea05a433b80eb16b64134315863b179e049e0cc848f0352068c12280ed01f6049c0f3433f8b6a1a4418d80eb0442040408e811904921db402f801f222613cc2c140eb891e03aa173c6812665070e3418b5b038630fa160c6790cee312a14cc6910b6a4c0214acc750726316a02ec05d19d90a4631c85a70d4107368238c1880bb112c02e408b8d06410c354825107a637140e6808a84e719e433b8c18842311f4173417b8cee0baa02ec05d19d9050624b80ea80bb394402e40d18b62199202ec77300b9022e01b800480bb2ed401e805d1c86317c0458c1f0cf20a1c06886350c7e33dc0878cf28117022c1438c1e80bb00f402e902f18be341433b863b01a34564148405d891e20f46c78d5d04860c141e0805d1f3e42cc3ba857d0afe1fec7ca827306a60f542878210811731745d58cf501161a0c14c408b975632fc67a880b182d00f601e8ced1ca2022a04dc917266d022e01e814119f500f60458835007a0504688408b811600f40a084511a21022e01e81411a2226240a0803d1a2212cc115848b00061b7404586950b62142433a809b01a211dc21c817a811700f45de8b4b052a0504688848b1a2e18fc04582c1089e02fc0428eb2852b0e546694235925e076210bcb81266a2ea209dceef1e3638ac09d86d70b62406a0c3c98f1a4d00f6225803c82d7038401140c985f60e540b5403d86b205040648773088a2f3c61f803d004603bc0c341258cee350a01ec1a921661dd43bc83d5024a399c01584ab1a8600f428886770c76085c9944187886a) (ReplayFast.packedGroup 6 0x3661f8005806e001402081a5028e316a002c063006e001c59b82111696022c002839d165a10ec5a94005893e1a0c23f8679044a452454d84c5001a0012031c041000e2c8a01bcc15000e018c14d8037079e235482186a911ba24344ba868308fa1c3428092fb0efa02540d786a70cba1edc2d285a709ce3b3c622409592ea4bec3be81bd000e18ac303802301ca1a4478b9329041e09cc50b83030b9600ac73987b50ef220342328467213648741c64037879e235482186a912ea0e8423e849f0d06468c86785a50b4e311401b850080cb181c0114063800e2c5201bc60702d500a61e681b8800f018c0148007021603946a3400781ba025403181350132019434186790d4624bc43b821114a6332c65f81f1227212a401b876d064e04240034065812a026401486830cf21a8c497887703ea05fc88080d501ba16d445280e909ce019490d40dd80c600a406e810b00d6351a085c633010634f206ec0990cf2025434186a3125e21dc496904306a2018c09a82111fda38fc0588a5305aa332a058c92d20863fb449788770cf212140fa910101ba05b405840e98cba493a058d043044e02be256826903a902660318c3e812b010463a8063805202640858063021a02c4663847f0cf2025485180d5015d02c601480990216018c0868211016201ac683800d1a3902c6315863302ce16d409380b109de366409e856f01d2019427381cc824f003467f410d983e305414488d520861aa44ba862b02b214043038c4e80c7049c08580990052069c0d08351021a018c21f8d34834f068431981170c5616d40d380b109de04f4198856f0ef21dd40ee81cc834f0d44031843f1a590686108816701ca34720b3c6330106345a093c0990052049c0728c4e824f18cc0418c44800b235446b818b0306410c43b86a904a2428c93c8004817b02f45c68c82821702640148041024e02f631981d08133084408580bd044e127c0d086790626307c60a8c2b05f6026423e8e790f56235c453816704ea10ec1da41a1834e02f2093c0e5190502f6020810b03de02f4093410b8052042c0d081a683bb171c01541a18cf20844615810d189e0d240d041cd9eb6142c01841a78d061a8c0e68211034e30aa085c10b005107460418c78824f0104093410b808208446328bf50cf20434641812706920af418740bd8cf22fd2014c0290082350c05e86390c5a351c4548d3c817b092410880bd1a861a0c351892f10ee084461f8d8d1a2103668218975018303047f640bd98de094c43b8681125e2b9a05bc679031a3712006c08b08fe19e424f8683044e0a241c9809511aa2a6c11c904312ea09a40c5818301b21aa412888130c0e042c00691d88117089c04c806388fe078404588d480530bbc01481dd00c6339423f8d8d10ee02da031c1fd05de00a405e81dd00c611fc24f8227026a07441308d0483a32b5c23f8679093e1a0c1a8935f11aa235c82188770d52094411b82d30471018e33c849f0d0604d46c6818d0c5a18e443a88771536410c46b892f07261aa412881e10d4a018c2d6890110aa21940e841dd8422346c05e86390c5a084468b88a91a39069e23f82e0817b127c341829280530bbc0d38029181e18b431c8c1111523032014cc4b05de069c0ee80290d0619dc35285a50c5a127c34180bd11aa25d440a877d1e2e313a05ec47b26bd00a649b88df03c200a405e41dd842230943168639184e22a461141a783ba069a177c0410422319414d8c7f1b1a21dc46b8c5b03c200a462a82bd887a31b214dc04117e90986144839305f6235446b8a9b1192229c1f081668427128454d818d18fd07be14a8c5e815f16d405741dd8582073624f868304c1069e1088c2a81a72fac6c68c6e817b127c05e843b0f5502f614d8bf680d303540f84057a19215e40344041817a1a5411587b70cea069c2e480bb0082015c069846500d1034e824846508da43242be80d2836f073460b41a7834e13dc92141a1887e1eaa0bed0471a8d05961778cf6819b11ec1a040838cba02c40db84ef0b7a0cc43bc80828027004c0d080cd047d02f605580bd02fa0594510825d03ba1a040f68cd919ea4cdc99984ab10ea16942d3897501c234e20eec17d04ba00f40b28a21044a02f40568b3d166a2d5c04c843f169905960be80bd02ca09740ee8451007a120c33c8cf519b212ac17d82bd079210fc69041dd84ba00f40be8225017a02b459e8b6903de2cd20b2c17d017a02b425e802303ba00f40b281a5069210fc66a416583ba00f40be8225017a02b459e8b35087e05920eec17d017a084410981a5199a0d240ee8cd4842702f40568211168e0d240ee8b4c82fb312c05ec0ad0cee02f417886810562363443a887712ea24bc0ec8ae70d4a18ac31c85a504ba05f451081df06be141c07086250fae084a1afca211a790bc605e80ad097a097401e818d09420c1454d40bd98b202f41788a21187d0bc605e825d015a114433b8c2d0046084c31682f0817b1a0412e803d094211ec25e80ad162a301426288d512ea0d7c011867704c243442d280e101790d7e33b867f0c5a098623d826086b7263c6164349931e40fc0f041ef98b205965a6816503dd0ca666c82b91a410c4e1a48c1e85bf18fc3198bca8563097401e429b9cf20e74601426788b62c8a126c49f08fa1a0c13040f198fe18b4641408b8cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x452c947823e8023018c2278063005e01d40088819088a327424590470e7a25a440480850fe6028c04e92a50505028e0088063088a122c40c802f10121fcc042873d12d232741d882830882054418d409d813a1a7413f85bd04ed0046031848b103200bc03a88090e7a39cc9759047254a0044269849909661fcc3fa8283014a300c62a8681063619e4056810104f100460318819254a122c017807510120f7c82392eb0006028c00840ad830a06345ca40118fe61fd418d815502a206d47f18cad1f8e3cac7de8ea30a820042051c06310324a94245802f10120f7c39e8e73051a1fcc3fa8283088205740518dbf0d3a3dac15d8fc681473dfc34e8f80805f018c01788190916411c03a80191a3a2f849758c4f036620247a0879b10f222f41368d350e7a10dc6738cbb0107120413a83f080eb1144031c81b01f2018c40c83df00ea0b6c2da81150d22088402f858309c6038c6a190bf0cee062431d823f02ae3d0443c890b0146177c3cd85c1221e202203ac06310321954739930b02ae02b408a869101ca0b2434082211a86017c6c688a510ea1dd482181690106188c1078074810706f40f1824f094a349a040cb7717d630b415f8c3880c700b4017c81901024a949858157005e006403182db1e8221d4821808101063b4c08f82c881074c2c017801902ae018c16d8f4110ea410c0408eb7023e31d2017c02f0896018e40d8d10805f4c2c0ab808100c61edc32e825d0592020c21f881b0cf234f469384ad0c66324c0e787cb1106228443b85c1005e44e2031d30b02ae059c164881b1a863ce4031416784ba02020abc81b187d02060b3801d0102055c02e803d08722ef41798c651a1a12ac18a4157810210e404090470916059c985881902d605b431a8157118226ba0b6d30b02ce05ac0408bc517ba20d419a416b8f562e041538c4a823b19e408e416788a2020640d808082af19e45ee8d33023b18d40ab408181020074985867f10322f3c6888c3f19f618d47a082250cf24a9c24191470e7a21d443d88790b4a31d466f88ab12160bec25588c9023a350c1ab8cf8823b120c0c285c3023a177c3cd83e309c620140bc85828103206c031930b187e089467d88190946059c63a8c93039e220c442883b0f96209c6a190d9010234447408cde82cf4c2c61f8819007a1f2c423824108ca06f49738d43064236320b0c185031230e20abc1cb0631051e33b8cb281f31dcc6884057845617fc090869504ba211c120816306ae406433a84650dc6015c07c41378c6a19fc351893711be0d1417581f717d500c600c805d00622e72097d047171104a607b8004823f02b408f40df8726037a093c677052103a634a80e881771a5405d403788f600da091c4a30345047633d8e4e822b047414c410d845a082a085c81f066503fe02e8cea81e307f400c401d87be0072074ce19030102ee11580ba81bb2fd459185a705cd03062418677031a026205ecbe71b622c7204cc68305161a8a002c4510009025e15a8275073e0f147f74067890209d4802404b81fe00da020c3c5070d00de24d84c08063127c23e828903e6036446a400d8ebe1e0c4678956800b019c0188681001a001424b92dd006e350c33b829103b22b9c69e80230c56141c0a98691041e012c7224037800a010403380310d02003449690431bb633ec21f8d271c5e008c32a80370eea1e12020c041006231d2033c031001a2d6a025c04b0fb600d2018c00525ba01040188c5b0422019c82188d526be11ec6694067800a0104006803100ce025c62d849f0d06376c1288101017a026401140bd8caa22a401b81370eea16043c285a519821a7c661409983b2339204bc0670062010449b88df18b600c4108809703c2334a04bc0310422025c23d843f1991025e24f84c5071e0e8c0268c8f012e335a033c031001a2cda018c031093e1a0c0068005092e4b7403383cf11aa410c3548251037a040404c80230caa1a4401b820f115200d41108775009604dc3ed858702ae391204cc3cf11aa410c649843f0041019e00292dd092e003403380230caa054c3488037041e00d4110877500961f6c045cd891c8a04dc28980fb0b0d019e00292dd006200345b386770c5a0932018c47d001a001402092dd16460e840338677006216942d38c790d02128413390cf11aa0a740784067a5ba31fa01bc2290d22054c1078675006a172c1114031808200341928b22801b001483e8467260e065c40880f5124e16d4967816100ce0662002c037001a001408080410422337c63a8d110d060cf46a180e50116351c5ad81c3266a33ec319812f025234f401887b70cb502562da81148117047408c85b50062022a01bcc3f001b00dc0068683012a001201bc04118b600dc0068679008212846f58b22806f003400280370d060256080849f04a2410c46a8e8c811704542e480e8806f00340028041024607bc62d8679008208442508e79153623740bf890d18ca084c34080bd0d45003600281010422003414d8683093e094482188d5006e2c24603847b03c21314604838f180a025c0d4403788fa4d7a006c29b0d060014080849f04a2410c46a8211185611ec26281230625001e4bc8883125e03043514005800a337c0068679000a001c01b868316b64c8c99988750b4e410c69e88a90046324c031c43f1a4d00de002804118e9) (ReplayFast.packedGroup 6 0x304c62d839505f64ccc06e80db0602169405c8c78818302dc006805b18be125c41e8c5b072a053c8238c790b4e057205bc00d002202dc10e8005043e091205bc00d18fe19dc02d801118be12ac340883d0422001462d8c65171e087c2408395031226747d290cf12621df463a886f016e320c0a58da518f102de5c7801112f610e4636407f88f6095202dcb23001b084400880b700fe003410e8005198e2ed406086831a0e00240548cff183e18fc02d40c180fe004405b800d043a00145da8d0700ba341431d80c10266307a006c00d1a0a017400881030cf2307c0ab8bb5130e411c67d4103895a00441fb8155176900362568683044e004433b862d0b8620c43b690c30d321f24081800c82bb125c1e083ca82670d741d9410780222a3a03fc15d016e37dc444897d002204cc33c810718a61f140b492fb0efa410c496816b0c5605b42e2801118a61f1403f8ff3041216346d1416b80221a9c2d285a70152313c622864900fd057605b8df7111225f400892fb0efa04cc0b4815d208624b4372816b182605e20b5c63502d616c45eb4179816e37dc0089043125a1b94099816911aa411c18283c11f2a196469e83cf19c105a633b8df70022410c46a8883044e0b0468d883d19ca0f3c15c8d43087234ca099c0b71bee22244be801125f61df40838c530f8a41340e085a50b4e05a40ae816b0b4a18ac0b6807f8d223fcc78b807f045e04ca0b6d047004505ae315863517ae1edc27790d50bea19bc39b4169802207042d2904d1bee22244be9043125a12a4341816704ee05a40b5899d01c2355a0b5c01101c22f820b4c01103b218d45ee4167802200b2054c229015105760088154816f02dc5a141578022103400240b7816e2d2a0aacc13000902de05b8011043a00145b48b370902055433b913d011e2d9a0aac011160a0554993808f16c62c5431f8185013105560088b0509522d9c31d8fa50eda079c3be810116b617ec00140b7802202dc33b913d16ce02945828987208e2d6a05bc01105d62c140028989182620f45ad8b67016e2c520a8c6750b82076a0a3c011130e2fd20a2c0110c5a0302091c677002207642e1862d071104761d08c5a816700440598004814b004405240f990ee08d2071cb670742339206bcb0507422ea2054cff30299029641e8004814700440028ba1266a2dda023c23d16ad00b610e80048023206c008802d04223442008c44510321cf40518047005a004405280e30152035a071c03d0b4e04c40718d1681af11440168c2b05e6334c1358bbc814b00b4632404790321cf440c80a5263e1ed43d6879b25c6114424580d71eca028c016801105e62ef4256800301f216942d380471a2e38d456f87530a12038c68e8cc5028e15c40bf831681f3063c07c40a588a2028c01680a5087221d48218fed05862ef2071c5a500061e1c3d840d7889e028c016805d1bee221c4578107193a10e466981231a1902960168c2b266e334a051c02d00222d2a041c01915f100b640c8083005a1cf4167402d9036020c052881901ae125c97380e3028a028c340811d005a0544093801b1a790546052814501ae020c40c849725ce038c08e8229263e00b434982db0c76062433b879b125e242482f85e0805b020c16d802d054e054208ec08305b60b2415f815081af028c04180a505b6120440c81570cf206147a08879117a035c1d080c308be1174152904107d9035e04180a505b6055c7a08877125e051405183df0d02035c0da80e30eb2049c69e8653005a04740a8c43d1a4d035e04180a505b6055c7a0887520860044051881919f24b9c3b4846901ae33ec0a8825d0591054675b8342812f0c1c0428096828b0f7c1838083103239cc1468144814b114c04180a507be0c1c0228145814600441e2881b032632aa071c0831036350a052c08302ae02940c6845301460c1c04183df00220f1440d8cab04ea0e7c0a240a588a6020c0ab80a3266e21ec45580db1032206c6a18cab19f21da416840a38106004413240838022029404189890152316c05190470106262467282bf0872335a051c08308a2206439e8ba88107113c0088451014a028c05480830902206498f879b208e038c62a821f18fe09d40448189041a21c41f840e38146029482380e3196e0afc07cc4390041038e0518819014a4c7c3cd823108721eac53e895b00cd028e227801108a202940548b8f08a21a045cd815501062064052931f0f36004421c8bc500ce0ce445c88bf029a410c4868e3f024e04044548bd6810703e422880e3208e028c0c486771032029498f879b0022020c45f88d320b62da400b8b23057e02b621c8b52814b113c0529047015a05740a8898919ca18ec0b380a7191d059e33b886d10ee44e460a415d88a208745d44155a08e11445ee40ad8916206405688090f36411c0a880a507be11440da80c718064cdc43c88bd087209b465240c78916031a056c481014a411c22888191702036c99b887b10f222ac45e8b9b073e02b40c68bdc82a306140c48c4a814b411c245845107be004440c8b1502be038c7a0898910f2029440488bd0f36020c07cc44f00222cb2071c0111609031e1ef830704ea25a478f40ad84ea0b4418e876908c20fbc40340a580222cda051c01116cd004e12c80c703be004a04ec87703e101d623d83a3097d018e23d8f6e805f)) (q (ReplayFast.packedGroup 6 0x4f46cc800f1829014602f81fd00fe04d404b84ab0d02001c01e8011016626740d7863504ee008c10e85b12676038402883c112f225fc6fa88df03ee0ca2059c92f126e21dc46f8f410165025e003809700be004405c807f026a08ac7f980290045025e02f807f026a07f400380970c6a053400d8276812f004402f86810172267403f830b0462001c09a803d07be353c6a18497107a011400d847b073633940118341012e1eac21e8cb68173017c003807f026a00f4115892d126e25d446f81f701723fcc0118635002204d41158ff30046061c25b807100a20f0405dc695026a08ac24b80e91c3243242be80bb047e095c2f4813a81731a042558011125a25d440a877f0f02001c01e805f126e237c0fb893110de24bc48488a70d2a01fc1158ab31a8619dc31d8189107a19d40288cdf0b820bec24085e10bbe1e6c3ce879f138206ec3b490af063e36945924009801230da03fc05f0d02001c01e822b002201fc03e883501722da47f98b151e8221dc4978214817300441a28b1480ff017c2558681000e00f4115801100fe19e41a28f41131a21dc497899d1a8e3fcc6a1407f80fe001c255803d00222c540b1877d138e25fc46f80b383ee30fa03fc05f09561a04003803d0456005403f814d1fe62d9c33b805b16b501fe003805f002a00f4059867716ce18d400880e90b4a01fc35340b380220c4403fc93706462d6a02fc0b3017201fc02f8b81043a45040648ba8817301fc0038835160a02ce228807f8166059c05c8011000e00f403f88d710ee0e6c340805f09562e0433c8deb21c607c46c685a50b4e03545ee8d990b0a1dec5d140b982ce2f3a059c1670d02001c01e8011016611ec58282e302c502ce57e805702420c6c5e5400d8022003202fc00700fa001c059805f026a12ac340803d04560044060814d1fe602e423d825511aa23744ba890d102a1df40a58bdd024e2f5a060c0070166017c01e8011018202e423d825511ba24343728bd7092e053a060c0070166017c01e8011017211ec12a88dd121a07645ee40b981662f3a02fc007002a0294582405d8cf2263201dc3c11e4500c60c48122805321742d280e8803b19dc02d400d81f23632003c00718be001c008800d02520074632803b0052001c008803105fe235c43b8f4117e900c60068007007600c404a805d0cf2411c5f5405d807600c40148007208e004409b8c70807700340088129003a001c632805f0cd600c401484ab0d02001c008800d00ba0bfc46a88d711ba25d448688130f8a22ec453805d08f6004401d87690b6a03d449493171b32025497584ab190631e411f80f70eea25ec31a885d02fe414c2f88c5b052a31b46b982f50b5e0bec2a08c5500561cb43aa903480bf003400880f5006200a400380951b32017423d82f70c6a18fc63b405da5d631d2018c029000e00440068129003a00c45fa8c650d0200447a08877125e267463f40318052001c008800d0252007463292eb006219dc63f403189561a0463a805b18fd00a6003800d002204a45c74007800e01743418011005200c433c8483050e0d147a0818510ee0264497863b0d4a0b740b24031801a001c01480310ba20174008809500be306c4c381b680bf003404a8029000e4bac683805d0022261c67d4031895a00c402f867704e60504680405f895a00c43418c1f25d6050402e8d0100b633da018c05d00220fdc4c3867704e64bac67a4029800e003400881291769007e04a8b7c800f003401480c1003e00c400380b900220a1c0be4031800e004409480b917c1001e33c801105d204a400e80f7000e00c48238bb6800f004433c800710ee0ba4094848303e203546cc805f0c662f5a02fc67900220ba471781e7178a10e45e7401f802204a400e8107002219e4094801d0b6a04240a28177022a1a4418d88770442040408c8b5500be007c13893170c7618fc2798d12828b06cc68e86790022120c0b8809882130044094869717c20454348831b0442040408c805f003e09c498b84f322c9041e008867902520ba45de80110cf20ba4094814517b90306014800d0182041c0068c4f012b01ac04a8ff2820f03040088129003a037461590470207261c61f40c1802204a406080dd189e1a44008811506360884080811900be09c400f93170c7618fc2798c4081bb00440948b80818300445c082c105d502e67f9831b012b08b404a4029801a02e406080110252007406e810301ea08a44528ff30ed2347441e84a90d06089c008847b05fe235c155819520c22b8467381c5037e1e043bf810901be00a482b4103802204a400e8987076e410c46a8289107a334a06ec01101ea04a406e88a51c5e1da4008883d177a00845d480df087a09d45cd40c1845203047f992eb1a8d0306060801101ea1a0c17583b70392041c31a8669110a37b42d2883b0efa183427d823f0b3e067c04a40c180224bac0948bce80b711ec02d40b9801a00449758129003a02e406080dd0282040a092c47b032a0d3c83041038d060044147899d1aad0376008812902822f82060d2eb017205046a340b9802204a405c80c105d6261c33b8d1a8183004409480c108f611f407b8b9c818300445ee86770c5a079a05cc011179e049417540b780222e141a28c62800f1a0c008800680b700440fc400d816e003402d801118be1a040608bf50cf2) (q (ReplayFast.packedGroup 6 0x416a016c00705fa0ea421b85048053003c003801104922ddc12e8136804f1a0400780070022001400a849505fa1dec12486a3125e21dc01381f101aa0d2c1a683a704f9009e00a8019801e30fa00ac48b000e12c4008800507524d9a007d30b00be003c83d80ed0032125c89387bf1c32005407880070022024c054866f01de43243ba857d09c200ac0b78d0c8033003c07881fd004e20f434084a10052010400a800f01e2004400c892d126e410c46f8ed308b6315a014c00f01e2005441e8011163a2d1c59886770c760932013c00f01e207f4099800f0d0200540788011029a03bc00c892d20863adc631843918c1006600a800f01e200444ce8d1a802f1e1c2fd4015a61600541148ff3000e004400b814d0cfe003c23d81950efa0c0c24b80150f7e38640fb88dd121a21742d288d512ea4b443e28243224e03b401f84e1029e167c0158a4300590056985800f008a00440078681002e07dc46e890d133a00540fe8007029a18d44bd8d33097a1a5c5b3802918fd005600c8011002e11ec9af88d512ea1a0c96887c5032a1df400a803d000d006600a8011001e005c4c380a8802b00440078683002e11ec9af88dd121a267424f906102020b944c381950efa006400a840f1a5d005600c8011002e11ec9af88d512ea1a0c96887c5032a1df4003849f20c2040415581bd20ee0aa407a8015000d00660088017001e11ec9af88d50d06127c46e890d133a0b944c384bd01e2001c10e814d01c600645a693410616096c6944019844e12d421e83c5005e370c7cf8f6305f21fbc46483e31f35005e0198019001e03c40fe80170c5618d4163827700061f4c28682ed0c49005e003825d004e005c00c8681001e004463f8189133a24c443780a7089e3152013c0170032003c01382c70d02003c0038011006224b44ce830b0d4e16946a78adf04b500c63488011055e144c11081d6804f00444bd82eb1d6e072433b88851a6621bc21b81fb196d005e00c800f004e18d416382291fe6006400780270c6a0b1c00b92eb03fa00c45ae4027804e00ce8238018804f001c12e804d00324bac0078229004e0b1c348905f0065013600c92eb164500ce01984ad044e1a04003835100221a6419390c30eda1d7c0658577038a1f9a013c01925d6003c008802705d600ce33b8b668063006400385b115be00c412d82c680630064975800f000e00444bd802705d6072433b91531bda2d3400187c50efa0aa43a98742804f4bac0078b21027e00c2010c0070d2e01341cc40198032009c0198135001e00440478021029900ce00c813500660534007804581e207f40994033804e003c008802192f60082013c027092e1efc70c8007224e41ec07687b721921dd42be80330b5e04e2013c05f004d00a609a805d0262097c7c981eb03ca016407d8043087a0f1471580d116c1009e00c800f03fa04d4078849726120ecc176817f02ea009c0a687d7010a4802013cc750c6a1a04256833e80334c2c5ad4015860616d4014400f802a01140528019001e04d40088027177a2f141a480a8808304cc0a64015800e003c09a805d008a128424b80a50032004406b8027002a01042d3814f17ad005673c8015098901060038497004e43243ba87bf0f6e00cc2d7802b05523864007813500ba011425084bd0d02004446a88dd12ea243440a86a70efa18ac048819f0082014483d814d01da03ec0f485170c49010621e80390081014602885ff0022237448686a7092e009c052814f00ed009e0528045000e003c09a805d01ae128434080190022009c2d285a7177a2ea45ee8bd708f6116c33b88d5219e25d431680e10299009e0528045000e003c09a805d01ae00640138b9d14122eea013c0a5008a001c007813500ba035c013867717b9011624b80a50032003c09a8007002201740228bbd179e2ea440f8f651a1e2e6a02ac0551709017e12e800680bb03f4062805b8ef635ba028c01111aa237406c8f56809b0d4c889403d892e43243ba80f5047e067c08d87bf1c32045c2da80931b32167c2708e1f005600b603c87ae805324a4186400fa616003a00dc011025218cc0a48bd6802b11ec5ce400f82ce2c12003c02d002a001c34a86810036411c003803d0456003c49788771e82417c014400f801e00444ce8d048053122c0078273000e00f40088c190c7606241a3899c80370054016800f000e00f4115801100363fcc0148345183d00a60088cf71836128402e401b802a00b4340800f000e00f41398d0519f6128402d4015805a001c00a807d0456006c7f980230c6a00f4008897b0052003c41e80e9009a0f042d286a7126e237c0fb8cef096e02ea00dc029000e00b403e801500a2053400d8681001e004402f899d061633f202fc00f000e00f449b88df03ee33ea028c02d0c6a00a4003807d0d02003c01e8011107a01346828cfb0cee128426f4029800e00b403e80150d02003c01e822b00222ce40fb88dd121a267459e8ff300522da2016c00f002200b45da400f80a2411c0074051800e017c007807d00fe00f402882c100221a040d78635133a0c2c0fe84ab0d4a09ec6a78d570b4a0adc7a04051800e017c007807d0d2a07f401e822b125e21dc4848f4104f60b04625818909160542007c00700fe04d402f803d0456004404b80511fe6008c1a2801101660c2c61f8c451826) (ReplayFast.packedGroup 6 0x2f82019c679002212844c6812902e500ae0088017001a0014010802b068a02546a3402b802204a40158011025219e400280570c6602dc5e380d9029200b643a8068805702545e54021802204a40104017801a120c33c8005002210fc00b84a1131a009c3db802b01ae00b454d815b004500b62ff84a1000e004406b8a9b098a05fc46a80d90786097403b402b801a10fc00b8c13004f19e400884a1131a0874013818d0053035c54d4027960206945d24017887e001c25a80050c56003c13187b7002e008c3eb85c5004e2e3200bc635179d0036002800f000e00440068129002e00743db800908f6007c31f81f711aa00ac0148b331dda2fb2014c00f000e01bc5f84009801230ea00ec007002204a4340800f00521284016863b0c7e00741a98c40805b0044094800f000e2df45bd8639021d00a634b80090731005e0028635002d003600384b5000a18ac007800d02ce0874011933b0fae002400c85c5171a1edc013ceed0bea366c0299171236e06c4338806d0ea100660078011003218ec31f81f717de310415988d48033003c0088af116e22db45bd83cf0cee18e446a81ad16f216940c8400996ee18ec31f800918710036002800f0c6a10fc5c04005804e19e434080110d4624bc43b8d8d1e8224b42418225001a00640028129000e00a41d8802d094e0f2486188c90efa0be44e2812e805b411c5e04029804e19e434080110d4624bc43b913902fe36347a0893711be24b44ba8019000a04a4014898f03c22f245c68bca805300440948bc4804f003400c8005000e4b940138011005200b4077802f001e001c08f809501d500be003800f023e2fc2016c00f000e047c5f440298022001c340800f0d4624dc46f81f7023e2faa006c005026a00343418227000e0d44008867909060264351818b030624b4497802d013900360088005000e05ec00c8129001e0034014848b0762411c40f844f036a25a440480850fe640248108f3f206e0b141514029800a00640068007002205ec2568683048e003c0178031006619dc014847b20c23f94080806b185d00a60088129001e00a40404033801e00448ac8c09049a30b2018c02f186227bc61d402f92f6261c616400d8022001c0bd8129001e2dd40178b77001a19dc8238b7a805f0044094800f1c5e2df4003817b16e212043418219012a2b9c5bd40198022001c1a88005026a1a0400c82250cf2120c351892d125e21dc0f891390316060c0168f41002204a40038b8f00ae2ccc5f0402da08602ba013c0110252003c0038b6d00ae027c5be4019804e411c00c4027800a001c0378005004e0064007802908f607dc46a802d00571edc4ba85010f8a16bc00380110d0206543be8303094205ec83082ab087a04040de83eb20ee0aa40158e730ef21fe427a402d812a2fc2014c00f012a30ea013c005000e01bc013800f17e9009e0088027001e040a00cc4390052009c3408005001e001c00c8b331876128400e40198052004400280270d0200b4256801d024a0062016c00f01d600b45f5401d801e311c00e8c3a805310e40028027000e01bc0078011026e09244c380ea804f001400bc00f01b900160029047004e1a04007801102ce005c33c86a3125e24dc43b88df1e8200a499a821d014607845cf402995fa078457d4017800a009c0b38017043a1eac01480230c960a7a014c01112f61a04007801116ea0d240514027800a411c21f8681001e004401380290cf21a8c49788771e82085c33c868100221a8c49788771e820ab457e4029887e005c0078681000a004401480232676006423d84a1005e284c5fa82ab11ba06f4486845906163112017c00f170100a6003801904ba003c0a38b80804f304c0024017801e44f40168b0e800b003c0088681000a11ec08888dd121a06ba002c681004e0014014821d02ce003c0038011002e19ac33b824916f6311c6178c0f0962122c25383c9090206bc49690431192388c17c80eb04de08ac8944017801e009c0028167036a1a04014821d000e0044351892d208600340178031188e30bc7118bef000604c400b403189161a0400886a3126221bc49788bb10ee24b4821800f004e00a410e8007031200c4053881f1eca20245fd82d917ed00c65868e2303363494140402f8022003c0b08f2b0ff63cd2006c68100221a8c49788bb001e001c5ba8b7716e2122c40f8f6510122dbc3cd8066800b00440028349005e0034699402f80220d243d54005800e00440178679068a0034492892d125e25d443b898f03e234845e080d500b60012017c681001e0044019892d125e25d4018890906b6263c5ba848b185e19dc0174033801e00440d7403180220014007897513120d6a013c681001e08740148027005a19dc0f6913c805308740b3800f002219e4351892f10ee3d0489c8d8d02be4cd45d24027801e009c21c8248804f009c34080110d4600a421c868100221a8c498886f125e21dc0b3800f000e008c5bb933b02c2034c05384ad01360a845fe4029925e21dc0078439008d009e3408011004e11ec2508029000a00c41a2800d06760cba018c00f00220014003802d0cee2dec4c3825d01d500b623d801105ed00a600782c1000e0bf425086810022430c867877d071e3bac28240278d0200440138029068a00345808bc9266a00b45d24029804e10e4014402f83a6)))) (q (q (ReplayFast.packedGroup 6 0x1ac034833700b9011e3f192b904b21f8c3e284531bca112c21f8e891442040403f806d00a601bc03b8029072e0d8446a8037810e00da00dc203003607fc1028f4880373a8c1008e96801f003c00d8b23008e018458a4047801e006c59180850bfe050c5ad804716ce19ec25085c3234201cc0068b05054e18c40618b53121e1e6c9658094810b020c5b44047801e2074023800f00361adc59140478cae003a00dc00f103a003c023801b16a60ce4045401b803610fc582401b801e365404b8b53008e0f24048808516b6127c23d822716d23b4c184801b110612541658b36812f011c0428b5b08f6020c5b483090036125404ac43d2371006e0428b5b008e261c00d881925ce2d9a042c08316d2011c8238084812305fc0c29309162902165b382a70159020e6ca800e808f00348d0800e803b207440f80048017002c9648046803718c4048400b99ce011c31586610cae2ea4672801b18b6002c60a808302fe0624784801c8107020c3d28cde810710e41968cd68017011c118800b0105006e023801b00c2305200dc0470036020e8d0800c8037011c3308ba90462002e60a800b008e316c00d8083103a1edc67c86bb0af2456a041cc15008e002c62d801b030a0f7c0fe81b519ca3cac6c686310c7a21d46738ce12086020c7118cd681073fb40de91b70406154498e401b890618ac327865719ce33940e491a48017011c005862b01ce1a3c00d8085001618ac041832b00450216347800b0c564bf2041c63119c9002e60a8083012a011c08586570d1e061424183df03fa1ff43fa8085012e3cb4005846508aa4bcc8658f1f037a10848d28f210576322a04bc68f0c9e10f404284650d95025604183df03fa06d432b8046810730540c283df03fa3cac0da8083008d024e0e3824a812306243d2408f903e01fa045d29d16d1021e40c807f001d0036096800c81071a3c00d40038006312203dc00300f502060018a7480ff000c095407d800636b203cc003174d01de0018b5080df000c5a0406d80062d62035c003186501a60018d0a80cf000c6a6405f80062d9202ec0031a61016e0018d0280b3000c6ad40578006321202ac00319a1014e0018b4880a3000c5f1404d80062dfa023c00319d101160018c9a8083000c651403f800632a201ec003187900d60018c428067000c614403180062c4a017c003196900b60018c008057000c65e402980062caa013c003183900960018c508043000c6ac401f800634da00ec003003e347c94e801f003a2ef468e81c9092e4b9c68d8631092e0bb40428f48803f000c40e8d1e803b00740038b4a803b000c8aa8d1e8037207494b40198006041200bc003010d001e003814d0caa0cac0018007029a04ac0a984470caa1a441078221006a1f6c400808a802b000c6de40118006372a003d05d000e4ac440e80078006347c2288005000e10fc00a81130006003c0958819002204740668c6a8023000c00840158006001c0128c850006001421f8011801e04ac40c847b0d0a067469b400f80062daa003c915000e4174006c0031a3d001e0558007122a00260018d08800f24540018007190a000c342847b16d6000c09588190e19001e00392b3000e000c1ef80f2800f2454002cd49000708440078007023e00240028003000e0044007817b19a6121400a800d0b6a02540bb92871a35005600880050cf200341758681002a003c09a8003000e0d440bd8ccf016226748238d18802b000c0068c65000a004400182871a21003e00a9047001d0056002800f0006059c00a8017034a344200bcc1319a50056001801101062d1414382b11639003e001800f1a36000c31d81671779003e001800f002a005c02f8011017a262462b4017802a0034002867900221a04351800322b2087400b93350872332200bc003000e0d440588b30802b00140068007002a097400440158cf2004434086a3125e21dc001800f050e011c10e9335199500360b38003177900260018c64800b000c0078c2a8007002440f800709163d94002800d208e005410e8439001e06d400b800310121e6c00c8f41030a18ec43c88bd04da33540638ca080330014003869722ca1e1c0a5401786aa087434b854d17c2061431d80c719c5005600380090916207c7b29047001a001400780111ce6087414680150c76303c6878bfe802b2dbc6878b70801b0054004c005001a005c0048019003600f404a8011025200fa00dc005001a005c0048019002204a4007801d003e02540078011006200ba00cc0110252003c31a862d06922dd400d8bc08013001c008801702f604a40068005001e002400c8021012a19e400881291796348c16f8d3b19b61e5c2de80a1194d006600881290c6a015c02a4017801a001400880170942059c015821d0046006433c898d004e2e340bf80288033005c006800502ce11ec08888d512ea14043e2800f0056008c10e862b00321edc2e28d9b1fe10066003825d003100ae0b380110c6a0d245e24017801a00140b382630f6e005c0118eed06b22f3a00bc007002218d412e805480132ddc31a8008801b00140068017005600cc020801b8cf20044250898d0252015c5c78679002212844c680d9005a006a020c095007b19e400884a1131a04a45f040338056003400884a1002e04a40028033007a00fe13b8353000d00f633c8011131a) (q (ReplayFast.packedGroup 4 0x2403880130015005601680570d1210e400284a1026a01fc0438019087e10f43fd800d00a200ac23d898700ea0aac01188d5037a0a1428381590d2202fc16b81b50035004e04080de8023062431880a68007000c01780270026004403f87fb0fc61fac1d94011816a000e0178027002608ac00a8033009a3fcc03f81b500062064018825d267600f4035847b0022012c0678034802b00bc03f821b005e009c00986930456007406d8014803b00bc01380130d2608ac00e801580aa01e40c290b500fe06d440f825d002a00d6017813504ba00ea00ec01300a21214017802700fe003440c8185046621dc46b81ab003900c6047802f802e020a016c017001d00a600b8086804f005c00c800e8027077c32a8e891bca2884349843f08a6112c02391731922189432882590026013c2c680490052009c036805300de01dc018805f072e00b411d887711ae00da016c0d50b05009e5108de51d1210fc229844b03be1a4c02391730caa194400980291922013c02493390932362431282590b1a0a0c03e8027000a00b402e8061005e0a5c07f4027887e009c0358035052e00be7c08f7f0a623dea016c33700ba018403a805b011a236c14b88a31f023dfc29e82cc805300a401f8041005a0114017807d1b1a41ac031406180f600d419b806680bb) (ReplayFast.packedGroup 3 0x1fc40c8001003e001424d8019001a001c23d84c3004a235c43b8d8d01ca0082005c017011e003a000c439000a128400a843f00a2005c007808700fe1f8c21a843d001a00ac23d807501122364437800b004a061499d80011ae60194103400b802a000c21c8017001e01fc3f789c1092e001421f8051094210f40158435001a01d446c886f011211ec3fd87e3010e005411580230d0a00440ca80210efa26a4005801305fa265408680392519004e002800f00560e8c1e28081142a3abc7a980431ea1002e00b800f0872001421f8051087a00ac2508435001a01d446c886f00460044010808700fe1fbc4e08769002a))) (q (ReplayFast.packedGroup 2 0x1fc40c80031fca015a001c00700a2000400f800d00fe20640014011801a0014000801f000e0144009801100ad004e0068001003e001c0288093073600b2008c029000725ec0018058801b009c0064007802e003c00380190019001e00b800700b2003c03f88190002007c22883490009001e2288017001e) (q (ReplayFast.packedGroup 1 0x1c0288001003e00440048003001e0014014897b013e0162002c057001a001423d800700a2000400f80291fc9000e006800508f6000400f800700a2) (ReplayFast.packedGroup 0 0xc00286b5000100163468000800716cc000c00b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34953 : (runProg 6 (evenMask 217) (s34953,get4 s34953 0) p34953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h16 h56 h63 h80 h92 h102 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s34953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3195 126),Z7529,(R u1 Z3 1)⟩,⟨Z569,(R (R Z4175 u56 56) u120 120),Z569,Z569⟩,⟨(R u92 Z1349 92),Z5083,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2193,(R (R Z6318 u16 16) u80 80),Z2193,Z2193⟩⟩,⟨⟨(R u65 Z130 65),Z3460,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z908,Z4430,Z908,Z908⟩,⟨(R u29 Z1505 29),Z5298,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6719,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z300,Z3689,Z300,Z300⟩,⟨(R u93 Z1082 93),Z4744,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z5566,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z460,Z3923,Z460,Z460⟩,⟨Z1193,(R (R Z4917 u56 56) u120 120),Z1193,Z1193⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z6034,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R u63 Z2805 63),(R (R Z7416 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z3306 126),Z7672,(R u65 Z28 65)⟩,⟨(R Z613 u80 80),Z4229,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1394 92),Z5115,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2237,Z6374,Z2237,Z2237⟩⟩,⟨⟨Z175,Z3506,Z175,Z175⟩,⟨Z967,(R (R Z4500 u56 56) u120 120),Z967,Z967⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5356,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2457 u16 16),(R (R Z6785 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u103 Z335 103),Z3733,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1118,Z4777,Z1118,Z1118⟩,⟨Z1821,Z5656,Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z496,Z4022,Z496,Z496⟩,⟨Z1215,Z4955,Z1215,Z1215⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6106,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7444 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z720 u80 80) u110 110),Z4275,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u92 Z1450 92),Z5150,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R Z2263 u60 60),Z6446,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z193,Z3572,Z193,Z193⟩,⟨Z999,Z4567,Z999,Z999⟩,⟨(R Z1628 u28 28),Z5421,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u49 Z2492 49),Z6850,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z363,Z3795,Z363,Z363⟩,⟨Z1139,Z4821,Z1139,Z1139⟩,⟨Z1837,Z5733,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z515,Z4082,Z515,Z515⟩,⟨(R Z1251 u120 120),Z4995,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R u126 Z2990 126),(R (R Z7464 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3415,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z830,Z4344,Z830,Z830⟩,⟨(R u29 Z1477 29),Z5235,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2287 124),Z6558,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R Z269 u38 38),Z3620,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1025,(R (R Z4677 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5469 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3847,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1169,Z4863,Z1169,Z1169⟩,⟨Z1859,Z5962,Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z547,Z4126,Z547,Z547⟩,⟨Z1315,(R (R Z5043 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2159,Z6258,Z2159,Z2159⟩,⟨(R u124 Z3083 124),(R (R Z7488 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u126 (R (R Z3207 u110 110) u125 125) 126),Z7551,(R u1 Z11 1)⟩,⟨(R (R Z588 u16 16) u28 28),Z4196,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1358,Z5090,Z1358,Z1358⟩,⟨Z2209,(R (R Z6330 u16 16) u80 80),Z2209,Z2209⟩⟩,⟨⟨Z158,Z3465,Z158,Z158⟩,⟨Z923,Z4451,Z923,Z923⟩,⟨(R u93 Z1529 93),Z5317,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6736,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z314,Z3708,Z314,Z314⟩,⟨Z1096,Z4753,Z1096,Z1096⟩,⟨(R u103 Z1797 103),(R (R Z5577 u56 56) u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2551 113),Z7082,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z475,Z3984,Z475,Z475⟩,⟨Z1198,Z4930,Z1198,Z1198⟩,⟨(R u103 Z2008 103),Z6050,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7420 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,Z7741,(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4235,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1403,Z5122,Z1403,Z1403⟩,⟨Z2241,Z6390,Z2241,Z2241⟩⟩,⟨⟨Z180,Z3530,Z180,Z180⟩,⟨Z980,Z4528,Z980,Z980⟩,⟨(R u29 Z1567 29),Z5368,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2461 u16 16),(R (R Z6790 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u103 Z342 103),Z3741,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1122,Z4793,Z1122,Z1122⟩,⟨Z1825,Z5665,Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z502,(R (R Z4033 u56 56) u120 120),Z502,Z502⟩,⟨Z1229,(R (R Z4962 u56 56) u120 120),Z1229,Z1229⟩,⟨(R (R (R Z2051 u38 38) u39 39) u56 56),Z6122,(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R (R Z2051 u38 38) u39 39) u56 56)⟩,⟨(R Z2971 u62 62),(R (R Z7449 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z741,(R (R Z4300 u56 56) u120 120),Z741,Z741⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5173,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨Z2270,Z6466,Z2270,Z2270⟩⟩,⟨⟨(R u1 Z201 1),Z3589,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1008,(R (R Z4576 u56 56) u120 120),Z1008,Z1008⟩,⟨(R (R Z1632 u16 16) u28 28),Z5431,(R (R Z1632 u16 16) u28 28),(R (R Z1632 u16 16) u28 28)⟩,⟨(R u49 Z2497 49),Z6864,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z372,Z3811,Z372,Z372⟩,⟨Z1144,Z4833,Z1144,Z1144⟩,⟨Z1847,(R (R Z5743 u56 56) u120 120),Z1847,Z1847⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7300 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z519,Z4095,Z519,Z519⟩,⟨(R u29 Z1255 29),Z5005,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6198,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 Z3016 63),(R (R Z7472 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3430,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4356 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1487 93),Z5248,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z6578,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u102 Z277 102),Z3637,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u92 Z1029 92),(R (R Z4693 u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1735 u38 38),(R (R Z5499 u56 56) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2518 113),Z6953,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3854,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1178,(R (R Z4890 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1863,Z5978,Z1863,Z1863⟩,⟨Z2734,(R (R Z7403 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z554,Z4142,Z554,Z554⟩,⟨(R Z1328 u28 28),Z5061,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2166,Z6278,Z2166,Z2166⟩,⟨(R u124 (R u92 Z3088 92) 124),Z7495,(R u124 (R u92 Z3088 92) 124),(R u124 (R u92 Z3088 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 (R Z3233 u61 61) 63),Z7556,(R u65 Z20 65)⟩,⟨(R u92 Z594 92),Z4211,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1376,Z5096,Z1376,Z1376⟩,⟨Z2215,(R (R Z6341 u16 16) u80 80),Z2215,Z2215⟩⟩,⟨⟨Z163,Z3491,Z163,Z163⟩,⟨Z933,Z4470,Z933,Z933⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5330,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6754,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3716,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1107,Z4761,Z1107,Z1107⟩,⟨(R u103 Z1808 103),(R (R Z5604 u56 56) u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2555 113),Z7089,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z482,Z3991,Z482,Z482⟩,⟨Z1202,Z4939,Z1202,Z1202⟩,⟨(R u103 Z2013 103),Z6070,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2921 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,Z7776,(R u1 Z37 1)⟩,⟨Z671,Z4254,Z671,Z671⟩,⟨(R u92 Z1441 92),Z5132,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2246,Z6410,Z2246,Z2246⟩⟩,⟨⟨Z185,Z3545,Z185,Z185⟩,⟨Z986,Z4535,Z986,Z986⟩,⟨(R u93 Z1581 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2478,Z6821,Z2478,Z2478⟩⟩,⟨⟨(R u103 Z346 103),Z3760,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1131,Z4800,Z1131,Z1131⟩,⟨Z1829,Z5688,Z1829,Z1829⟩,⟨(R u113 Z2602 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z506,Z4050,Z506,Z506⟩,⟨Z1235,Z4973,Z1235,Z1235⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6142,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u124 Z2976 124),(R (R Z7453 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z748 u16 16),Z4322,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z5183 u56 56) u120 120),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨Z2275,Z6482,Z2275,Z2275⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1017 92),Z4654,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u92 Z1650 92),Z5438,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u49 Z2505 49),Z6893,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z385,Z3818,Z385,Z385⟩,⟨Z1148,Z4844,Z1148,Z1148⟩,⟨Z1851,(R (R Z5775 u56 56) u120 120),Z1851,Z1851⟩,⟨(R (R Z2654 u56 56) u60 60),Z7307,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z536,Z4102,Z536,Z536⟩,⟨(R u93 Z1281 93),Z5014,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,Z6218,Z2136,Z2136⟩,⟨(R u124 Z3029 124),(R (R Z7478 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4382,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),Z5262,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z6614,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u102 Z286 102),Z3644,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u92 Z1033 92),Z4733,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u102 Z1750 102),(R (R Z5528 u56 56) u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2523 49),Z7039,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1182,Z4906,Z1182,Z1182⟩,⟨Z1867,Z5998,Z1867,Z1867⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R Z7407 u16 16) u80 80),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z559,Z4152,Z559,Z559⟩,⟨(R Z1333 u28 28),Z5067,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2177,(R (R Z6294 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u124 Z3092 124),Z7506,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3264,Z7612,(R u65 Z24 65)⟩,⟨(R u92 Z605 92),Z4215,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1383 u28 28),Z5108,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2224,Z6350,Z2224,Z2224⟩⟩,⟨⟨Z167,Z3498,Z167,Z167⟩,⟨Z957,Z4487,Z957,Z957⟩,⟨Z1553,Z5345,Z1553,Z1553⟩,⟨Z2440,(R (R Z6779 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R u103 Z330 103),Z3724,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1113,Z4769,Z1113,Z1113⟩,⟨Z1815,Z5632,Z1815,Z1815⟩,⟨Z2574,Z7110,Z2574,Z2574⟩⟩,⟨⟨Z488,Z4007,Z488,Z488⟩,⟨Z1207,Z4947,Z1207,Z1207⟩,⟨(R u103 Z2023 103),Z6086,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2942 u125 125),(R (R Z7430 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z695 u16 16),Z4262,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5141,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨Z2253,Z6426,Z2253,Z2253⟩⟩,⟨⟨Z189,Z3563,Z189,Z189⟩,⟨Z992,(R (R Z4540 u56 56) u120 120),Z992,Z992⟩,⟨(R u93 Z1593 93),Z5403,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6841,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z356,Z3765,Z356,Z356⟩,⟨Z1135,Z4815,Z1135,Z1135⟩,⟨Z1833,Z5710,Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z7209,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z510,Z4070,Z510,Z510⟩,⟨Z1244,Z4981,Z1244,Z1244⟩,⟨(R u103 Z2063 103),Z6158,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7459 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3385,Z88,Z88⟩,⟨(R Z772 u80 80),Z4330,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1469 29),Z5217,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2282 124),Z6538,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z255,Z3616,Z255,Z255⟩,⟨Z1021,(R (R Z4658 u56 56) u120 120),Z1021,Z1021⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z392,Z3830,Z392,Z392⟩,⟨Z1160,Z4854,Z1160,Z1160⟩,⟨Z1855,(R (R Z5843 u56 56) u120 120),Z1855,Z1855⟩,⟨(R u124 Z2674 124),Z7314,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z542,(R (R Z4108 u56 56) u120 120),Z542,Z542⟩,⟨(R u93 Z1293 93),Z5036,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z6238,Z2152,Z2152⟩,⟨(R Z3051 u127 127),(R (R Z7483 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z901,(R (R Z4407 u56 56) u120 120),Z901,Z901⟩,⟨Z1500,(R (R Z5273 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z6658,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z290,Z3651,Z290,Z290⟩,⟨Z1042,Z4738,Z1042,Z1042⟩,⟨Z1762,Z5537,Z1762,Z1762⟩,⟨(R u49 Z2527 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1187,Z4911,Z1187,Z1187⟩,⟨(R u102 Z1962 102),Z6018,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7411 u16 16) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z563,Z4168,Z563,Z563⟩,⟨(R u92 Z1344 92),Z5075,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2185 u110 110),(R (R Z6309 u16 16) u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7522,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3199 126),Z7532,(R u1 Z4 1)⟩,⟨Z574,(R (R Z4176 u56 56) u120 120),Z574,Z574⟩,⟨Z1350,(R (R Z5084 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2197,(R (R Z6321 u16 16) u80 80),Z2197,Z2197⟩⟩,⟨⟨Z139,Z3462,Z139,Z139⟩,⟨Z920,Z4442,Z920,Z920⟩,⟨(R u29 Z1506 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),Z6723,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z302,Z3690,Z302,Z302⟩,⟨(R u93 Z1083 93),Z4745,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z5567,Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z465,(R (R Z3959 u56 56) u120 120),Z465,Z465⟩,⟨Z1195,Z4922,Z1195,Z1195⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z6038,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7417 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3309 124),Z7733,(R u65 Z29 65)⟩,⟨Z618,Z4231,Z618,Z618⟩,⟨(R u92 Z1395 92),Z5117,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2238,Z6378,Z2238,Z2238⟩⟩,⟨⟨Z176,Z3512,Z176,Z176⟩,⟨Z968,Z4515,Z968,Z968⟩,⟨(R u29 Z1564 29),Z5358,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2458 u16 16),(R (R Z6786 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u103 Z336 103),Z3735,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1119,(R (R Z4780 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1822,Z5657,Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z497,Z4023,Z497,Z497⟩,⟨Z1218,Z4956,Z1218,Z1218⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z6110 u16 16) u80 80),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7445 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4276,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u92 Z1451 92),Z5152,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R Z2266 u60 60),Z6454,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z194,Z3574,Z194,Z194⟩,⟨Z1001,Z4568,Z1001,Z1001⟩,⟨(R (R Z1629 u16 16) u28 28),Z5424,(R (R Z1629 u16 16) u28 28),(R (R Z1629 u16 16) u28 28)⟩,⟨(R u49 Z2493 49),Z6853,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z365,Z3797,Z365,Z365⟩,⟨Z1140,(R (R Z4822 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1838,(R (R Z5734 u56 56) u120 120),Z1838,Z1838⟩,⟨Z2626,(R (R Z7295 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z516,Z4083,Z516,Z516⟩,⟨(R Z1252 u120 120),Z4997,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u45 Z2084 45),Z6182,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z2991 126),(R (R Z7466 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4345,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5236,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 Z2288 124),Z6562,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R Z270 u38 38),Z3632,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u92 Z1026 92),(R (R Z4678 u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1712,Z5488,Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z6949,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z402,Z3848,Z402,Z402⟩,⟨Z1172,(R (R Z4864 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1860,Z5966,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z548,Z4130,Z548,Z548⟩,⟨Z1316,(R (R Z5047 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2160,Z6262,Z2160,Z2160⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7491,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 (R (R Z3208 u110 110) u125 125) 126),Z7553,(R u1 Z12 1)⟩,⟨(R (R Z590 u16 16) u28 28),Z4198,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1360,Z5091,Z1360,Z1360⟩,⟨Z2210,(R (R Z6333 u16 16) u80 80),Z2210,Z2210⟩⟩,⟨⟨Z159,Z3467,Z159,Z159⟩,⟨Z930,(R (R Z4454 u56 56) u120 120),Z930,Z930⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5320,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2409 109),Z6740,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z317,Z3710,Z317,Z317⟩,⟨Z1098,Z4755,Z1098,Z1098⟩,⟨(R u103 Z1798 103),Z5593,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2552 113),Z7085,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z476,Z3986,Z476,Z476⟩,⟨Z1199,Z4931,Z1199,Z1199⟩,⟨(R u103 Z2009 103),Z6054,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2895 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,Z7748,(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4238 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,(R (R Z5123 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2242,Z6394,Z2242,Z2242⟩⟩,⟨⟨Z182,Z3531,Z182,Z182⟩,⟨Z983,Z4531,Z983,Z983⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5369 u56 56) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2466,(R (R Z6791 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z343,Z3756,Z343,Z343⟩,⟨Z1124,Z4794,Z1124,Z1124⟩,⟨Z1826,Z5666,Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z503,(R (R Z4034 u56 56) u120 120),Z503,Z503⟩,⟨Z1230,Z4968,Z1230,Z1230⟩,⟨(R (R Z2052 u38 38) u39 39),Z6130,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7450 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z745 u16 16),Z4314,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5174 u56 56) u120 120),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u124 Z2271 124),Z6470,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3591,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1010 u28 28),Z4649,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u92 Z1637 92),Z5432,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2499 49),Z6865,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z380,Z3813,Z380,Z380⟩,⟨Z1145,(R (R Z4834 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1848,Z5768,Z1848,Z1848⟩,⟨(R Z2651 u56 56),(R (R Z7303 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z522,Z4096,Z522,Z522⟩,⟨(R u29 Z1260 29),Z5006,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2121 109),Z6202,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z3018 63),(R (R Z7473 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4370,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),Z5253,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),Z6586,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z281,Z3639,Z281,Z281⟩,⟨(R u92 Z1030 92),(R (R Z4694 u56 56) u120 120),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1736,Z5516,Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z6957,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z406,Z3855,Z406,Z406⟩,⟨Z1179,(R (R Z4894 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1864,Z5982,Z1864,Z1864⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R Z7404 u16 16) u80 80),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z555,Z4143,Z555,Z555⟩,⟨(R Z1329 u28 28),Z5062,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2170,Z6282,Z2170,Z2170⟩,⟨(R u124 Z3089 124),Z7502,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R Z3234 u61 61) 63),Z7570,(R u65 Z21 65)⟩,⟨(R u92 Z599 92),Z4212,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1380,Z5097,Z1380,Z1380⟩,⟨Z2217,(R (R Z6342 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z164,Z3493,Z164,Z164⟩,⟨Z934,Z4471,Z934,Z934⟩,⟨(R u93 Z1534 93),Z5334,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6755,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3718,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1108,Z4763,Z1108,Z1108⟩,⟨(R u103 Z1809 103),Z5610,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2556 113),Z7092,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z483,Z3994,Z483,Z483⟩,⟨Z1203,Z4942,Z1203,Z1203⟩,⟨(R u103 Z2020 103),Z6074,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2927 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,Z7777,(R u1 Z38 1)⟩,⟨(R Z692 u16 16),Z4256,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u92 Z1442 92),Z5133,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2247,Z6414,Z2247,Z2247⟩⟩,⟨⟨Z186,Z3546,Z186,Z186⟩,⟨Z988,(R (R Z4537 u56 56) u120 120),Z988,Z988⟩,⟨(R u93 Z1582 93),Z5397,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u110 110),Z6822,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z347,Z3762,Z347,Z347⟩,⟨Z1132,Z4803,Z1132,Z1132⟩,⟨Z1830,(R (R Z5689 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z507,Z4052,Z507,Z507⟩,⟨Z1238,Z4974,Z1238,Z1238⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6146,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u126 Z2979 126),(R (R Z7454 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z767,Z4325,Z767,Z767⟩,⟨(R u124 (R u92 Z1459 92) 124),Z5198,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u124 Z2276 124),Z6486,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R Z244 u101 101),Z3613,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1018,Z4655,Z1018,Z1018⟩,⟨(R Z1656 u80 80),(R (R Z5439 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2506 113),Z6894,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z386,Z3821,Z386,Z386⟩,⟨Z1154,(R (R Z4845 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1852,(R (R Z5779 u56 56) u120 120),Z1852,Z1852⟩,⟨(R u124 Z2662 124),Z7308,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z538,(R (R Z4105 u56 56) u120 120),Z538,Z538⟩,⟨(R u93 Z1286 93),Z5015,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2148,Z6222,Z2148,Z2148⟩,⟨(R u124 Z3033 124),(R (R Z7479 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z883,Z4402,Z883,Z883⟩,⟨(R u93 Z1494 93),Z5263,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6630,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z287,Z3645,Z287,Z287⟩,⟨Z1034,Z4734,Z1034,Z1034⟩,⟨(R u102 Z1751 102),Z5532,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2524 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1183,Z4908,Z1183,Z1183⟩,⟨Z1869,Z6002,Z1869,Z1869⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R Z7408 u16 16) u80 80),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z560,Z4162,Z560,Z560⟩,⟨(R u92 Z1335 92),Z5068,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2182,(R (R Z6298 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7509,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3274 63),Z7660,(R u65 Z25 65)⟩,⟨Z606,Z4216,Z606,Z606⟩,⟨(R u92 Z1388 92),Z5109,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2230,Z6354,Z2230,Z2230⟩⟩,⟨⟨Z172,Z3500,Z172,Z172⟩,⟨Z959,Z4494,Z959,Z959⟩,⟨(R u29 Z1554 29),Z5347,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2446,(R (R Z6780 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z332,Z3726,Z332,Z332⟩,⟨Z1114,Z4770,Z1114,Z1114⟩,⟨Z1818,(R (R Z5634 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2575,Z7111,Z2575,Z2575⟩⟩,⟨⟨Z489,Z4008,Z489,Z489⟩,⟨Z1209,(R (R Z4948 u56 56) u120 120),Z1209,Z1209⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6090,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2946,(R (R Z7431 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z696,Z4266,Z696,Z696⟩,⟨(R u92 Z1447 92),Z5142,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2255,Z6434,Z2255,Z2255⟩⟩,⟨⟨Z190,Z3564,Z190,Z190⟩,⟨Z993,Z4562,Z993,Z993⟩,⟨(R Z1604 u127 127),(R (R Z5404 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6842,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨Z357,Z3773,Z357,Z357⟩,⟨Z1136,Z4816,Z1136,Z1136⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z7212,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z511,Z4075,Z511,Z511⟩,⟨Z1248,Z4984,Z1248,Z1248⟩,⟨(R u103 Z2065 103),Z6162,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z2986 124),(R (R Z7460 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3390,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z773 u80 80),Z4332,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2283,Z6542,Z2283,Z2283⟩⟩,⟨⟨Z261,Z3617,Z261,Z261⟩,⟨Z1022,(R (R Z4659 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z395,Z3842,Z395,Z395⟩,⟨Z1161,(R (R Z4855 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1856,(R (R Z5853 u56 56) u120 120),Z1856,Z1856⟩,⟨(R Z2677 u120 120),Z7316,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z543,Z4122,Z543,Z543⟩,⟨(R u93 Z1299 93),Z5037,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,Z6242,Z2156,Z2156⟩,⟨(R u124 Z3079 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z904,(R (R Z4408 u56 56) u120 120),Z904,Z904⟩,⟨(R u29 Z1501 29),Z5292,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6662,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u102 Z291 102),Z3666,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u29 Z1044 29),Z4739,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,(R (R Z5538 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3883,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1190,Z4914,Z1190,Z1190⟩,⟨(R u102 Z1963 102),Z6022,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R Z7413 u16 16) u80 80),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z564,Z4170,Z564,Z564⟩,⟨(R u92 Z1345 92),Z5076,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2187 u110 110),(R (R Z6310 u16 16) u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7524,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 (R (R Z3205 u110 110) u125 125) 126),Z7533,(R u1 Z5 1)⟩,⟨Z580,Z4190,Z580,Z580⟩,⟨Z1352,Z5088,Z1352,Z1352⟩,⟨Z2198,(R (R Z6322 u16 16) u80 80),Z2198,Z2198⟩⟩,⟨⟨Z141,Z3463,Z141,Z141⟩,⟨Z921,Z4443,Z921,Z921⟩,⟨(R u29 Z1508 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6724,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z305,Z3691,Z305,Z305⟩,⟨Z1091,(R (R Z4747 u56 56) u120 120),Z1091,Z1091⟩,⟨(R Z1791 u39 39),(R (R Z5568 u56 56) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z471,Z3974,Z471,Z471⟩,⟨Z1196,Z4926,Z1196,Z1196⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R Z6042 u16 16) u80 80),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u103 Z2829 103),(R (R Z7418 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,Z7734,(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4232,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u92 Z1396 92),Z5120,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨Z2239,Z6382,Z2239,Z2239⟩⟩,⟨⟨Z177,Z3527,Z177,Z177⟩,⟨Z972,Z4516,Z972,Z972⟩,⟨(R u29 Z1565 29),(R (R Z5359 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2459 u16 16),(R (R Z6787 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z340,Z3737,Z340,Z340⟩,⟨Z1120,Z4785,Z1120,Z1120⟩,⟨Z1823,Z5658,Z1823,Z1823⟩,⟨(R u49 Z2586 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z498,Z4024,Z498,Z498⟩,⟨(R Z1224 u56 56),Z4959,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2030,Z6114,Z2030,Z2030⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7446 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z722 u110 110),Z4294,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5153 u56 56) u120 120),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R Z2267 u60 60),Z6458,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1002,(R (R Z4574 u56 56) u120 120),Z1002,Z1002⟩,⟨(R Z1630 u16 16),Z5426,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2495 49),Z6856,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z366,Z3799,Z366,Z366⟩,⟨Z1142,Z4827,Z1142,Z1142⟩,⟨Z1845,Z5738,Z1845,Z1845⟩,⟨Z2628,(R (R Z7298 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z517,Z4084,Z517,Z517⟩,⟨(R Z1253 u120 120),(R (R Z4998 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 Z2110 109),Z6186,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,(R (R Z7467 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3422,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4353 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1484 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2290,Z6570,Z2290,Z2290⟩⟩,⟨⟨Z275,Z3633,Z275,Z275⟩,⟨Z1027,(R (R Z4679 u56 56) u120 120),Z1027,Z1027⟩,⟨(R Z1733 u38 38),(R (R Z5490 u56 56) u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2516 113),Z6951,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3849,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1175,Z4884,Z1175,Z1175⟩,⟨Z1861,(R (R Z5970 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2720 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z550,Z4134,Z550,Z550⟩,⟨Z1325,Z5058,Z1325,Z1325⟩,⟨Z2162,Z6266,Z2162,Z2162⟩,⟨(R u124 Z3086 124),Z7492,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R (R Z3209 u110 110) u125 125) 126),Z7554,(R u1 Z18 1)⟩,⟨(R (R Z591 u16 16) u28 28),Z4206,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1374,Z5092,Z1374,Z1374⟩,⟨Z2211,(R (R Z6334 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨Z160,Z3488,Z160,Z160⟩,⟨Z931,(R (R Z4455 u56 56) u120 120),Z931,Z931⟩,⟨(R u93 Z1531 93),Z5322,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6741,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z321,Z3713,Z321,Z321⟩,⟨Z1101,Z4756,Z1101,Z1101⟩,⟨Z1799,(R (R Z5594 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2553 113),Z7086,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z478,Z3988,Z478,Z478⟩,⟨Z1200,Z4932,Z1200,Z1200⟩,⟨(R u103 Z2010 103),Z6062,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u49 Z2902 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z35,Z3321,Z7750,Z35⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4239 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1412,Z5127,Z1412,Z1412⟩,⟨Z2243,Z6398,Z2243,Z2243⟩⟩,⟨⟨Z183,Z3536,Z183,Z183⟩,⟨Z984,Z4532,Z984,Z984⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5375,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2467,(R (R Z6792 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u103 Z344 103),Z3758,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1125,(R (R Z4795 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1827,(R (R Z5668 u56 56) u120 120),Z1827,Z1827⟩,⟨(R u49 Z2590 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z504,(R (R Z4035 u56 56) u120 120),Z504,Z504⟩,⟨Z1232,Z4969,Z1232,Z1232⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),Z6134,(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7451 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z746 u16 16),Z4316,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1456 92),Z5178,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨Z2272,Z6474,Z2272,Z2272⟩⟩,⟨⟨(R u65 Z221 65),Z3593,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1014 u28 28),Z4651,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1641,Z5436,Z1641,Z1641⟩,⟨(R u49 Z2500 49),Z6868,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z382,Z3814,Z382,Z382⟩,⟨Z1146,Z4842,Z1146,Z1146⟩,⟨Z1849,Z5769,Z1849,Z1849⟩,⟨(R Z2652 u60 60),(R (R Z7305 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z524,Z4099,Z524,Z524⟩,⟨(R u29 Z1261 29),Z5007,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2122 109),Z6206,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3023 u60 60),(R (R Z7475 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3433,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4374,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6602,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u102 Z282 102),Z3641,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1031,(R (R Z4695 u56 56) u120 120),Z1031,Z1031⟩,⟨(R Z1737 u38 38),(R (R Z5517 u56 56) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2521 113),Z6974,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1180,Z4904,Z1180,Z1180⟩,⟨Z1865,Z5990,Z1865,Z1865⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7405 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z557,Z4146,Z557,Z557⟩,⟨(R Z1330 u28 28),Z5063,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2171,Z6286,Z2171,Z2171⟩,⟨(R u124 Z3090 124),Z7503,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 (R Z3235 u61 61) 63),Z7571,(R u65 Z22 65)⟩,⟨Z600,Z4213,Z600,Z600⟩,⟨(R Z1381 u28 28),(R (R Z5098 u56 56) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2220,(R (R Z6345 u16 16) u80 80),Z2220,Z2220⟩⟩,⟨⟨Z165,Z3495,Z165,Z165⟩,⟨Z936,Z4474,Z936,Z936⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5335,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6758,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z328,Z3719,Z328,Z328⟩,⟨Z1111,(R (R Z4764 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u103 Z1810 103),Z5612,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2557 113),Z7093,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z485,Z3996,Z485,Z485⟩,⟨Z1204,Z4945,Z1204,Z1204⟩,⟨(R u103 Z2021 103),Z6078,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2928 113),(R (R Z7427 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3326,Z7820,(R u1 Z39 1)⟩,⟨(R Z693 u16 16),Z4258,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5134 u56 56) u120 120),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨Z2249,Z6418,Z2249,Z2249⟩⟩,⟨⟨Z187,Z3547,Z187,Z187⟩,⟨Z989,(R (R Z4538 u56 56) u120 120),Z989,Z989⟩,⟨(R u93 Z1590 93),Z5398,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6839,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z353,Z3763,Z353,Z353⟩,⟨Z1133,Z4806,Z1133,Z1133⟩,⟨Z1831,(R (R Z5694 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z508,Z4062,Z508,Z508⟩,⟨Z1239,(R (R Z4975 u56 56) u120 120),Z1239,Z1239⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6150,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7455 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z768,Z4326,Z768,Z768⟩,⟨(R u92 Z1460 92),(R (R Z5204 u56 56) u120 120),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u124 Z2278 124),Z6490,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z247,Z3614,Z247,Z247⟩,⟨Z1019,Z4656,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5447,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z389,Z3823,Z389,Z389⟩,⟨Z1155,Z4849,Z1155,Z1155⟩,⟨Z1853,Z5838,Z1853,Z1853⟩,⟨(R u124 Z2663 124),Z7310,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z539,(R (R Z4106 u56 56) u120 120),Z539,Z539⟩,⟨(R u93 Z1287 93),Z5016,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z6226,Z2150,Z2150⟩,⟨(R u124 Z3034 124),(R (R Z7481 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z894,(R (R Z4405 u56 56) u120 120),Z894,Z894⟩,⟨(R u93 Z1496 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z6638,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩⟩,⟨⟨(R u102 Z288 102),Z3647,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u92 Z1035 92),Z4735,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u102 Z1755 102),Z5535,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2525 49),Z7054,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3880,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1184,Z4909,Z1184,Z1184⟩,⟨Z1870,Z6006,Z1870,Z1870⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (R Z7409 u16 16) u80 80),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z561,Z4164,Z561,Z561⟩,⟨Z1341,(R (R Z5069 u56 56) u120 120),Z1341,Z1341⟩,⟨(R Z2183 u110 110),(R (R Z6301 u16 16) u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7510,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 (R u124 Z3302 124) 126),Z7661,(R u65 Z26 65)⟩,⟨(R u92 Z607 92),Z4226,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1389 92),Z5110,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2235,Z6362,Z2235,Z2235⟩⟩,⟨⟨Z173,Z3501,Z173,Z173⟩,⟨Z960,Z4495,Z960,Z960⟩,⟨(R u29 Z1555 29),(R (R Z5348 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2452,(R (R Z6781 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨(R u103 Z333 103),Z3729,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1116,Z4771,Z1116,Z1116⟩,⟨Z1819,(R (R Z5639 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2576 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z491,Z4010,Z491,Z491⟩,⟨Z1212,Z4953,Z1212,Z1212⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6094,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2956,(R (R Z7432 u16 16) u80 80),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z714,Z4270,Z714,Z714⟩,⟨(R u124 (R u92 Z1448 92) 124),Z5143,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨Z2257,Z6438,Z2257,Z2257⟩⟩,⟨⟨Z191,Z3566,Z191,Z191⟩,⟨Z995,Z4563,Z995,Z995⟩,⟨Z1606,(R (R Z5408 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6848,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z359,Z3793,Z359,Z359⟩,⟨Z1137,Z4819,Z1137,Z1137⟩,⟨Z1835,(R (R Z5713 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z7213,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,⟨(R Z1249 u120 120),(R (R Z4987 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u102 Z2069 102),Z6170,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u124 Z2988 124),(R (R Z7461 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3412,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z774 u80 80),Z4342,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1473 29),Z5224,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2284 124),Z6546,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z264,Z3618,Z264,Z264⟩,⟨(R u92 Z1023 92),(R (R Z4660 u56 56) u120 120),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z398,Z3843,Z398,Z398⟩,⟨Z1166,Z4861,Z1166,Z1166⟩,⟨Z1857,Z5954,Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z7317,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z544,Z4123,Z544,Z544⟩,⟨Z1304,(R (R Z5038 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2157,Z6246,Z2157,Z2157⟩,⟨(R u124 Z3080 124),(R (R Z7485 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z906,Z4422,Z906,Z906⟩,⟨(R u29 Z1502 29),Z5293,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z6666,Z2382,Z2382⟩⟩,⟨⟨(R u102 Z293 102),Z3668,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1070 93),Z4740,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1786 u39 39),Z5544,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2529 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨Z1191,Z4915,Z1191,Z1191⟩,⟨(R u102 Z1966 102),Z6026,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2787,(R (R Z7414 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z565,Z4171,Z565,Z565⟩,⟨(R u92 Z1347 92),Z5077,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2188 u110 110),(R (R Z6313 u16 16) u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7525,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 (R Z3206 u125 125) 126),Z7546,(R u1 Z8 1)⟩,⟨(R (R Z586 u16 16) u28 28),Z4194,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1353,Z5089,Z1353,Z1353⟩,⟨Z2199,(R (R Z6326 u16 16) u80 80),Z2199,Z2199⟩⟩,⟨⟨Z156,Z3464,Z156,Z156⟩,⟨Z922,Z4450,Z922,Z922⟩,⟨(R u93 Z1528 93),Z5313,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z308,Z3707,Z308,Z308⟩,⟨Z1095,Z4751,Z1095,Z1095⟩,⟨(R u103 Z1796 103),(R (R Z5573 u56 56) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2550 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z472,Z3978,Z472,Z472⟩,⟨Z1197,Z4927,Z1197,Z1197⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6046,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u103 Z2832 103),(R (R Z7419 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,Z7735,(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4234,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1400,Z5121,Z1400,Z1400⟩,⟨Z2240,Z6386,Z2240,Z2240⟩⟩,⟨⟨Z179,Z3528,Z179,Z179⟩,⟨Z979,Z4526,Z979,Z979⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5367,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2460 u16 16),(R (R Z6789 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u103 Z341 103),Z3739,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1121,Z4789,Z1121,Z1121⟩,⟨Z1824,(R (R Z5659 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u49 Z2587 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z500,Z4031,Z500,Z500⟩,⟨Z1228,Z4961,Z1228,Z1228⟩,⟨Z2048,Z6118,Z2048,Z2048⟩,⟨(R Z2970 u60 60),(R (R Z7447 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z724,(R (R Z4298 u56 56) u120 120),Z724,Z724⟩,⟨(R u92 Z1453 92),Z5172,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R Z2268 u60 60),Z6462,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3578,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1005,(R (R Z4575 u56 56) u120 120),Z1005,Z1005⟩,⟨(R (R Z1631 u16 16) u28 28),(R (R Z5427 u56 56) u120 120),(R (R Z1631 u16 16) u28 28),(R (R Z1631 u16 16) u28 28)⟩,⟨(R u49 Z2496 49),Z6863,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z369,Z3800,Z369,Z369⟩,⟨Z1143,Z4831,Z1143,Z1143⟩,⟨Z1846,(R (R Z5739 u56 56) u120 120),Z1846,Z1846⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7299 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z518,Z4094,Z518,Z518⟩,⟨Z1254,Z5002,Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z6194,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z3011 63),(R (R Z7468 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3427,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4354 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1486 93),Z5247,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z6574,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z276,Z3635,Z276,Z276⟩,⟨Z1028,(R (R Z4680 u56 56) u120 120),Z1028,Z1028⟩,⟨(R Z1734 u38 38),(R (R Z5495 u56 56) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2517 113),Z6952,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3852,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1177,(R (R Z4885 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1862,Z5974,Z1862,Z1862⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z7402 u16 16) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z551,Z4138,Z551,Z551⟩,⟨Z1327,Z5060,Z1327,Z1327⟩,⟨Z2164,Z6270,Z2164,Z2164⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7494,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3216 63),Z7555,(R u65 Z19 65)⟩,⟨Z593,Z4210,Z593,Z593⟩,⟨Z1375,Z5095,Z1375,Z1375⟩,⟨Z2212,(R (R Z6338 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z162,Z3489,Z162,Z162⟩,⟨Z932,(R (R Z4456 u56 56) u120 120),Z932,Z932⟩,⟨(R u93 Z1532 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3715,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1102,Z4757,Z1102,Z1102⟩,⟨Z1800,Z5603,Z1800,Z1800⟩,⟨(R u113 Z2554 113),Z7088,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z481,Z3990,Z481,Z481⟩,⟨Z1201,(R (R Z4933 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u103 Z2011 103),Z6066,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u49 Z2907 49),(R (R Z7424 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,Z7769,(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4240 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u92 Z1440 92),Z5131,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2244,Z6402,Z2244,Z2244⟩⟩,⟨⟨Z184,Z3540,Z184,Z184⟩,⟨Z985,Z4534,Z985,Z985⟩,⟨(R u93 Z1580 93),Z5376,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2469,Z6794,Z2469,Z2469⟩⟩,⟨⟨(R u103 Z345 103),Z3759,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1128,Z4799,Z1128,Z1128⟩,⟨Z1828,Z5687,Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z505,(R (R Z4036 u56 56) u120 120),Z505,Z505⟩,⟨Z1233,Z4972,Z1233,Z1233⟩,⟨(R (R Z2055 u39 39) u56 56),Z6138,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u124 Z2975 124),(R (R Z7452 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z747 u16 16),Z4318,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u124 (R u92 Z1457 92) 124),(R (R Z5179 u56 56) u120 120),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u124 Z2274 124),Z6478,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3594,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1016,Z4652,Z1016,Z1016⟩,⟨(R u92 Z1643 92),Z5437,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u49 Z2502 49),Z6889,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z383,Z3816,Z383,Z383⟩,⟨Z1147,Z4843,Z1147,Z1147⟩,⟨Z1850,(R (R Z5770 u56 56) u120 120),Z1850,Z1850⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7306 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z531,Z4100,Z531,Z531⟩,⟨(R u29 Z1273 29),(R (R Z5008 u56 56) u120 120),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2133,Z6210,Z2133,Z2133⟩,⟨(R u124 Z3028 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4378,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1491 93),Z5261,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6606,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z285,Z3642,Z285,Z285⟩,⟨(R u92 Z1032 92),(R (R Z4696 u56 56) u120 120),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u102 Z1749 102),Z5521,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2522,Z6975,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1181,Z4905,Z1181,Z1181⟩,⟨Z1866,Z5994,Z1866,Z1866⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7406 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z558,Z4150,Z558,Z558⟩,⟨Z1332,Z5066,Z1332,Z1332⟩,⟨Z2176,(R (R Z6293 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7505,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 (R Z3237 u61 61) 63),Z7606,(R u65 Z23 65)⟩,⟨(R u92 Z601 92),Z4214,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R Z1382 u28 28),Z5104,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2223,(R (R Z6346 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨Z166,Z3496,Z166,Z166⟩,⟨Z941,Z4486,Z941,Z941⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5336 u56 56) u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2435,(R (R Z6764 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z329,Z3722,Z329,Z329⟩,⟨Z1112,Z4768,Z1112,Z1112⟩,⟨Z1811,(R (R Z5613 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2558 113),Z7094,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z486,Z3998,Z486,Z486⟩,⟨Z1206,Z4946,Z1206,Z1206⟩,⟨(R u103 Z2022 103),Z6082,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2939 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,Z7822,(R u1 Z40 1)⟩,⟨(R Z694 u16 16),Z4260,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1444 92),Z5138,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2251,Z6422,Z2251,Z2251⟩⟩,⟨⟨Z188,Z3550,Z188,Z188⟩,⟨Z990,(R (R Z4539 u56 56) u120 120),Z990,Z990⟩,⟨(R u93 Z1591 93),(R (R Z5399 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6840,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z354,Z3764,Z354,Z354⟩,⟨Z1134,(R (R Z4809 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1832,(R (R Z5698 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z7203,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z509,Z4066,Z509,Z509⟩,⟨Z1241,Z4980,Z1241,Z1241⟩,⟨(R u103 Z2061 103),Z6154,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z7457 u16 16) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨Z87,Z3384,Z87,Z87⟩,⟨(R Z771 u80 80),Z4328,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1468 29),Z5209,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2280 124),Z6534,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z249,Z3615,Z249,Z249⟩,⟨(R u92 Z1020 92),(R (R Z4657 u56 56) u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5450 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z6918,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z391,Z3824,Z391,Z391⟩,⟨Z1158,Z4852,Z1158,Z1158⟩,⟨Z1854,(R (R Z5839 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u124 Z2668 124),Z7311,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z541,(R (R Z4107 u56 56) u120 120),Z541,Z541⟩,⟨(R u93 Z1292 93),(R (R Z5017 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,(R (R Z6234 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 Z3035 124),(R (R Z7482 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3452,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z900,(R (R Z4406 u56 56) u120 120),Z900,Z900⟩,⟨(R (R u93 Z1499 93) u125 125),Z5271,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2330 45),Z6642,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u102 Z289 102),Z3649,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1038,Z4737,Z1038,Z1038⟩,⟨(R u102 Z1756 102),Z5536,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2526 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1186,Z4910,Z1186,Z1186⟩,⟨(R (R Z1894 u38 38) u39 39),Z6014,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2770 102),(R (R Z7410 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z562,Z4165,Z562,Z562⟩,⟨Z1343,Z5073,Z1343,Z1343⟩,⟨(R Z2184 u110 110),(R (R Z6302 u16 16) u80 80),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 Z3095 124),Z7511,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 (R u124 Z3303 124) 126),Z7667,(R u65 Z27 65)⟩,⟨(R u92 Z611 92),Z4227,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1391 92),(R (R Z5111 u56 56) u120 120),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2236,Z6366,Z2236,Z2236⟩⟩,⟨⟨Z174,Z3505,Z174,Z174⟩,⟨Z962,(R (R Z4498 u56 56) u120 120),Z962,Z962⟩,⟨(R u29 Z1556 29),Z5353,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2456,(R (R Z6783 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨Z334,Z3732,Z334,Z334⟩,⟨Z1117,Z4774,Z1117,Z1117⟩,⟨Z1820,(R (R Z5643 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u49 Z2577 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z492,Z4012,Z492,Z492⟩,⟨Z1213,Z4954,Z1213,Z1213⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6102,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2966,(R (R Z7433 u16 16) u80 80),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z719 u80 80) u110 110),Z4274,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5144 u56 56) u120 120),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2260,Z6442,Z2260,Z2260⟩⟩,⟨⟨Z192,Z3569,Z192,Z192⟩,⟨Z996,Z4564,Z996,Z996⟩,⟨(R (R Z1627 u16 16) u28 28),Z5420,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2491 49),Z6849,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z360,Z3794,Z360,Z360⟩,⟨Z1138,Z4820,Z1138,Z1138⟩,⟨Z1836,Z5732,Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z7277,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z513,Z4080,Z513,Z513⟩,⟨(R Z1250 u120 120),Z4991,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u102 Z2071 102),(R (R Z6174 u16 16) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z2989 126),(R (R Z7462 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z776,Z4343,Z776,Z776⟩,⟨(R u29 Z1474 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2285 124),Z6554,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z268,Z3619,Z268,Z268⟩,⟨(R u92 Z1024 92),Z4676,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5460 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3845,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1167,Z4862,Z1167,Z1167⟩,⟨Z1858,Z5958,Z1858,Z1858⟩,⟨(R u49 Z2693 49),Z7336,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z545,Z4124,Z545,Z545⟩,⟨Z1307,Z5042,Z1307,Z1307⟩,⟨Z2158,Z6254,Z2158,Z2158⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R Z7486 u16 16) u80 80),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z907,Z4426,Z907,Z907⟩,⟨(R u29 Z1503 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),Z6713,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z294,Z3670,Z294,Z294⟩,⟨(R u93 Z1076 93),Z4741,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1787 u39 39),(R (R Z5547 u56 56) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2530 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨Z1192,Z4916,Z1192,Z1192⟩,⟨(R u102 Z1969 102),Z6030,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2802 63),(R (R Z7415 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z567,(R (R Z4174 u56 56) u120 120),Z567,Z567⟩,⟨(R u92 Z1348 92),Z5081,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2189,(R (R Z6314 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3099 124),Z7527,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34953 ok34953)
