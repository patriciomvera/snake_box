import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s40908 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7584211053) (lf 1044913185855242254) (lf 57349)) (node (lf 122058542669974) (lf 3539287) (lf 891813885987192880) (lf 122058542669974)) (node (lf 106115288719529) (lf 9298023787849274884120) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038939215151126) (lf 9298167925027583557696) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 13356032135) (lf 7986913337) (lf 6125057705276382412822) (lf 13356032135)) (node (lf 26940786647049) (lf 878307490654584856) (lf 7969885260326791331908) (lf 26940786647049)) (node (lf 35738221944865) (lf 1008893184392675358) (lf 35738221944865) (lf 35738221944865)) (node (lf 1810635) (lf 8707493781512778776584) (lf 1810635) (lf 1810635))) (node (node (lf 14026907785) (lf 3391755) (lf 108856349163552) (lf 14026907785)) (node (lf 34637770711055) (lf 864791188510081078) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933703852041) (lf 9297978762848117375020) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990885) (lf 1071931485487235080) (lf 1990885) (lf 1990885))) (node (node (lf 6715326495144419672198) (lf 3473717) (lf 8707745998485074772004) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 1080987068958376032) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716465226540220488) (lf 8265006135112823734324) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1080992019110461608) (lf 882782497342357516) (lf 1080992019110461608) (lf 1080992019110461608)))) (node (node (node (lf 1597575) (lf 111225344864161882050265136) (lf 9002983963562884136974) (lf 1597575)) (node (lf 1466531) (lf 3539303) (lf 972886377069330480) (lf 1466531)) (node (lf 516147) (lf 9298239960631389061144) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 9298113888429124780108) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 11342651529) (lf 7047159865) (lf 936831191234248726) (lf 11342651529)) (node (lf 101716168319113) (lf 918821190502998046) (lf 8707908145663846449220) (lf 101716168319113)) (node (lf 1630403) (lf 8264916056523206393896) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 7305577260705321746440) (lf 14832804045) (lf 14832804045))) (node (node (lf 46732801122323) (lf 3277077) (lf 1044942872669356064) (lf 46732801122323)) (node (lf 8781505959233624260750) (lf 954870336271843392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 9298077842039919706156) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852597349) (lf 8781532959386884407304) (lf 7852597349) (lf 7852597349))) (node (node (lf 48932092846103) (lf 3506491) (lf 8707836070477622345764) (lf 48932092846103)) (node (lf 93694038668630720082395158) (lf 6346436649659320827928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 864791189248278582) (lf 14295916691) (lf 14295916691)) (node (lf 1941613) (lf 8560181039900245147660) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4630683653) (lf 16577880275) (lf 738671705970737172) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 3342703) (lf 1071984262045827120) (lf 8412526037914533249156)) (node (lf 4094074925) (lf 8264925058224903012382) (lf 4094074925) (lf 4094074925)) (node (lf 53332287332425) (lf 9298240000213807661152) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1207006484530044932) (lf 16510730430) (lf 9002902903167637831702) (lf 1207006484530044932)) (node (lf 15772016811) (lf 1080956280485314600) (lf 8707908146763358076998) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 864783492264230952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827031) (lf 891787497707929608) (lf 1827031) (lf 1827031))) (node (node (lf 117110136316053) (lf 3178789) (lf 1071986461069115424) (lf 117110136316053)) (node (lf 11216124835161333661736) (lf 123158389325896) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 121509793800333) (lf 819750794525327406) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547845) (lf 8781623031379431981064) (lf 16443547845) (lf 16443547845))) (node (node (lf 101715094462601) (lf 3260743) (lf 1044926379994775590) (lf 101715094462601)) (node (lf 135801968320663) (lf 6715398552731947221016) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974708232082422267924) (lf 8855392018564662329398) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104396091621) (lf 8707538820807587446798) (lf 139104396091621) (lf 139104396091621)))) (node (node (node (lf 4764803079) (lf 1135041812513980596) (lf 8560172037099036901396) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 3383707) (lf 9002902921859335503928) (lf 8486322024707362447522)) (node (lf 4362592287) (lf 864777995108745246) (lf 4362592287) (lf 4362592287)) (node (lf 1008925627905638552) (lf 936838887815544859) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 43432789794827) (lf 3195139) (lf 891802890870751264) (lf 43432789794827)) (node (lf 103915460010125) (lf 864786796906020910) (lf 8707908156658962727000) (lf 103915460010125)) (node (lf 48933166964805) (lf 1080956277062484008) (lf 48933166964805) (lf 48933166964805)) (node (lf 1013431976714764496) (lf 747672308155727880) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 84023517546408279848181766) (lf 3457325) (lf 972867685371478052) (lf 84023517546408279848181766)) (node (lf 64325255864341) (lf 131954482479182) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465414) (lf 1008901980485697582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638257831) (lf 738667307118886924) (lf 15638257831) (lf 15638257831))) (node (node (lf 12617678988) (lf 3490127) (lf 7969885243834116915238) (lf 12617678988)) (node (lf 3825655849) (lf 8264952076524132401176) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206549) (lf 8265060184905422045248) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856700463) (lf 7305649321597894688782) (lf 62129856700463) (lf 62129856700463))))) (node (node (node (node (lf 548869) (lf 62129856913457) (lf 7969822180245194080270) (lf 548869)) (node (lf 53328528793625) (lf 3391835) (lf 1062950674377408560) (lf 53328528793625)) (node (lf 106115288703129) (lf 1008889885857742872) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415315) (lf 117653516173384) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 9740061028098481635332) (lf 7986815065) (lf 7305649325995941199894) (lf 9740061028098481635332)) (node (lf 57727112224777) (lf 954846689523949592) (lf 9002902928456405270596) (lf 57727112224777)) (node (lf 4362477601) (lf 8855392005370522796062) (lf 4362477601) (lf 4362477601)) (node (lf 122060556353738) (lf 6124958618387998687240) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 13959807116) (lf 3178765) (lf 129749620228128) (lf 13959807116)) (node (lf 91277957943850287122169870) (lf 1080963977066709046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 99135164195684672269221896) (lf 7822284272944942678060) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990887) (lf 7305739390291907379208) (lf 1990887) (lf 1990887))) (node (node (lf 7896026205551489900678) (lf 3408183) (lf 8560181053094384680996) (lf 7896026205551489900678)) (node (lf 9002857885867424759956) (lf 1135039058432458864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353741) (lf 1008905279020531764) (lf 132506252353741) (lf 132506252353741)) (node (lf 1925227) (lf 1044912086343614476) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1335443) (lf 132507057856721) (lf 9003074035555431710734) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 3309929) (lf 1098987168514752560) (lf 88255274414894044227608610)) (node (lf 94905178124558540946620442) (lf 756691603649003550) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061472918) (lf 9298239989218691383372) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 80396297311661228071944203) (lf 2072701) (lf 1098960780235505686) (lf 80396297311661228071944203)) (node (lf 828755251310133384) (lf 963877533244899358) (lf 9076861041537218084932) (lf 828755251310133384)) (node (lf 46734412161093) (lf 783718698971414568) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810637) (lf 8707529810309797806088) (lf 1810637) (lf 1810637))) (node (node (lf 83418980840614172431630340) (lf 3424537) (lf 972886377069330464) (lf 83418980840614172431630340)) (node (lf 35737416622121) (lf 1008911880586788928) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939107644646129676) (lf 9298113870836938735660) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693637) (lf 8560181037701221892104) (lf 7315693637) (lf 7315693637))) (node (node (lf 31337759285257) (lf 3408193) (lf 8707908128071660404772) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 7084306412609045069848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 8855301946572114755638) (lf 1744981) (lf 1744981)) (node (lf 62129722466349) (lf 8560262104693537964044) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 11074084997) (lf 8389566565) (lf 7674584206371291693076) (lf 11074084997)) (node (lf 56628540203047) (lf 3252619) (lf 1108015258624950320) (lf 56628540203047)) (node (lf 12953559213) (lf 810734799177547806) (lf 12953559213) (lf 12953559213)) (node (lf 48933972287513) (lf 882787998591647766) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 13758472331) (lf 1024113) (lf 8781623039076013375510) (lf 13758472331)) (node (lf 33538393350181) (lf 864785690951942188) (lf 8781713137456840015942) (lf 33538393350181)) (node (lf 56630687899719) (lf 8855301938875533361192) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338081) (lf 1098953083653980168) (lf 6510338081) (lf 6510338081))) (node (node (lf 7822230218758660702340) (lf 3309861) (lf 6789149506826970382372) (lf 7822230218758660702340)) (node (lf 7717969971) (lf 1008918477656555596) (lf 7717969971) (lf 7717969971)) (node (lf 8707800064226900869260) (lf 864786790799114286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449944167) (lf 9003056017858387312648) (lf 7449944167) (lf 7449944167))) (node (node (lf 119307280490633) (lf 3408201) (lf 7305739406784581795878) (lf 119307280490633)) (node (lf 9076626847213796245654) (lf 783709903281045528) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771155) (lf 9298167919530025418806) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104396091565) (lf 78068547059726) (lf 139104396091565) (lf 139104396091565)))) (node (node (node (lf 2617434119) (lf 2023543) (lf 8707754996888236507156) (lf 2617434119)) (node (lf 1384489) (lf 756688302966595608) (lf 8560262128882793775160) (lf 1384489)) (node (lf 12953575607) (lf 8855301933377975222302) (lf 12953575607) (lf 12953575607)) (node (lf 123159866671256) (lf 134148673929264) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 9961593097067773902854) (lf 3293443) (lf 1062939679260966944) (lf 9961593097067773902854)) (node (lf 1062944631225090188) (lf 1008901980485607470) (lf 8781713147352444665944) (lf 1062944631225090188)) (node (lf 57729796874311) (lf 8855446054063609479208) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709823844560) (lf 7674593206973476683784) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 118207768879251) (lf 3440943) (lf 1098968476816900132) (lf 118207768879251)) (node (lf 93091568025198314593337364) (lf 1008922871206674499) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644899552838074382) (lf 9298167915131978907694) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781959) (lf 1044912086343483404) (lf 16577781959) (lf 16577781959))) (node (node (lf 120958896734348) (lf 3342673) (lf 7969930279830390702118) (lf 120958896734348)) (node (lf 4362543157) (lf 7527091320773662916632) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834406036) (lf 963875879145553984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13503521126143666798638) (lf 8707601871202370748430) (lf 13503521126143666798638) (lf 13503521126143666798638))))) (node (node (node (node (lf 1106053) (lf 62129722695761) (lf 8560172033800502018062) (lf 1106053)) (node (lf 1297089471455674392) (lf 3539291) (lf 936856480001851440) (lf 1297089471455674392)) (node (lf 864792845495992488) (lf 8265060162915189489688) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 122610110881943) (lf 1080980466318344264) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 9740205152083657170950) (lf 958553) (lf 8707601875600417259542) (lf 9740205152083657170950)) (node (lf 57728185999369) (lf 1008913529116033048) (lf 8781587035567761784900) (lf 57728185999369)) (node (lf 12953567420) (lf 9298167906335885885470) (lf 12953567420) (lf 12953567420)) (node (lf 8389402717) (lf 8559928836122088685576) (lf 8389402717) (lf 8389402717))) (node (node (lf 1543675923) (lf 3293453) (lf 936849882931986464) (lf 1543675923)) (node (lf 131403384971407) (lf 107215269199936) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772262603) (lf 9298023798844391161900) (lf 15772262603) (lf 15772262603)) (node (lf 1925315) (lf 8707691939896383438856) (lf 1925315) (lf 1925315))) (node (node (lf 13745439023113) (lf 3522871) (lf 9076689887159191650340) (lf 13745439023113)) (node (lf 1499191) (lf 6420178589958019465240) (lf 1499191) (lf 1499191)) (node (lf 131956429430988) (lf 9298113875234985246772) (lf 131956429430988) (lf 131956429430988)) (node (lf 109412288176133265261412394) (lf 9002839847275296391180) (lf 109412288176133265261412394) (lf 109412288176133265261412394)))) (node (node (node (lf 872488965) (lf 132507124990160) (lf 6051207677487115059220) (lf 872488965)) (node (lf 99517413531813) (lf 3178861) (lf 1071971067906097200) (lf 99517413531813)) (node (lf 1564851) (lf 8855193846986918133790) (lf 1564851) (lf 1564851)) (node (lf 5973401685) (lf 1135039055815114830) (lf 5973401685) (lf 5973401685))) (node (node (lf 11476787339) (lf 139104597410012) (lf 9076626829067826954262) (lf 11476787339)) (node (lf 1044936279962452104) (lf 1080950779504255006) (lf 8707800060372300988486) (lf 1044936279962452104)) (node (lf 97926681115943859833552900) (lf 7084360464600666636328) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510338127) (lf 7969669054559328321544) (lf 6510338127) (lf 6510338127))) (node (node (lf 12147925139) (lf 3440927) (lf 972891874627551264) (lf 12147925139)) (node (lf 62125695672361) (lf 1080969471201927232) (lf 62125695672361) (lf 62125695672361)) (node (lf 112713566560397) (lf 8855446056262632734764) (lf 112713566560397) (lf 112713566560397)) (node (lf 6778560549) (lf 7969930263337716285448) (lf 6778560549) (lf 6778560549))) (node (node (lf 48930482233353) (lf 3195205) (lf 8781713118765142343716) (lf 48930482233353)) (node (lf 135802505339063) (lf 7895963151853741735960) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972254741) (lf 1008906378532159542) (lf 48933972254741) (lf 48933972254741)) (node (lf 110016382146554406048989228) (lf 9003074034455920082956) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 13221601413) (lf 68727329169461) (lf 747678905225494548) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 3187075) (lf 8560172056890246201400) (lf 88859811120685952352403462)) (node (lf 1548469) (lf 7084369466302363254814) (lf 1548469) (lf 1548469)) (node (lf 6510288921) (lf 3221487643) (lf 6510288921) (lf 6510288921))) (node (node (lf 1417357) (lf 8389533761) (lf 8781695096670051434518) (lf 1417357)) (node (lf 59926403915789) (lf 954857684640227372) (lf 9076897071433748742214) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 954855485617012776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510288977) (lf 7231862342004387381256) (lf 6510288977) (lf 6510288977))) (node (node (lf 47832447000599) (lf 3227943) (lf 7969741127546529169444) (lf 47832447000599)) (node (lf 12282388627) (lf 1080976068271767619) (lf 12282388627) (lf 12282388627)) (node (lf 44535523139655) (lf 7896071250339426730030) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927719) (lf 9003083039456151584776) (lf 7449927719) (lf 7449927719))) (node (node (lf 972861642219094152) (lf 3440973) (lf 8707691956389057855526) (lf 972861642219094152)) (node (lf 35737953558581) (lf 8855220865286147522584) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510599237829) (lf 954868679756546112) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104127393965) (lf 972855590743441422) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 10134560903) (lf 16577880247) (lf 8707908119275567382548) (lf 10134560903)) (node (lf 57727112241189) (lf 783715955561054232) (lf 8707908139066776682552) (lf 57727112241189)) (node (lf 12819292335) (lf 963857187447832606) (lf 12819292335) (lf 12819292335)) (node (lf 778323) (lf 1098986069473263684) (lf 778323) (lf 778323))) (node (node (lf 11745222795) (lf 3547567) (lf 91262686642208) (lf 11745222795)) (node (lf 26941189349415) (lf 819754099167117364) (lf 8781713156148537688168) (lf 26941189349415)) (node (lf 57729259986953) (lf 7527082324569524437036) (lf 57729259986953) (lf 57729259986953)) (node (lf 827427) (lf 9002758780282980319240) (lf 827427) (lf 827427))) (node (node (lf 100615582834823) (lf 3178801) (lf 7674674287159932289060) (lf 100615582834823)) (node (lf 134702591025331) (lf 1135023667417153620) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843434573) (lf 819754093462863924) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161865) (lf 7305649320498383061004) (lf 7584161865) (lf 7584161865))) (node (node (lf 86441664234464075638292494) (lf 3424597) (lf 8781623047872106397734) (lf 86441664234464075638292494)) (node (lf 35737953443865) (lf 8855256894083166552088) (lf 35737953443865) (lf 35737953443865)) (node (lf 1761367) (lf 7896161332227578953792) (lf 1761367) (lf 1761367)) (node (lf 16175194343) (lf 747675606690611214) (lf 16175194343) (lf 16175194343))))) (node (node (node (node (lf 1597573) (lf 7584161873) (lf 8707754993589701623822) (lf 1597573)) (node (lf 319523) (lf 3514795) (lf 1071964470836232240) (lf 319523)) (node (lf 864792845361676440) (lf 8265096191712208519192) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 135804116164807) (lf 1135039055815114824) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 92919001325703) (lf 7852466233) (lf 747680004737122326) (lf 92919001325703)) (node (lf 128104447402149) (lf 774706001822973982) (lf 8707836088069808390212) (lf 128104447402149)) (node (lf 581699) (lf 7084324435803647606824) (lf 581699) (lf 581699)) (node (lf 15101305045) (lf 666607513789169672) (lf 15101305045) (lf 15101305045))) (node (node (lf 12013723795) (lf 3260687) (lf 1098979471933243424) (lf 12013723795)) (node (lf 1071961176664260774) (lf 105558351306816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388921925) (lf 1080958476085690412) (lf 44535388921925) (lf 44535388921925)) (node (lf 1597603) (lf 7674728314962298044424) (lf 1597603) (lf 1597603))) (node (node (lf 31338296188951) (lf 3359035) (lf 8781587017975575740452) (lf 31338296188951)) (node (lf 30239992635415) (lf 711652308840333336) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151123) (lf 9298167918430513791028) (lf 5839151123) (lf 5839151123)) (node (lf 16040943819) (lf 8707745985290935238668) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1409392645) (lf 7986913395) (lf 828743699054985236) (lf 1409392645)) (node (lf 125906229502117) (lf 3162479) (lf 1062968266563715120) (lf 125906229502117)) (node (lf 1548349) (lf 8855211861385427648542) (lf 1548349) (lf 1548349)) (node (lf 53332287348761) (lf 9298239993616737894484) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 1155085) (lf 1139544861982818492) (lf 8707745990788493377558) (lf 1155085)) (node (lf 11745468587) (lf 107213658587176) (lf 8560262136579375169606) (lf 11745468587)) (node (lf 1026937276964839618) (lf 9297969753449839362088) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6375989279) (lf 747672307484590088) (lf 6375989279) (lf 6375989279))) (node (node (lf 12147957909) (lf 3178785) (lf 1098997064119549984) (lf 12147957909)) (node (lf 91882494649641645491191848) (lf 1135014321366990912) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 114912724033677) (lf 8264952088618760306734) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241445) (lf 9002947931467330224136) (lf 15638241445) (lf 15638241445))) (node (node (lf 84628054252200188107210760) (lf 3342661) (lf 882796790993518630) (lf 84628054252200188107210760)) (node (lf 100617327796375) (lf 774702703623634968) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 8855355989767643299894) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057873101) (lf 6124994650483552600078) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 1105927) (lf 139104664461493) (lf 1098959680723877908) (lf 1105927)) (node (lf 100616656707719) (lf 3416479) (lf 7969885253729721565240) (lf 100616656707719)) (node (lf 2072765) (lf 8264961087021922041886) (lf 2072765) (lf 2072765)) (node (lf 119311441764505) (lf 108856349032475) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13758472325) (lf 794689) (lf 747687700647411744) (lf 13758472325)) (node (lf 90673421238057828838834188) (lf 1080971124496269356) (lf 9002983999846767853648) (lf 90673421238057828838834188)) (node (lf 126457193447558) (lf 918826688195428392) (lf 126457193447558) (lf 126457193447558)) (node (lf 106389051217826615441096736) (lf 8560027915313891016712) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 47832447049751) (lf 3375401) (lf 828752495148138532) (lf 47832447049751)) (node (lf 31339638579237) (lf 116553870327875) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028331806735) (lf 1008901980485648430) (lf 61028331806735) (lf 61028331806735)) (node (lf 108203214782563847118569510) (lf 7969633027961332547596) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 253979) (lf 3359055) (lf 8560172046994641551398) (lf 253979)) (node (lf 35737953558569) (lf 810731500642664472) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311307415701) (lf 1135012667535720512) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298240007368015970476) (lf 6125057700878335901710) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 11208351879) (lf 1112522164304265398) (lf 82466593570838) (lf 11208351879)) (node (lf 31338833174537) (lf 819744752580083736) (lf 9003074058645175894072) (lf 31338833174537)) (node (lf 1564847) (lf 918821190637289502) (lf 1564847) (lf 1564847)) (node (lf 679963) (lf 1108015258624950299) (lf 679963) (lf 679963))) (node (node (lf 783713206178758790) (lf 3260681) (lf 1062940778772611104) (lf 783713206178758790)) (node (lf 61026184060967) (lf 1008905279020490804) (lf 9076870070726705397868) (lf 61026184060967)) (node (lf 57730333745221) (lf 8855247897879028072492) (lf 57730333745221) (lf 57730333745221)) (node (lf 942187) (lf 936823494652854280) (lf 942187) (lf 942187))) (node (node (lf 118208171532435) (lf 3309873) (lf 7305793448880598712356) (lf 118208171532435)) (node (lf 103916265447573) (lf 1080981571400237142) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 7527136372163099492404) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789404841) (lf 9002749775282748817420) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 105014031999119) (lf 3408215) (lf 8781713119864653971494) (lf 105014031999119)) (node (lf 94298575369917379513745432) (lf 7822284261949826400280) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 47834326425623) (lf 8265105220901695832128) (lf 47834326425623) (lf 47834326425623)) (node (lf 16040911023) (lf 882783596853985294) (lf 16040911023) (lf 16040911023)))))) (node (node (node (node (node (lf 90117) (lf 62129856946225) (lf 1062927584633159694) (lf 90117)) (node (lf 122058542669966) (lf 3178841) (lf 936849882931986480) (lf 122058542669966)) (node (lf 106115288719513) (lf 83568118792216) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511405016791359471638) (lf 9298239982621621616704) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 7305658333200028598407) (lf 974953) (lf 738672805482364950) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 107212584845336) (lf 8560181070686570725444) (lf 57727649128485)) (node (lf 35737953509409) (lf 1080950779504345118) (lf 35737953509409) (lf 35737953509409)) (node (lf 1827027) (lf 9002641686692668473352) (lf 1827027) (lf 1827027))) (node (node (lf 9530605704) (lf 3457291) (lf 114354578391072) (lf 9530605704)) (node (lf 61026049777679) (lf 954863182198366262) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 864785691287486508) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 1098953083654111240) (lf 1876163) (lf 1876163))) (node (node (lf 7895918115861830975622) (lf 3506485) (lf 9002893903664964468772) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 1135030262339436640) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078771788) (lf 8855301945472603127860) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 128108541542568) (lf 891789696731316236) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 1204363) (lf 132507192107241) (lf 8707908115977032499214) (lf 1204363)) (node (lf 1351717) (lf 3178857) (lf 1044943972181000240) (lf 1351717)) (node (lf 1007679) (lf 6346436652957855711262) (lf 1007679) (lf 1007679)) (node (lf 8191327264458147414166) (lf 8855401037858544992332) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 756688309476966532) (lf 13872483031964266987576) (lf 972859988790083606) (lf 756688309476966532)) (node (lf 128105521160357) (lf 89620801503262) (lf 8781695121958818873412) (lf 128105521160357)) (node (lf 1663171) (lf 8855211866882985787432) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 7674512142180183867400) (lf 16980353237) (lf 16980353237))) (node (node (lf 46732801155093) (lf 3162391) (lf 1062957271447273504) (lf 46732801155093)) (node (lf 26941189365801) (lf 963875879145463872) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827939109294114947140) (lf 1008900880974069804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047258181) (lf 9002893888271801679880) (lf 7047258181) (lf 7047258181))) (node (node (lf 18143619751945) (lf 3522875) (lf 8781623046772594769956) (lf 18143619751945)) (node (lf 93696104730989123407855654) (lf 6420223625954293252120) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 7822284278442500816950) (lf 16309215443) (lf 16309215443)) (node (lf 62129722712109) (lf 8707754992490189996044) (lf 62129722712109) (lf 62129722712109)))) (node (node (node (lf 4630814725) (lf 16577880243) (lf 6789140490831622602772) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 3408241) (lf 1099005860212703280) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 8855220868584682405918) (lf 8389107765) (lf 8389107765)) (node (lf 6510288981) (lf 76974068596748) (lf 6510288981) (lf 6510288981))) (node (node (lf 1155211) (lf 16510599358) (lf 7969930271034297679894) (lf 1155211)) (node (lf 8633859947400709554314) (lf 1134999476013858856) (lf 8781695123058330501190) (lf 8633859947400709554314)) (node (lf 1630279) (lf 7527136365566029725736) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 972852292208558088) (lf 14967038111) (lf 14967038111))) (node (node (lf 12147925125) (lf 3195173) (lf 1099008059235991584) (lf 12147925125)) (node (lf 1466419) (lf 138546787188803) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 7527091332868290822190) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443547813) (lf 9002983960264349253640) (lf 16443547813) (lf 16443547813))) (node (node (lf 119307280507017) (lf 3293511) (lf 1062940778772693030) (lf 119307280507017)) (node (lf 7010591510958326464662) (lf 7084333434206809341976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726246480931749908) (lf 8265105215404137693238) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057823949) (lf 8781325797102559870990) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 1543626759) (lf 1135041812513849524) (lf 8707745989688981749780) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 3178881) (lf 7969930289725995352120) (lf 8486285992611741450374)) (node (lf 4228309039) (lf 7822284265248361283614) (lf 4228309039) (lf 4228309039)) (node (lf 1008925627905638552) (lf 936838890701586468) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 43433863536651) (lf 3219847) (lf 936838887815544864) (lf 43433863536651)) (node (lf 130303739076749) (lf 864786790463569966) (lf 8781695132953935151192) (lf 130303739076749)) (node (lf 57729259987013) (lf 8265096200508301541416) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709958095064) (lf 6789149491433807593480) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 84023517546408279781031942) (lf 3506477) (lf 1044925280483147812) (lf 84023517546408279781031942)) (node (lf 64325524299813) (lf 138546787237955) (lf 64325524299813) (lf 64325524299813)) (node (lf 100948774286038799349235726) (lf 8265096203806836424750) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577847527) (lf 76969035431948) (lf 16577847527) (lf 16577847527))) (node (node (lf 14765162636) (lf 3539279) (lf 8560181054193896308774) (lf 14765162636)) (node (lf 3825655833) (lf 8855247886883911794712) (lf 3825655833) (lf 3825655833)) (node (lf 134704470204565) (lf 8855355995265201438784) (lf 134704470204565) (lf 134704470204565)) (node (lf 61030076637231) (lf 7674584203072756809742) (lf 61030076637231) (lf 61030076637231))))) (node (node (node (node (lf 90119) (lf 7584210993) (lf 8707691943194918322190) (lf 90119)) (node (lf 53330676293663) (lf 3440987) (lf 1071957873766367280) (lf 53330676293663)) (node (lf 101716973658265) (lf 1080947480969412632) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311441748119) (lf 123151745400904) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 9740205143286557491204) (lf 7986815033) (lf 7674584207470803320854) (lf 9740205143286557491204)) (node (lf 31339370061833) (lf 963853888912908312) (lf 7969930296323065118788) (lf 31339370061833)) (node (lf 96716463925156082222497824) (lf 9298113863140357341214) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1810525) (lf 639585917098639368) (lf 1810525) (lf 1810525))) (node (node (lf 13959807112) (lf 3195149) (lf 130849266073632) (lf 13959807112)) (node (lf 91277957943849737030778894) (lf 1135007169977540662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1663051) (lf 7896071249239915102252) (lf 1663051) (lf 1663051)) (node (lf 1892547) (lf 7674674271766769500168) (lf 1892547) (lf 1892547))) (node (node (lf 7896026205551422750854) (lf 3424567) (lf 8707755005684329529380) (lf 7896026205551422750854)) (node (lf 9002839869819446395028) (lf 1135039055815114819) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 8265060178308352278580) (lf 15101206733) (lf 15101206733)) (node (lf 7449976939) (lf 1071933684510490636) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1597587) (lf 1085498367919587536) (lf 9076861011850404134926) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 3342697) (lf 1107994367903711280) (lf 88255274378863047984037892)) (node (lf 1564861) (lf 756691604051656734) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 1008923970718318670) (lf 1777753) (lf 1777753))) (node (node (lf 9597722763) (lf 8389566573) (lf 7305739397988488773654) (lf 9597722763)) (node (lf 1044936279962468516) (lf 1008895937332641822) (lf 9003083072441500418116) (lf 1044936279962468516)) (node (lf 42336097181701) (lf 8264925063722461151272) (lf 42336097181701) (lf 42336097181701)) (node (lf 2072797) (lf 8781316786604770230280) (lf 2072797) (lf 2072797))) (node (node (lf 10268876947) (lf 3522841) (lf 1044943972181000224) (lf 10268876947)) (node (lf 62125695688745) (lf 1008911876090257472) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912724082885) (lf 8265105209906579554348) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693605) (lf 8707754990291166740488) (lf 7315693605) (lf 7315693605))) (node (node (lf 48929945329673) (lf 3522881) (lf 8781695104366632828964) (lf 48929945329673)) (node (lf 101717107957927) (lf 756688305114120216) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 9298023804341949300790) (lf 46734814781461) (lf 46734814781461)) (node (lf 68726792233005) (lf 8707836057283482812428) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 13221568645) (lf 8389566549) (lf 7969732111551181389844) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 3342711) (lf 7305793459875714990136) (lf 88858040197222780681601030)) (node (lf 1581245) (lf 810734799580200990) (lf 1581245) (lf 1581245)) (node (lf 5973385241) (lf 972859988789911574) (lf 5973385241) (lf 5973385241))) (node (node (lf 1155205) (lf 1024097) (lf 9002983967960930648086) (lf 1155205)) (node (lf 26941055082509) (lf 878307491996762156) (lf 9003074066341757288518) (lf 26941055082509)) (node (lf 56630687948871) (lf 9298023796645367906344) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510321753) (lf 6125057697579801018376) (lf 6510321753) (lf 6510321753))) (node (node (lf 1237015) (lf 3326245) (lf 7231871364596804927524) (lf 1237015)) (node (lf 12282405043) (lf 1008918473160097859) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 7527136368864564609070) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047274567) (lf 8781713103371979554824) (lf 7047274567) (lf 7047274567))) (node (node (lf 119309428007061) (lf 3424585) (lf 7674674288259443916838) (lf 119309428007061)) (node (lf 9076653869361651826838) (lf 7822203197156533583896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307530389) (lf 9298239977124063477814) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507057627309) (lf 828740400520101902) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 4764917767) (lf 7986667575) (lf 9002902902068126203924) (lf 4764917767)) (node (lf 26940786663461) (lf 756688304778575896) (lf 8707836081472738623544) (lf 26940786663461)) (node (lf 12953575599) (lf 9298023791147809767454) (lf 12953575599) (lf 12953575599)) (node (lf 778333) (lf 936849882931986459) (lf 778333) (lf 778333))) (node (node (lf 9961593105863866925062) (lf 3350935) (lf 1071946878649925664) (lf 9961593105863866925062)) (node (lf 1062952877763674252) (lf 1008913530592428078) (lf 9003074076237361938520) (lf 1062952877763674252)) (node (lf 44535120453641) (lf 9298167911833444024360) (lf 44535120453641) (lf 44535120453641)) (node (lf 843877) (lf 7969741112153366380552) (lf 843877) (lf 843877))) (node (node (lf 87421443301511) (lf 3457327) (lf 1107975676205858852) (lf 87421443301511)) (node (lf 93091568025196665124454420) (lf 1008922877850550356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712209) (lf 9298239972726016966702) (lf 1712209) (lf 1712209)) (node (lf 16577781927) (lf 1062926485121400844) (lf 16577781927) (lf 16577781927))) (node (node (lf 1302559) (lf 3293523) (lf 8707800042780114944038) (lf 1302559)) (node (lf 31339638497305) (lf 819738700300075032) (lf 31339638497305) (lf 31339638497305)) (node (lf 9002984002601856041108) (lf 1008911876090347584) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13503521126143398363182) (lf 8781388847497343172622) (lf 13503521126143398363182) (lf 13503521126143398363182))))) (node (node (node (node (lf 1138821) (lf 62129722695729) (lf 8707745986390446866446) (lf 1138821)) (node (lf 10625756967207516225560) (lf 3318163) (lf 972885277557686320) (lf 10625756967207516225560)) (node (lf 864792845495992472) (lf 1008889885857792024) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415303) (lf 1008923970718318664) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 9740205152083657170948) (lf 958521) (lf 8781388851895389683734) (lf 9740205152083657170948)) (node (lf 89464347826477860678582280) (lf 1080947480969371672) (lf 9002947964452679057476) (lf 89464347826477860678582280)) (node (lf 12953567416) (lf 9298239963929923944478) (lf 12953567416) (lf 12953567416)) (node (lf 6241820749) (lf 8707502788712033533960) (lf 6241820749) (lf 6241820749))) (node (node (lf 10134659219) (lf 3162383) (lf 972878680487821344) (lf 10134659219)) (node (lf 131404458746023) (lf 918839888039215168) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 918828887084433452) (lf 13758980235) (lf 13758980235)) (node (lf 1925283) (lf 8781478916191355863048) (lf 1925283) (lf 1925283))) (node (node (lf 31337759301653) (lf 3178809) (lf 7969930278730879074340) (lf 31337759301653)) (node (lf 31339772698647) (lf 6641539518842936737816) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 8265105214304626065460) (lf 1728595) (lf 1728595)) (node (lf 16040960235) (lf 7305793435686459179020) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1409359877) (lf 132507124957392) (lf 7969669061156398088212) (lf 1409359877)) (node (lf 99517145063557) (lf 3195245) (lf 1098992666072973360) (lf 99517145063557)) (node (lf 1564843) (lf 7084324430306089467934) (lf 1564843) (lf 1564843)) (node (lf 48934106603545) (lf 8265105231896812109908) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 13624270987) (lf 139104597409980) (lf 7305793441184017317910) (lf 13624270987)) (node (lf 1400875) (lf 1080971123556745246) (lf 8781587036667273412678) (lf 1400875)) (node (lf 125908377247941) (lf 810740296735686696) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338079) (lf 8559964864919107715080) (lf 6510338079) (lf 6510338079))) (node (node (lf 14295408787) (lf 3473695) (lf 1044953867785797664) (lf 14295408787)) (node (lf 62126769446957) (lf 1080971125838446656) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871693) (lf 9298167914032467279916) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906709733) (lf 8560226073697495678984) (lf 15906709733) (lf 15906709733))) (node (node (lf 48932092911641) (lf 3227973) (lf 9003074047650059616292) (lf 48932092911641)) (node (lf 101717107859607) (lf 8264898033328603856920) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610133) (lf 1080963973643829302) (lf 64327403610133) (lf 64327403610133)) (node (lf 110016824881924623630434348) (lf 9076861010750892507148) (lf 110016824881924623630434348) (lf 110016824881924623630434348)))) (node (node (node (lf 11074183301) (lf 139104664576213) (lf 8707610881700160389140) (lf 11074183301)) (node (lf 100617059377319) (lf 3219847) (lf 8707746009480191049784) (lf 100617059377319)) (node (lf 16980091061) (lf 819741998432305182) (lf 16980091061) (lf 16980091061)) (node (lf 5973286937) (lf 8254783520) (lf 5973286937) (lf 5973286937))) (node (node (lf 1679501) (lf 8389402689) (lf 9076843001849941131286) (lf 1679501)) (node (lf 90671650296583557193433100) (lf 1008900885470511148) (lf 8560262142076933308496) (lf 90671650296583557193433100)) (node (lf 98531217821735768159698950) (lf 963862685005971496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332287299617) (lf 7305649318299359805448) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 30238650327059) (lf 3260711) (lf 8560036937906308562980) (lf 30238650327059)) (node (lf 16308953267) (lf 1135019267223158860) (lf 16308953267) (lf 16308953267)) (node (lf 52232238784583) (lf 8265006131814288850990) (lf 52232238784583) (lf 52232238784583)) (node (lf 7986798663) (lf 639588115048153100) (lf 7986798663) (lf 7986798663))) (node (node (lf 972878684850667668) (lf 3457357) (lf 7305793449980110340134) (lf 972878684850667668)) (node (lf 31339772813353) (lf 9297942723055982067736) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007239381) (lf 963875879145504832) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298240007368016167116) (lf 1044913185855111182) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 11208302727) (lf 16577781975) (lf 8781695095570539806740) (lf 11208302727)) (node (lf 31339370061863) (lf 878297595049787416) (lf 9003056044246666379320) (lf 31339370061863)) (node (lf 12819292319) (lf 1008893184392626206) (lf 12819292319) (lf 12819292319)) (node (lf 1007711) (lf 936857582399258694) (lf 1007711) (lf 1007711))) (node (node (lf 10671480967) (lf 3178761) (lf 828753594659684384) (lf 10671480967)) (node (lf 26941189349391) (lf 864790095440904244) (lf 9003074085033454960744) (lf 26941189349391)) (node (lf 48933703852101) (lf 810742496161595436) (lf 48933703852101) (lf 48933703852101)) (node (lf 876647) (lf 828737101985349640) (lf 876647) (lf 876647))) (node (node (lf 118207768879239) (lf 3211569) (lf 7969822192339821985828) (lf 118207768879239)) (node (lf 99517816152213) (lf 1008923970718318659) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 8264961099116549947444) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584161833) (lf 7674584201973245181964) (lf 7584161833) (lf 7584161833))) (node (node (lf 86441664369572614550798358) (lf 3473749) (lf 9002983976757023670310) (lf 86441664369572614550798358)) (node (lf 4362543145) (lf 864774696171208728) (lf 4362543145) (lf 4362543145)) (node (lf 65426915254343) (lf 8265096213702441074752) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192058031) (lf 7969741115451901263886) (lf 132507192058031) (lf 132507192058031))))) (node (node (node (node (lf 1138823) (lf 7584161841) (lf 8560262105793049591822) (lf 1138823)) (node (lf 1351843) (lf 3195235) (lf 1098986069003108400) (lf 1351843)) (node (lf 499763) (lf 8265105198911463276568) (lf 499763) (lf 499763)) (node (lf 135804116164759) (lf 1008918473160114252) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 10268778629) (lf 860249) (lf 8707610882799672016918) (lf 10268778629)) (node (lf 101716168335497) (lf 783715955963707422) (lf 8781623064364780814404) (lf 101716168335497)) (node (lf 614467) (lf 774711499716657192) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 6051198663690790535176) (lf 15101305037) (lf 15101305037))) (node (node (lf 14161207443) (lf 3293455) (lf 891820483057057824) (lf 14161207443)) (node (lf 1071952929991475342) (lf 107215269249088) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51132727140421) (lf 7822338316140471222316) (lf 51132727140421) (lf 51132727140421)) (node (lf 8929278100447367282850) (lf 7969876220142187741192) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 48930482233367) (lf 3391803) (lf 9002947946860493013028) (lf 48930482233367)) (node (lf 65424633258023) (lf 711652309242986520) (lf 65424633258023) (lf 65424633258023)) (node (lf 102158438002440724053245970) (lf 9298239976024551850036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943787) (lf 9002893890470824935436) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 2483134469) (lf 16577896691) (lf 972858889278324756) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 3244399) (lf 1071975465952673840) (lf 6641602578041397330052)) (node (lf 4362575925) (lf 9297933719155262193694) (lf 4362575925) (lf 4362575925)) (node (lf 5973401673) (lf 8855446079352376918102) (lf 5973401673) (lf 5973401673))) (node (node (lf 1206988890263601156) (lf 16577847519) (lf 7969885235038023893014) (lf 1206988890263601156)) (node (lf 11611234443) (lf 1008898686447255592) (lf 8707836089169320017990) (lf 11611234443)) (node (lf 954875284410613892) (lf 7084369471799921393704) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101321431) (lf 74770012176392) (lf 15101321431) (lf 15101321431))) (node (node (lf 14295441557) (lf 3211553) (lf 1062977062656868384) (lf 14295441557)) (node (lf 11216124826914795126824) (lf 13086867528) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 130306960662733) (lf 8855247898978539700270) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443613413) (lf 9076734907762302648328) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122774184073) (lf 3162439) (lf 891803990382477350) (lf 84122774184073)) (node (lf 135801968418983) (lf 7527046284777389129752) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 1008906378532208694) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057873069) (lf 7231799294908138962958) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1006706695) (lf 139104664330421) (lf 7969822183543728963604) (lf 1006706695)) (node (lf 100617059360903) (lf 3441021) (lf 8560181064089500958776) (lf 100617059360903)) (node (lf 1564735) (lf 8855256897381701435422) (lf 1564735) (lf 1564735)) (node (lf 123709622509721) (lf 108859906113568) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 13758734477) (lf 7584096321) (lf 90163174998048) (lf 13758734477)) (node (lf 90673421238059478307602444) (lf 1135001675037114412) (lf 8781713142954398154832) (lf 90673421238059478307602444)) (node (lf 1035945575395639430) (lf 8265060171711282511912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123710025179345) (lf 8707601867903835865096) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 84022336846697872777953286) (lf 3375405) (lf 882795691481890852) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 123156241842254) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028197556295) (lf 1080959575597318190) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040927463) (lf 8559928838321111941132) (lf 16040927463) (lf 16040927463))) (node (node (lf 221195) (lf 3408207) (lf 8707745999584586399782) (lf 221195)) (node (lf 35737953558553) (lf 7527082313574408159256) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704738771093) (lf 918839882334961728) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298226494919463764140) (lf 738668407435853838) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 13355835527) (lf 974965) (lf 828744798566613014) (lf 13355835527)) (node (lf 57728185999399) (lf 819738699561877528) (lf 9076861034940148318264) (lf 57728185999399)) (node (lf 1564831) (lf 7896125284738862252062) (lf 1564831) (lf 1564831)) (node (lf 104576584825608356753915930) (lf 1108015258960576620) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9597722761) (lf 3293449) (lf 1071947978161569824) (lf 9597722761)) (node (lf 34637904994319) (lf 1080962874132160564) (lf 9076897092324469669996) (lf 34637904994319)) (node (lf 48933166948361) (lf 9297969755648862617644) (lf 48933166948361) (lf 48933166948361)) (node (lf 106994141370981130044981282) (lf 972852292208689160) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 100615985488007) (lf 3375413) (lf 7674728330355460833316) (lf 100615985488007)) (node (lf 101716973625493) (lf 1135024762163740739) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418185) (lf 864790089736650804) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506789388457) (lf 747674507178983436) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 122606218043535) (lf 3424599) (lf 9003074048749571244070) (lf 122606218043535)) (node (lf 106115288719541) (lf 7896071238244798824472) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 8855401031261475225664) (lf 65426780905495) (lf 65426780905495)) (node (lf 1080995317913796782) (lf 891790796242944014) (lf 1080995317913796782) (lf 1080995317913796782)))))) (node (node (node (node (node (lf 155653) (lf 7584211049) (lf 1098956382188994574) (lf 155653)) (node (lf 999903581552427150) (lf 3277145) (lf 972878680487821360) (lf 999903581552427150)) (node (lf 101717107875993) (lf 954846689523990552) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038939215052822) (lf 1008918473160097864) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 1122313) (lf 974937) (lf 6789140491931134230550) (lf 1122313)) (node (lf 31338833158153) (lf 918817891968114712) (lf 8707755023276515573828) (lf 31338833158153)) (node (lf 4362543153) (lf 7896161313535881281566) (lf 4362543153) (lf 4362543153)) (node (lf 1827019) (lf 5534662808028219293704) (lf 1827019) (lf 1827019))) (node (node (lf 114358739894408) (lf 3490059) (lf 118753161773088) (lf 114358739894408)) (node (lf 91276186993368266130636814) (lf 1008906378532118582) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57730333745161) (lf 7527136367765052981292) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876131) (lf 1107960283043069960) (lf 1876131) (lf 1876131))) (node (node (lf 7896026205551489900690) (lf 3522869) (lf 7674737337554715590692) (lf 7896026205551489900690)) (node (lf 6936804533563976614036) (lf 1135030259721961539) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078771784) (lf 9298023803242437673012) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 131957033582760) (lf 936825693676109836) (lf 131957033582760) (lf 131957033582760)))) (node (node (node (lf 1335435) (lf 132507192107217) (lf 8781695092272004923406) (lf 1335435)) (node (lf 29140078370853) (lf 3211625) (lf 1062958370958917680) (lf 29140078370853)) (node (lf 417835) (lf 6641584558137745408030) (lf 417835) (lf 417835)) (node (lf 9076798002144061571222) (lf 8855446073854818779212) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1138699) (lf 1024123) (lf 1044917583901753366) (lf 1138699)) (node (lf 128104447385737) (lf 86866653634590) (lf 8781713136357328388164) (lf 128104447385737)) (node (lf 1728707) (lf 9297933724652820332584) (lf 1728707) (lf 1728707)) (node (lf 1810645) (lf 7969660047360073564168) (lf 1810645) (lf 1810645))) (node (node (lf 10182836929063844724740) (lf 3211543) (lf 1098986069003108384) (lf 10182836929063844724740)) (node (lf 35737416622125) (lf 963877535526600768) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344237589254090412032012) (lf 8265096202707324796972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047258149) (lf 7674737322161552801800) (lf 7047258149) (lf 7047258149))) (node (node (lf 31338296188949) (lf 3350935) (lf 9002983975657512042532) (lf 31338296188949)) (node (lf 93696104730989123407855638) (lf 6641584554839210524696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 7896071254737473241142) (lf 14430134419) (lf 14430134419)) (node (lf 68727060930637) (lf 9002902897670079692812) (lf 68727060930637) (lf 68727060930637)))) (node (node (node (lf 9463472261) (lf 1108019665060905138) (lf 7231862348601457147924) (lf 9463472261)) (node (lf 1368103) (lf 3457393) (lf 1071986461069115440) (lf 1368103)) (node (lf 8389107757) (lf 9297942726354516951070) (lf 8389107757) (lf 8389107757)) (node (lf 53332287332377) (lf 882783600545136654) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 11610988683) (lf 15973728446) (lf 8560262110191096102934) (lf 11610988683)) (node (lf 1417261) (lf 783720904101576748) (lf 9003056051943247773766) (lf 1417261)) (node (lf 47834058006599) (lf 7822284270745919422504) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826975) (lf 1044909887320227848) (lf 1826975) (lf 1826975))) (node (node (lf 14295408773) (lf 3227941) (lf 1108015258624950304) (lf 14295408773)) (node (lf 3691421747) (lf 138551552344136) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 8264961095818015064110) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15369543845) (lf 8707908112678497615880) (lf 15369543845) (lf 15369543845))) (node (node (lf 119309428007063) (lf 3342663) (lf 1098969576328527910) (lf 119309428007063)) (node (lf 9076653869361651925158) (lf 783709902878392344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400518164) (lf 8855401025763917086774) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057823917) (lf 738668406630514702) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 2617368583) (lf 1103514964915290292) (lf 7674737328758622568468) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 734173610880778264) (lf 8707800052675719594040) (lf 8486322021408760414342)) (node (lf 4228309023) (lf 7896071241543333707806) (lf 4228309023) (lf 4228309023)) (node (lf 119311374647448) (lf 101163324604464) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 43433863667727) (lf 3227907) (lf 972867685371379744) (lf 43433863667727)) (node (lf 846771849111306380) (lf 107214061289518) (lf 9003056061838852423768) (lf 846771849111306380)) (node (lf 40136939708425) (lf 9298113868637915480104) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709958095056) (lf 7231871349203642138632) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 87421443301523) (lf 3522861) (lf 1062939679261065252) (lf 87421443301523)) (node (lf 64324987297813) (lf 963886874261880899) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465358) (lf 8265105211006091182126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911047) (lf 882782497342226444) (lf 16040911047) (lf 16040911047))) (node (node (lf 14765490324) (lf 3178833) (lf 8707755006783841157158) (lf 14765490324)) (node (lf 35737953542185) (lf 7084369463003828371480) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834406084) (lf 9298077853035035983936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13503521126143666995246) (lf 7969732108252646506510) (lf 13503521126143666995246) (lf 13503521126143666995246))))) (node (node (node (node (lf 155659) (lf 62129856716849) (lf 7305793436785970806798) (lf 155659)) (node (lf 53330676293657) (lf 3473755) (lf 1098979471933243440) (lf 53330676293657)) (node (lf 106115288604825) (lf 1134990677303164952) (lf 106115288604825) (lf 106115288604825)) (node (lf 122610110881991) (lf 131948912164936) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 9740205152082650513412) (lf 7986683961) (lf 7969732112650693017622) (lf 9740205152082650513412)) (node (lf 57728186064937) (lf 1008895936929988632) (lf 8560226106682844512324) (lf 57728186064937)) (node (lf 106115624304824) (lf 8265105202209998159902) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321749) (lf 7231763262812585050120) (lf 6510321749) (lf 6510321749))) (node (node (lf 13959790728) (lf 3244301) (lf 882806686598234144) (lf 13959790728)) (node (lf 96218744414351) (lf 105564055601216) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231115) (lf 8265006130714777223212) (lf 5302231115) (lf 5302231115)) (node (lf 1892515) (lf 7969822176946659196936) (lf 1892515) (lf 1892515))) (node (node (lf 1253401) (lf 3473719) (lf 8781541981979301953572) (lf 1253401)) (node (lf 9002857884217955877012) (lf 6198817661073102192664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174948557) (lf 1008905279020580916) (lf 16174948557) (lf 16174948557)) (node (lf 7315742795) (lf 1098955282677366796) (lf 7315742795) (lf 7315742795)))) (node (node (node (lf 7158066364012550996100) (lf 132507124990184) (lf 9076870019049658892302) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 3391851) (lf 972891874627551280) (lf 88255274414891845003001860)) (node (lf 1548467) (lf 7895963155152276619294) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 1080987063388209230) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 11476770955) (lf 114852565098911132447113276) (lf 7969822184643240591382) (lf 11476770955)) (node (lf 1044928033423917192) (lf 1008893184392585246) (lf 7969930297422576746566) (lf 1044928033423917192)) (node (lf 97926681079912863791333380) (lf 8855220874082240544808) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 675614713043927048) (lf 1826911) (lf 1826911))) (node (node (lf 99516071190675) (lf 3359007) (lf 1062958370958917664) (lf 99516071190675)) (node (lf 62126769446959) (lf 1008913531800387648) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082829) (lf 8855401020266358947884) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852564549) (lf 8781541966586139164680) (lf 7852564549) (lf 7852564549))) (node (node (lf 48932092846101) (lf 3547567) (lf 9003056033251550101540) (lf 48932092846101)) (node (lf 101717107957911) (lf 7527028270378879615000) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158293) (lf 918834384642572342) (lf 64327135158293) (lf 64327135158293)) (node (lf 110016824881924623630630988) (lf 8707908114877520871436) (lf 110016824881924623630630988) (lf 110016824881924623630630988)))) (node (node (node (lf 10000375941) (lf 8389566517) (lf 8560027921910960783380) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 3408249) (lf 7674728341350577111096) (lf 88859811084653856798556166)) (node (lf 16980123837) (lf 8264952079822667284510) (lf 16980123837) (lf 16980123837)) (node (lf 6510288969) (lf 972859991139221526) (lf 6510288969) (lf 6510288969))) (node (node (lf 11610988677) (lf 1024065) (lf 9076770944255903072278) (lf 11610988677)) (node (lf 59926672416805) (lf 94568939323436) (lf 9076861042636729712710) (lf 59926672416805)) (node (lf 98530627489893313900199942) (lf 918826688061177896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332555735073) (lf 738665108900970504) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 30238650343447) (lf 3162407) (lf 7305658340891777351716) (lf 30238650343447)) (node (lf 12148170899) (lf 1008918479804039244) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 864786791201767470) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047274535) (lf 9003074032256896827400) (lf 7047274535) (lf 7047274535))) (node (node (lf 119309428007049) (lf 3375437) (lf 7969822193439333613606) (lf 119309428007049)) (node (lf 9076653868811560468630) (lf 7895990173451506008088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319301) (lf 918839882200711232) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104127590605) (lf 882783596853854222) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 4765048839) (lf 13798700558169410289718) (lf 8560262109091584475156) (lf 4765048839)) (node (lf 31338833174565) (lf 878296495538143256) (lf 9002983986652628320312) (lf 31338833174565)) (node (lf 12953575583) (lf 86866653675550) (lf 12953575583) (lf 12953575583)) (node (lf 761939) (lf 936849885817864248) (lf 761939) (lf 761939))) (node (node (lf 9961593105864873598982) (lf 3449251) (lf 1098968476816801824) (lf 9961593105864873598982)) (node (lf 1062952877763625100) (lf 1080959579020197934) (lf 9076861052532334362712) (lf 1062952877763625100)) (node (lf 57730333745223) (lf 9298239969427482083368) (lf 57730333745223) (lf 57730333745223)) (node (lf 876645) (lf 8560036922513145774088) (lf 876645) (lf 876645))) (node (node (lf 100615985504407) (lf 3506479) (lf 7231952429390097743908) (lf 100615985504407)) (node (lf 93091568025198314593222676) (lf 1080980466318344259) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523156041) (lf 7084369478396991160372) (lf 44535523156041) (lf 44535523156041)) (node (lf 15503777959) (lf 738667307924226060) (lf 15503777959) (lf 15503777959))) (node (node (lf 18144022421519) (lf 3375445) (lf 8560262118987189125158) (lf 18144022421519)) (node (lf 3825639465) (lf 7822239225953552613400) (lf 3825639465) (lf 3825639465)) (node (lf 9003002017000365523092) (lf 1080969471202017344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194347) (lf 9002749776382260445198) (lf 16175194347) (lf 16175194347))))) (node (node (node (node (lf 1204357) (lf 7584194609) (lf 7969885230639977381902) (lf 1204357)) (node (lf 1297089473536073752) (lf 3375457) (lf 1044942872669356080) (lf 1297089473536073752)) (node (lf 833265998702641304) (lf 1080947480969461784) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441649815) (lf 1080981565829988424) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 10268778631) (lf 7852597337) (lf 9002749780780306956310) (lf 10268778631)) (node (lf 101716168335525) (lf 1080971123154092056) (lf 9076734940747651481668) (lf 101716168335525)) (node (lf 12953551032) (lf 6420241649148895789096) (lf 12953551032) (lf 12953551032)) (node (lf 8389369941) (lf 9002650693891923230728) (lf 8389369941) (lf 8389369941))) (node (node (lf 12013707411) (lf 3211535) (lf 1044936275599491104) (lf 12013707411)) (node (lf 131403384938639) (lf 918839882200670272) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053954476615417994) (lf 963864884029227052) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1990851) (lf 9002839845076273135624) (lf 1990851) (lf 1990851))) (node (node (lf 48929945346069) (lf 3277113) (lf 8560226089090658467876) (lf 48929945346069)) (node (lf 65424767508519) (lf 6715326495137909162008) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 8855401024664405458996) (lf 5839167571) (lf 5839167571)) (node (lf 15906726091) (lf 7969876222341210996748) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 2483101701) (lf 132506990739664) (lf 8707538824106122330132) (lf 2483101701)) (node (lf 125906229469349) (lf 3244397) (lf 1107999865461932080) (lf 125906229469349)) (node (lf 1466539) (lf 7527046288075924013086) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 8855446078252865290324) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 13624500363) (lf 139104597278908) (lf 7969876227838769135638) (lf 13624500363)) (node (lf 3154485291) (lf 1134993975838007326) (lf 9002947965552190685254) (lf 3154485291)) (node (lf 117111747289221) (lf 7822230227550390878248) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054863) (lf 8707538817509052563464) (lf 6376054863) (lf 6376054863))) (node (node (lf 117110136283283) (lf 3490079) (lf 1062968266563715104) (lf 117110136283283)) (node (lf 62126769446953) (lf 1135012670153392192) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510062301381) (lf 9298239971626505338924) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443580645) (lf 8707800026287440527368) (lf 16443580645) (lf 16443580645))) (node (node (lf 48932092846089) (lf 3260741) (lf 9076861023945032040484) (lf 48932092846089)) (node (lf 135802102669479) (lf 8855193843688383250456) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995510293) (lf 1135007169977581622) (lf 51132995510293) (lf 51132995510293)) (node (lf 110016824881924623227781164) (lf 6051198666989325418510) (lf 110016824881924623227781164) (lf 110016824881924623227781164)))) (node (node (node (lf 13221666949) (lf 139104664576181) (lf 828743699055116308) (lf 13221666949)) (node (lf 96218610196615) (lf 3375485) (lf 9002893914660080746552) (lf 96218610196615)) (node (lf 1548461) (lf 7527091324072197799966) (lf 1548461) (lf 1548461)) (node (lf 103971162662587912732344344) (lf 101163324604448) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 13758734477) (lf 925793) (lf 9003074039953478221846) (lf 13758734477)) (node (lf 90673421238059478307651620) (lf 1008900880973979692) (lf 8707836094666878156880) (lf 90673421238059478307651620)) (node (lf 126458200121538) (lf 1008898681950765096) (lf 126458200121538) (lf 126458200121538)) (node (lf 6510288929) (lf 7674584199774221926408) (lf 6510288929) (lf 6510288929))) (node (node (lf 47830836371475) (lf 3309863) (lf 8707610890496253411364) (lf 47830836371475)) (node (lf 8929043885775664726162) (lf 1135019264605519939) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806791) (lf 8855301942174068244526) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986798631) (lf 639588116121894924) (lf 7986798631) (lf 7986798631))) (node (node (lf 972878684850667656) (lf 3490125) (lf 7674728331454972461094) (lf 972878684850667656)) (node (lf 31339772813337) (lf 6715425574329711493144) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510599237781) (lf 1008911876090298432) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298240007368016167084) (lf 1062927584633028622) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 13355786375) (lf 16577781943) (lf 9076861015148939018260) (lf 13355786375)) (node (lf 26940786663433) (lf 810737553325326360) (lf 9076843020541638803512) (lf 26940786663433)) (node (lf 1564855) (lf 1080950779504295966) (lf 1564855) (lf 1564855)) (node (lf 680011) (lf 1098987168514752539) (lf 680011) (lf 680011))) (node (node (lf 11745222791) (lf 3211529) (lf 882796790993436704) (lf 11745222791)) (node (lf 34637904994343) (lf 864790088998453300) (lf 9076861061328427384936) (lf 34637904994343)) (node (lf 57729796874309) (lf 7822230229749414133804) (lf 57729796874309) (lf 57729796874309)) (node (lf 843843) (lf 882780298319101960) (lf 843843) (lf 843843))) (node (node (lf 118209782161559) (lf 3244337) (lf 8560118002699601379364) (lf 118209782161559)) (node (lf 134702322573461) (lf 1008923977362178134) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434569) (lf 8855256909476329340980) (lf 62127843434569) (lf 62127843434569)) (node (lf 7047028777) (lf 7969732107153134878732) (lf 7047028777) (lf 7047028777))) (node (node (lf 86441664369572614550798350) (lf 3539285) (lf 8707908129171172032550) (lf 86441664369572614550798350)) (node (lf 4362543129) (lf 7527136356769936703512) (lf 4362543129) (lf 4362543129)) (node (lf 48934106488855) (lf 8855392024062220468288) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194287) (lf 8707610878401625505806) (lf 16175194287) (lf 16175194287))))) (node (node (node (node (lf 1204359) (lf 62129454063665) (lf 8707836058382994440206) (lf 1204359)) (node (lf 1368227) (lf 3309923) (lf 1107993268392067120) (lf 1368227)) (node (lf 499755) (lf 8855446045267516456984) (lf 499755) (lf 499755)) (node (lf 135804653068487) (lf 1135019264605536332) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 11342520453) (lf 860217) (lf 9002758787979561713686) (lf 11342520453)) (node (lf 128105521160359) (lf 864780749256523806) (lf 9002983993249698086980) (lf 128105521160359)) (node (lf 680003) (lf 7527046293573482151976) (lf 680003) (lf 680003)) (node (lf 16980386013) (lf 6124985639985762959368) (lf 16980386013) (lf 16980386013))) (node (node (lf 945853788350218387) (lf 3326223) (lf 936856480001851424) (lf 945853788350218387)) (node (lf 1071961176664260750) (lf 954868685058244672) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162629) (lf 7896125292435443646508) (lf 59928820162629) (lf 59928820162629)) (node (lf 1876069) (lf 8560172030501967134728) (lf 1876069) (lf 1876069))) (node (node (lf 31337759301641) (lf 3440955) (lf 9076734923155465437220) (lf 31337759301641)) (node (lf 34638307581975) (lf 8264852997332330070040) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150867) (lf 864791188845625398) (lf 14430150867) (lf 14430150867)) (node (lf 15772246187) (lf 7674737324360576057356) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 4630618117) (lf 16443662547) (lf 1062930883167911956) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 3285391) (lf 1098997064119550000) (lf 8412526040113757855906)) (node (lf 4362575917) (lf 7084333437505344225310) (lf 4362575917) (lf 4362575917)) (node (lf 48934106505241) (lf 9298167937122211463254) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 1207006482449645572) (lf 16577847487) (lf 8560181045397803286550) (lf 1207006482449645572)) (node (lf 15772000427) (lf 1008898681950724136) (lf 8781623065464292442182) (lf 15772000427)) (node (lf 1026932878448541828) (lf 819747495990444072) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1843423) (lf 828737101985218568) (lf 1843423) (lf 1843423))) (node (node (lf 99516071190661) (lf 3244321) (lf 1071984262045827104) (lf 99516071190661)) (node (lf 11216124835161333678124) (lf 123156241842248) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306155323533) (lf 9297969756748374245422) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676933) (lf 8560262102494514708488) (lf 15906676933) (lf 15906676933))) (node (node (lf 101715094462613) (lf 3211591) (lf 936839987327270950) (lf 101715094462613)) (node (lf 135801968418967) (lf 7895981166252251250712) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762089264516544363790356) (lf 1080963973643878454) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104127639757) (lf 7305586271203111387150) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 1543577607) (lf 134705544077493) (lf 8707691946493453205524) (lf 1543577607)) (node (lf 127005875364007) (lf 3473789) (lf 8707755016679445807160) (lf 127005875364007)) (node (lf 4362592311) (lf 864777994706092062) (lf 4362592311) (lf 4362592311)) (node (lf 123709622493337) (lf 118755510911008) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1171471) (lf 1729450434148171840) (lf 828752495148040224) (lf 1171471)) (node (lf 95119232770189) (lf 1135001672419401772) (lf 9003074071839315427408) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 9298077839840896450600) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709890961617) (lf 8781388844198808289288) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 84023517438318590189256710) (lf 3391789) (lf 891802890870849572) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 123151745400899) (lf 31339638464533) (lf 31339638464533)) (node (lf 61029271330887) (lf 8265060175009817395246) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577798375) (lf 9002650696090946486284) (lf 16577798375) (lf 16577798375))) (node (node (lf 12684796045) (lf 3440975) (lf 9002893904764476096550) (lf 12684796045)) (node (lf 4362543159) (lf 810731501045317656) (lf 4362543159) (lf 4362543159)) (node (lf 134705007206597) (lf 7822338327135587500096) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298240007367613317292) (lf 6789140487533087719438) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 11208417415) (lf 7986913385) (lf 972859988789952534) (lf 11208417415)) (node (lf 57727112241161) (lf 864780748853870616) (lf 9076897063737167347768) (lf 57727112241161)) (node (lf 1581121) (lf 8855355976573503766558) (lf 1581121) (lf 1581121)) (node (lf 1827037) (lf 630578717843881992) (lf 1827037) (lf 1827037))) (node (node (lf 14026924173) (lf 3326217) (lf 101158828245024) (lf 14026924173)) (node (lf 61026184060943) (lf 1135006070465912884) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259970569) (lf 7527091331768779194412) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 1044909887320358920) (lf 1892581) (lf 1892581))) (node (node (lf 118208171532423) (lf 3391797) (lf 7969876235535350530084) (lf 118208171532423)) (node (lf 134702591025317) (lf 1080987066810892384) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192781) (lf 7822284277342989189172) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957033582820) (lf 9002758782482003574796) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 104464276177038) (lf 3473751) (lf 9076861025044543668262) (lf 104464276177038)) (node (lf 101717107974313) (lf 8265006119719660945432) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215151174) (lf 9298122889031309770816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 936826793187737614) (lf 1974385) (lf 1974385)))))) (node (node (node (node (node (lf 286725) (lf 62129856913489) (lf 1107963581577953294) (lf 286725)) (node (lf 35736342749209) (lf 3359067) (lf 1044936275599491120) (lf 35736342749209)) (node (lf 106115288703145) (lf 963853888912949272) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441748167) (lf 1080976068271767624) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 40134926082057) (lf 974905) (lf 7231862349700968775702) (lf 40134926082057)) (node (lf 57728185999397) (lf 83568118751256) (lf 8781541999571487998020) (lf 57728185999397)) (node (lf 4362543137) (lf 8265096195010743402526) (lf 4362543137) (lf 4362543137)) (node (lf 1728715) (lf 6051171642093026263048) (lf 1728715) (lf 1728715))) (node (node (lf 114358739894408) (lf 3522827) (lf 127550328537120) (lf 114358739894408)) (node (lf 91277957943850287122169894) (lf 1008913531129298998) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 99135754527527676485877828) (lf 864785691690139692) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925351) (lf 7231952413996934955016) (lf 1925351) (lf 1925351))) (node (node (lf 7896026202252887867526) (lf 3359031) (lf 7969885242734605287460) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 1135030264486920288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078755400) (lf 98961281581108) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 131957033566376) (lf 972854491231944716) (lf 131957033566376) (lf 131957033566376)))) (node (node (node (lf 1597579) (lf 132507192074449) (lf 8781713106670514438158) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 3228009) (lf 1071965570347876400) (lf 88253503491431971867082756)) (node (lf 1007667) (lf 7084306415907579953182) (lf 1007667) (lf 1007667)) (node (lf 9076770979996205891734) (lf 9298167931624653324364) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1006739467) (lf 1007723) (lf 1071939182068629526) (lf 1006739467)) (node (lf 128105521160329) (lf 954849988058832926) (lf 9003074065242245660740) (lf 128105521160329)) (node (lf 1613893) (lf 7084333443002902364200) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 8559955857719852957704) (lf 16980353229) (lf 16980353229))) (node (node (lf 10182981044251920580612) (lf 3277079) (lf 936857579513495584) (lf 10182981044251920580612)) (node (lf 62125695688749) (lf 1008911876090232867) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947084) (lf 8855392013067104190508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852630117) (lf 7969885227341442498568) (lf 7852630117) (lf 7852630117))) (node (node (lf 48930482233365) (lf 3375425) (lf 9076770951952484466724) (lf 48930482233365)) (node (lf 93696104703966975552176150) (lf 6715371531134182948888) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8929188018558074372242) (lf 8265006136212335362102) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727060930605) (lf 9002947933666353479692) (lf 68727060930605) (lf 68727060930605)))) (node (node (node (lf 10000343173) (lf 2007157) (lf 7305649324896429572116) (lf 10000343173)) (node (lf 30239724216359) (lf 3482023) (lf 1099008059235991600) (lf 30239724216359)) (node (lf 12953559221) (lf 7084360459103108497438) (lf 12953559221) (lf 12953559221)) (node (lf 5973385289) (lf 828744803063103510) (lf 5973385289) (lf 5973385289))) (node (node (lf 13758472331) (lf 135255903944894) (lf 8707836062781040951318) (lf 13758472331)) (node (lf 26941055131685) (lf 864785697394393132) (lf 9076843028238220197958) (lf 26941055131685)) (node (lf 43435608825863) (lf 8265006128515753967656) (lf 43435608825863) (lf 43435608825863)) (node (lf 1843297) (lf 1062924286098145288) (lf 1843297) (lf 1843297))) (node (node (lf 14295670933) (lf 3260709) (lf 747687701318516772) (lf 14295670933)) (node (lf 3691405331) (lf 954875276826345539) (lf 3691405331) (lf 3691405331)) (node (lf 8117504253868195217548) (lf 8855256906177794457646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1892455) (lf 8781695088973470040072) (lf 1892455) (lf 1892455))) (node (node (lf 101715094446217) (lf 3375433) (lf 1107976775717486630) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 7527055291976643887128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530437) (lf 8855446061760190873654) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104396091597) (lf 747675606019473422) (lf 139104396091597) (lf 139104396091597)))) (node (node (node (lf 4764852231) (lf 1135041811574325428) (lf 8560181044298291658772) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 711652308504789016) (lf 8781587028970692018232) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 8265006123018195828766) (lf 4228243487) (lf 4228243487)) (node (lf 123159866687640) (lf 134148203610139) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 9961448981879698046982) (lf 3260675) (lf 1044925280483049504) (lf 9961448981879698046982)) (node (lf 1062952877763674276) (lf 1008901984982138926) (lf 9076843038133824847960) (lf 1062952877763674276)) (node (lf 48933703852103) (lf 8265105207707556298792) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709958062288) (lf 7305658325498614562824) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 100615582834835) (lf 3359023) (lf 1071946878650023972) (lf 100615582834835)) (node (lf 93091568025198314593337380) (lf 963886881576763476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929432590) (lf 8855446057362144362542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911015) (lf 891789696731185164) (lf 16040911015) (lf 16040911015))) (node (node (lf 14765490316) (lf 3244369) (lf 9002902911963730853926) (lf 14765490316)) (node (lf 35737953542169) (lf 819738699897421848) (lf 35737953542169) (lf 35737953542169)) (node (lf 8117540287063797563540) (lf 954868679756595264) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 110620845065368920025317422) (lf 8560027918612425900046) (lf 110620845065368920025317422) (lf 110620845065368920025317422))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7584194665) (lf 7969876223440722624526) (lf 77978150488493595035746308)) (node (lf 1297071879269629976) (lf 3490139) (lf 891820483057057840) (lf 1297071879269629976)) (node (lf 7084382990303170461848) (lf 7822338305145354944536) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804653084887) (lf 1008922871206674504) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 79791760605869319544422404) (lf 958569) (lf 8560027923010472411158) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 1008889885857701912) (lf 8707800059272789360708) (lf 57727649128457)) (node (lf 106115624304824) (lf 8855446048566051340318) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321741) (lf 7969633025762309292040) (lf 6510321741) (lf 6510321741))) (node (node (lf 1204243) (lf 3260685) (lf 891813885987192864) (lf 1204243)) (node (lf 131403384971431) (lf 105557948653632) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302214667) (lf 8855301941074556616748) (lf 5302214667) (lf 5302214667)) (node (lf 1990891) (lf 8560117987306438590472) (lf 1990891) (lf 1990891))) (node (node (lf 18143619768341) (lf 3506487) (lf 9002902910864219226148) (lf 18143619768341)) (node (lf 9002857885867424645268) (lf 6346391613663047041048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16175079633) (lf 8265096207105371308084) (lf 16175079633) (lf 16175079633)) (node (lf 7315742763) (lf 8707691942095406694412) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 1089541) (lf 1085498367919587536) (lf 675621310113693716) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 3539307) (lf 1062963868517138480) (lf 88255274414894044026257412)) (node (lf 1548459) (lf 8264898036627138740254) (lf 1548459) (lf 1548459)) (node (lf 48934106603593) (lf 1135030259721961550) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 13624254603) (lf 139104664527037) (lf 9002839852772854530070) (lf 13624254603)) (node (lf 1044936279962468488) (lf 1008913529518686238) (lf 8560226107782356140102) (lf 1044936279962468488)) (node (lf 97926681115941660810297348) (lf 6715425583125804515368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338135) (lf 7231799291609604079624) (lf 6510338135) (lf 6510338135))) (node (node (lf 117108257235091) (lf 3408159) (lf 1098987168514752544) (lf 117108257235091)) (node (lf 35737416605737) (lf 1080969474624847936) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886871749) (lf 9298122878036193493036) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852564517) (lf 9002902895471056437256) (lf 7852564517) (lf 7852564517))) (node (node (lf 31338296188937) (lf 3178821) (lf 9076843009546522525732) (lf 31338296188937)) (node (lf 105015777091751) (lf 756688305516773400) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610181) (lf 100060793208886) (lf 64327403610181) (lf 64327403610181)) (node (lf 110016824881924623630630956) (lf 8781713105571002810380) (lf 110016824881924623630630956) (lf 110016824881924623630630956)))) (node (node (node (lf 11074117765) (lf 7852433461) (lf 8707601874500905631764) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 3449251) (lf 7969876246530466807864) (lf 88859811120682653817520134)) (node (lf 12685058221) (lf 8855247890182446678046) (lf 12685058221) (lf 12685058221)) (node (lf 53332287234073) (lf 90168208162848) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 13758472325) (lf 8389533793) (lf 8707908120375079010326) (lf 13758472325)) (node (lf 59926672416781) (lf 918828892922937388) (lf 9003083073541012045894) (lf 59926672416781)) (node (lf 98531217785703672605851654) (lf 92364211814440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510321697) (lf 6789140484234552836104) (lf 6510321697) (lf 6510321697))) (node (node (lf 47830836387863) (lf 3211559) (lf 7674593222366639472676) (lf 47830836387863)) (node (lf 16308936883) (lf 1080976071694614604) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 7822284274044454305838) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927751) (lf 9076861008551869251592) (lf 7449927751) (lf 7449927751))) (node (node (lf 828746454143238280) (lf 3391821) (lf 8560118003799113007142) (lf 828746454143238280)) (node (lf 1515577) (lf 8264925054926368129048) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 105558351347776) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127590573) (lf 891790796242812942) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 9597689991) (lf 16577880279) (lf 9002983966861419020308) (lf 9597689991)) (node (lf 22542605918217) (lf 783709901133471768) (lf 9076770962947600744504) (lf 22542605918217)) (node (lf 1581247) (lf 954849988058873886) (lf 1581247) (lf 1581247)) (node (lf 761883) (lf 891820486613844036) (lf 761883) (lf 761883))) (node (node (lf 10671480971) (lf 3482023) (lf 1107975676205760544) (lf 10671480971)) (node (lf 1433647) (lf 1080971124630487086) (lf 9076897081329353392216) (lf 1433647)) (node (lf 48933166964745) (lf 8264925065921484406828) (lf 48933166964745) (lf 48933166964745)) (node (lf 827459) (lf 8707610875103090622472) (lf 827459) (lf 827459))) (node (node (lf 118208171548823) (lf 3522863) (lf 7305739405685070168100) (lf 118208171548823)) (node (lf 101716973740197) (lf 1135023662652096579) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 819754093060210740) (lf 53331750412365) (lf 53331750412365)) (node (lf 1908841) (lf 6789140486433576091660) (lf 1908841) (lf 1908841))) (node (node (lf 86440483642843358226989070) (lf 3391829) (lf 8707836071577133973542) (lf 86440483642843358226989070)) (node (lf 3825639449) (lf 8264961083723387158552) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834291348) (lf 1135012667535769664) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192090799) (lf 9076536752677232869390) (lf 132507192090799) (lf 132507192090799))))) (node (node (node (node (lf 1335429) (lf 62129722499121) (lf 8560181040999756775438) (lf 1335429)) (node (lf 303139) (lf 3408225) (lf 1062957271447273520) (lf 303139)) (node (lf 864792845495894168) (lf 7896161310237346398232) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 135804250415255) (lf 1135030259721961544) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 11342520455) (lf 7852597305) (lf 9076536757075279380502) (lf 11342520455)) (node (lf 92919941079177) (lf 1134990677303123992) (lf 8560262135479863541828) (lf 92919941079177)) (node (lf 565315) (lf 6641602578033813061672) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 5534689829625983565832) (lf 8389369933) (lf 8389369933))) (node (node (lf 14161191059) (lf 3244303) (lf 1062950674377408544) (lf 14161191059)) (node (lf 855780147877691534) (lf 918841539252813888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679437) (lf 1008900880974020652) (lf 1679437) (lf 1679437)) (node (lf 1990819) (lf 7305793433487435923464) (lf 1990819) (lf 1990819))) (node (node (lf 18143619768329) (lf 3309881) (lf 8707800041680603316260) (lf 18143619768329)) (node (lf 65424767508503) (lf 7084261376612771282968) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704933395) (lf 8855446060660679245876) (lf 5704933395) (lf 5704933395)) (node (lf 15906726059) (lf 8560172032700990390284) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 4630585349) (lf 1990771) (lf 738671705165398036) (lf 4630585349)) (node (lf 99517413499013) (lf 3309933) (lf 1044953867785797680) (lf 99517413499013)) (node (lf 104466222563498) (lf 8264916051025648255006) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510288983) (lf 9298167936022699835476) (lf 6510288983) (lf 6510288983))) (node (node (lf 909820592747806859) (lf 139104060407996) (lf 8560172038198548529174) (lf 909820592747806859)) (node (lf 3154468875) (lf 864783498371137576) (lf 9076734941847163109446) (lf 3154468875)) (node (lf 125908377182341) (lf 8264952085320225423400) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376054815) (lf 738665108095631368) (lf 6376054815) (lf 6376054815))) (node (node (lf 10268876933) (lf 3522847) (lf 1071975465952673824) (lf 10268876933)) (node (lf 11215908654132681343016) (lf 1135012667535679552) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 130306155323589) (lf 7084360467899201519662) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241477) (lf 8781587002582412951560) (lf 15638241477) (lf 15638241477))) (node (node (lf 84628054252200188107210772) (lf 3293509) (lf 828753594659766310) (lf 84628054252200188107210772)) (node (lf 135802102669463) (lf 7084324427007554584600) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327672045589) (lf 8265060179407863906358) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104396091627) (lf 6051207674188580175886) (lf 139104396091627) (lf 139104396091627)))) (node (node (node (lf 13221798021) (lf 139104664461525) (lf 936830091722620948) (lf 13221798021)) (node (lf 127005338443943) (lf 3391869) (lf 7674737348549831868472) (lf 127005338443943)) (node (lf 16980091053) (lf 819741998834958366) (lf 16980091053) (lf 16980091053)) (node (lf 123709622509781) (lf 107760394469408) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 11610988677) (lf 925761) (lf 9076861016248450646038) (lf 11610988677)) (node (lf 90673421238059478307651596) (lf 1080958479508570156) (lf 8781623070961850581072) (lf 90673421238059478307651596)) (node (lf 117661100425350) (lf 1080956277062434856) (lf 117661100425350) (lf 117661100425350)) (node (lf 6510223393) (lf 7969732104954111623176) (lf 6510223393) (lf 6510223393))) (node (node (lf 47832446984211) (lf 3326247) (lf 9002758795676143108132) (lf 47832446984211)) (node (lf 1482805) (lf 1135019269370642508) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 9298023799943902789678) (lf 44535523106831) (lf 44535523106831)) (node (lf 6912794663) (lf 7231763265011608305676) (lf 6912794663) (lf 6912794663))) (node (node (lf 972878684850651272) (lf 3539277) (lf 7969876236634862157862) (lf 972878684850651272)) (node (lf 3825655861) (lf 7084360455804573614104) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771141) (lf 1080969471201968192) (lf 134704738771141) (lf 134704738771141)) (node (lf 8855504637150434525356) (lf 1071934784021987342) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 10134610055) (lf 16577650871) (lf 738672804677025814) (lf 10134610055)) (node (lf 57727649128487) (lf 810731500307120152) (lf 8781713129760258621496) (lf 57727649128487)) (node (lf 12819226783) (lf 1134993975838048286) (lf 12819226783) (lf 12819226783)) (node (lf 1007699) (lf 1098987168984891462) (lf 1007699) (lf 1007699))) (node (node (lf 11745353871) (lf 3227913) (lf 1044926379994693664) (lf 11745353871)) (node (lf 26941189316623) (lf 98960878886964) (lf 9076897090125446414440) (lf 26941189316623)) (node (lf 44535120437257) (lf 8264952087519248678956) (lf 44535120437257) (lf 44535120437257)) (node (lf 843811) (lf 891787497708060680) (lf 843811) (lf 843811))) (node (node (lf 100615985488019) (lf 3260721) (lf 8707691955289546227748) (lf 100615985488019)) (node (lf 103916265447589) (lf 1080981565829988419) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192783) (lf 864790089333997620) (lf 62128917192783) (lf 62128917192783)) (node (lf 108807456308923179341512744) (lf 8560027917512914272268) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 86441664369572064459407374) (lf 3359063) (lf 9003056034351061729318) (lf 86441664369572064459407374)) (node (lf 3825541145) (lf 864774696573861912) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254295) (lf 9298113881832055013440) (lf 65426915254295) (lf 65426915254295)) (node (lf 16040943791) (lf 828740400520232974) (lf 16040943791) (lf 16040943791))))) (node (node (node (node (lf 1335431) (lf 7583965233) (lf 8781623034677966864398) (lf 1335431)) (node (lf 1400995) (lf 3342691) (lf 936857579513495600) (lf 1400995)) (node (lf 1007677) (lf 9298167903037351002136) (lf 1007677) (lf 1007677)) (node (lf 135804116066455) (lf 8855392030659290234956) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 92919001325701) (lf 729145) (lf 828744798566744086) (lf 92919001325701)) (node (lf 128104447402121) (lf 864777994370547742) (lf 9076770969544670511172) (lf 128104447402121)) (node (lf 1614019) (lf 774711500119310376) (lf 1614019) (lf 1614019)) (node (lf 1843421) (lf 6789068426640514777096) (lf 1843421) (lf 1843421))) (node (node (lf 1220629) (lf 3195157) (lf 972885277557686304) (lf 1220629)) (node (lf 1071961176664227982) (lf 954868679756505152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 8265060173910305767468) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726437) (lf 8707745983091911983112) (lf 7315726437) (lf 7315726437))) (node (node (lf 48929945346057) (lf 3473723) (lf 8560262117887677497380) (lf 48929945346057)) (node (lf 65424633159703) (lf 8855148807692109463576) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 7527136373262611120182) (lf 16309199059) (lf 16309199059)) (node (lf 1071986469458493610) (lf 7969885229540465754124) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 2483200005) (lf 16443662515) (lf 6125057704176870785044) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 3309935) (lf 1062977062656868400) (lf 8412490009117514285188)) (node (lf 8389140541) (lf 7527055295275178770462) (lf 8389140541) (lf 8389140541)) (node (lf 5973401625) (lf 9298239994716249522262) (lf 5973401625) (lf 5973401625))) (node (node (lf 9887797121270128132100) (lf 16510730462) (lf 8707754997987748134934) (lf 9887797121270128132100)) (node (lf 11745452171) (lf 1008913530189774888) (lf 9002983994349209714758) (lf 11745452171)) (node (lf 1026937276495052932) (lf 8264961092519480180776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15101321375) (lf 882780298318970888) (lf 15101321375) (lf 15101321375))) (node (node (lf 117108257235077) (lf 3277089) (lf 1099005860212703264) (lf 117108257235077)) (node (lf 11216124835161333678120) (lf 123151745351747) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 130306960629957) (lf 7084369475098456277038) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676901) (lf 8707836055084459556872) (lf 15906676901) (lf 15906676901))) (node (node (lf 119307280507029) (lf 3227975) (lf 972868784883105830) (lf 119307280507029)) (node (lf 135802505322663) (lf 8264916047727113371672) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 8265096208204882935862) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127639725) (lf 7969669057857863204878) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 2617319431) (lf 1135041812513980628) (lf 7969876226739257507860) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 3506557) (lf 8781541992974418231352) (lf 6715398561535624495238)) (node (lf 4362592303) (lf 7527136360068471586846) (lf 4362592303) (lf 4362592303)) (node (lf 123159866687700) (lf 129750627352608) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 25840603750411) (lf 3162371) (lf 882795691481792544) (lf 25840603750411)) (node (lf 130303739125901) (lf 819750800632234030) (lf 9076861048134287851600) (lf 130303739125901)) (node (lf 44535120453701) (lf 1008898681950814248) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764496) (lf 9002749773083725561864) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 84023517546404981246148614) (lf 3440941) (lf 936838887815643172) (lf 84023517546404981246148614)) (node (lf 64325255864357) (lf 123158389325902) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028197523471) (lf 8855355985369596788782) (lf 61028197523471) (lf 61028197523471)) (node (lf 15638257863) (lf 6051207673089068548108) (lf 15638257863) (lf 15638257863))) (node (node (lf 14832279693) (lf 3457359) (lf 7674737338654227218470) (lf 14832279693)) (node (lf 31339772715033) (lf 7822230218754297856024) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510330671253) (lf 7896125303430559924288) (lf 121510330671253) (lf 121510330671253)) (node (lf 1957999) (lf 7231862345302922264590) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13355901063) (lf 7986913369) (lf 1062931982679539734) (lf 13355901063)) (node (lf 31339370061861) (lf 864774695835664408) (lf 7674737355146901635140) (lf 31339370061861)) (node (lf 4362592289) (lf 9298077834343338311710) (lf 4362592289) (lf 4362592289)) (node (lf 1810643) (lf 7674476113383164837896) (lf 1810643) (lf 1810643))) (node (node (lf 14026924169) (lf 3358987) (lf 107756703318048) (lf 14026924169)) (node (lf 25841409253391) (lf 864791194952532022) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333810761) (lf 8264961094718503436332) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925349) (lf 1062924286098276360) (lf 1925349) (lf 1925349))) (node (node (lf 118209782210711) (lf 3424565) (lf 8560172045895129923620) (lf 118209782210711)) (node (lf 134702591025301) (lf 1080987063388209219) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396644407632502292552) (lf 7896071253637961613364) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1080992019110461608) (lf 828739301008605196) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 122056462221454) (lf 3490135) (lf 882806686598234160) (lf 122056462221454)) (node (lf 101717107974297) (lf 8855301930079440338968) (lf 101717107974297) (lf 101717107974297)) (node (lf 103366625961301253300994070) (lf 8855446067257749012544) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856946281) (lf 972855590743572494) (lf 62129856946281) (lf 62129856946281)))))))
set_option maxRecDepth 524288 in
private def p40908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16bc257462986c204a2313c6270d0618a2a48c08126dd523e41d87410e3552362d884aea903125c03584e30bf651f4a40815ea917066487154898e82175c9f75313893e4c4aa43c19721c55216450889522e20dfc8cd5483806a00c47b9415d893213440ae9481a8be2702a3fc19f0bea301aa3ec7530bf61342a3dca1311f551e60e1807101450f2e3b4807509b50f261e48431079551de03181ed02b951d639a8782a7af085c9eb5469843251a2a39c21905ee0934073947192a251be5248916a8db00440c1546b843209e4126940d011d51a63a68069049d519e25084d4a8cb086408881930726093ca31c15f28c3254ca2fca3d124d0e3e03d84d887170e3c216838aa8bb1a6435d86e093ef02044fb545b82761a942f454598c261352a2bc7370ef9515621f843b087a33eaa29c67d28a311d44615039831240e40d59112831306a40da903a830b062400e8184a89f513ca2890e7050a4452a28c28905224372a27cec51d7a0a1c75b544d8436013c11d544b87d60f4c1f28be490cf0fdc1f98bd690c7219c38088628fbb008c064931e8fb31f7437f87d8a89310ac4624961948e2582a23c84d109e37da4b2c9ad12c9511615a8308a8871d1412154418b9e1a22a1fc83b10c150f641d874110c150ee21594398d7e080aa1bc47308ee099aa1ac471078550ce0898182a86311b4247542f934a28aa115c21700760b44115542d82260522a15c83b10c950a62368490a7d310a49f48a54a6674ccc34454238266508aa13c76b04cd1ba6217843309211b9e374867d0dcd268e21489ad1345262e527898aa84b127c3a084c10d4a178c0f254238d4a0792a10c59f1089507e10f82bb00594fde03093f6872b0e54127541d88d61232a0dc75725df1264267527d893e12f40098514a4df49f444b889524dd49f693e88a125dd501601a9404a833017c0368f2ea82f0d2c21b5415910221fc9345413843a1d9c38d54118432065c1cf8089281f093ca06d30f11e5502e08d860b0b4d502614d876700e6098aa03c0a300de0422a02c21709d609bc02f822b280702344a1c9432803294c47a4975949225d29ffc777049a4ff69878a22a7f729444b853f3a7da4fcc04653f9a7ca27929fbc499099e02349fac9bb27e7294447953f194b627c652789f0a7df127c02584bea7db126410c894d1376093c43584d0a7d71d6c3bf53e994c22662117c217269208ba9f3c49709594f9652889baa7c74f8c9f290f704d6439a9f2c28304ee43629f1d0db220e09c487853e19bae31d41038c0aa7bf085c11553dd8eb61df29edc4970e4613d425653d9907a1a229ebc35d0e4a00fc11653d590b622d29e9c50d0d1e14929e8c6c508f6231298bc473262d4f3e360887711854f3646083b5063d4f2e0ec8465029a07ca9e4c1d908ce03940fa53c790ae214c38d53c588de1af44618763089a1a7445b8793276d4f0e35e93c188de23129dfc601277b23b449853bb9192307a9dcc6a7116d4ede45a88b710761cec38d4495843601243a1837d05420902249c4950856124a9dac0550975238e00788e311c14ece3cc851489bb01fc26e4929949e24a226ec4a10c3e1da426e53b188f2231a9d7c73709714eb639c82990f014eae10e83b3053a09929d4c72504554e9e250937aa74b11d446045dd8b9a177434453a38ed220ec1db8878a7430d4c21b539f8d42152a9cec4a10ebe136a9cdc34b07894e6602a8148a72f01542f18148a72b008c0c153938226061a4caca3d13294e46250937ea71f127c10d805700594e362ce8688a717294c48f4a3994a228e29c4c74500ae12f29c3ca13136d4e165298942a70720ec43c538187a22e929bfc61509ad4df63af9376a6f7185426d494b80a60e0c0a448eb91d6252a9aad355095d281651e8a04a6f3128426b5377894213629b7c4a126dd4d9635986b91a4524b69b2892ca6eb158c9b9c8ef12654dc613387670ed6231a9b7c76d09b14db63b58264a6d708741335369822606029b3c45525fd4d965308a14a6c70514099802c827f04bc09f802ca6c30ae418e52ff8d4a4bfa9afc4a109b94d76250876d09b94d6e10e876d04cd4d662258490921b29244865357889a1242490c9210251276653089d8a6ab04a44da9353947a248251aca491469261641d885e91e323c44c2535194a626c24fbc76d04c9277e53089f691df23bc4ef495d94b225724ffca1913fd23b647689faa69f27fc50c898ea69b1aa49a5c44b03cd4d264db8a131291036e35480daa68f1aac9a2c45903cd4d0e4bf8a4f14b54d0615c83188f0f1d743be47858f0a1bf43c34a4591de291299fc44909194cf62049302a677087c1108436a6730ae4175432181ba0c8299bc45d26394cd6118844f05c94cce08d820092fb29644be533189461294344532f9076218a996c6310b2a16fa995c5950c014ca603f84d8a64f0d2c992c2b9089e10da991c3f507d22f62990c4510272079298fc1e703c611440a4531d868a0e9298dc40503a94c660a081d6a62f05b410053158e6a1df2989c741097d4c464a0930f94a225324d5c8f1135525be478896e92d7291c4b5496794c2259a986c11300594c2e2ce85e894af296452b5309934e4c1e530892c926b286449a5305880e4c0e223848ca603113c17340db81b611540f352ff8276079297ec70f0e0e08040b7816d10f1) (ReplayFast.packedGroup 6 0x2714a3e908b275652de4439170932f4614a4c871d132e464ca5b914f297245ec24f80610e3a457c378808d005e520c9c9c54309791bc637886eb11f6284c4aa824d05de0be48cc8823272552e603080370e5a0234a5c919aa96f0874a77821d2326461403094de932f0184a4c871d0de21bbc37594c127ee023447a88fd11f623cc52989a51426294447089c512aa265c4bc892309a217c4a5b914f049a53ac3be54b7843a53bc10e871d296e1dfc13187fd29aa0bbc19f915ea96f53048af94d90e3a1bc4377883b10f20e4412983c121160674a6881112092176c4328357090a0fe2a4cd1970e5245ec24f94990ebe1362a4cc6eb230a0184a4c93f38ec21d748a7919d293653049f9549980c2465c394917b0e4e466c38e86ef0dd6542c8c9949911fa26944e294b7233a52e641d94b8a933526400054b98dde1bac47e88fb134a284c4e2895509a252e42f885f529d2453aa85c061093e53042eb808d097e4ebc47e8051134a271426885f10cbe1a6ca84c54b0ea71a143724395a32a1d4c1ca54f1833e0174a785507843a0992a82c75f2a071cdc3c154f1806e524ca00808aa9bb53748b84753a6fa4614134875322e253c4a80d14f29ff09d48af54fd90f6466aa79c061093217d426889bb1382294451e88f3124e53caa7dd19b29f321ec8ce54f7a09253d60d190e2a9e3018424c821d0ec24eac132908b07220ed48ce947d0bf626ec4e08a51147a23cc49394f12326067ca79c08b000a057aa78c0612982521c04547538516457a1cad19526fa1d4a049c755072902463c987d6800302440008092a9df45c414e94ed876a0992a75c82329ce46629c9c7930ff5286e0de93928ea7465450d8752a9bf06d404888fd11f6269450989c512f2537c13382ef22be53243be54dfa96e46743b084990e660f0484585f509a21d3c8cc88230f264fac12987faa9931ff4a6454d5890a457aa67c49f29a9286e8c28733299e45c4a6f914f143600bc01b8033290653048bd90492326127c2a184c10bc652f250dc75704320184a75824d05de126404693f711ea23f44798a53134a294450d89c527da46743ae94b90e1e20dc37d87e32332208c3fd54eb80c212644ab894d134a29444e288f309a20244046863f2982464aa6fc061093208743b093ab053a422c13283b5233a51f444289bb2326294447994c2a99f018444f91932982023447e88fb11e626945098a51138a2554a67914f0eae4fb48ce875d29b652e2a67c061113e464ca60808d11f6284c4bc899711ea294c4d88733043a1d84a67839107ba537aa67d4c722be530424c94eb299e06340ce81a92116412430b9392a99f1264a6754eba982457c1e0908b033a533aa74c8790782422a3a9d19526fa1d4aa73c2f922bd538624b8037095e524c2d894e123360dfc82454e5910a4672a71c2c1086d5006a0089b0a9c300dc25794930b52466c39a942aa9bb227c8c954cd84321d541cf824ea97f07b48714753a32e46548c2849900c252fca60808d11fa23ec4d28a13138a25543a983910f1a453ca669171076a0ecc8ce947d2115533603091952982023447e89a5138a1264a66908b28fa067447d8a130ea6265c47a8a53136246748ca83910932533c8af54d580aa12faa67c893090a466c1fc873510760d5c43285a90bae5352a66c0612982023447d8a1312aa1d4c1c8878d229e25e4a6694c7910e46723c6c2190eae093a3a9c0612982023447d8a1312f2255447e89a5138a23d452988e1093202143a9908b28fa4674a67914f04321d5c12784d1049a457c0ab82ef05ee0be40078fe32332029445e88bb040203e23a9c8fb142625e44798a510ea645c40e2878d298e453c3c7c76127551e3647d8a1312f2255447e89a5138a23d452988e114361264730875d299a185c8a78879030e08643ab941b106e043c37d84d1049a457c007878b0f1a1e3c35a82f70aca276c0868a59017224040544753a9ba46743a993ed1102453c8cd873522be534c3b0821d29bf457c13382ef067e1ff43be54dd8eba185c43c94db90765366449919aa9af16a42ec94d5895e45eaa69c48321c553460ad800f03d6029407080f91fc5533e3b0821d04ca099c14e82ef22be532c8b854cd8ec208749d583c122e2099c177915f29972054a64c485067d5306017803700665302a63c757093223f44d289c509a217c40c294c588f61b1446154c3812202340c8802f006e5306824917b0bb2127c39b84bea81f08640ce8393281e0242a5fd18500c2464c44f9171297e453c10e8761053a4eac132908b076a067c8ce809127ea52daa5fd193230a526c3ae80612932024447e88fb134a284c4e28955297220eca5ec891233552ee17b824ca973126410c8757049e13441c885f110f1526e8c2919300c24674a5b89bb14a223cca4d54b789321d4c2f984d0a96b11eca59c6c5040152c600880210e82175c25f54afa6a226f2a56c88f233552ae008801d2953176c1bf8148a94f08640cc839304f6056ca30824ea94b220c8ce54a390f21d8c9e154a194262552a4fc18d039a071c8c990490bea04440ae549d8d0a1512004c6110c161a22003c07d229e01fc8c2875700ee3f8c0018001000e002417b9473049a07ac4ab89a5138a13442f885f3030a0edc8ce549b812252660d890e2a92f0be412654958e1e217aa49c4970e5a)) (q (ReplayFast.packedGroup 6 0x1d5c24c91930bea13444dd8a51140623cc76a94f301160e7c019919d209250ac87154e5a9ca3b54a60953d0106422ca5e9185229e1d5c24c8059011623f447d89a5142627144aa84d129fe53eaa72ced529820164134808f11fa23ec4d28a13138a2554a7255238b521992a7dc0590f1a05640798b8ca9cb01648459185093254f48a7875709a2020ca5e82690f1a05640798b98a97b06348c2953d229e1d5c76a948b09320164a7281c502e206f48c990490066022c47e89a5138a1344a7d94bca9cb06348c2953d229e1d5c76a948b093201648459523232617d426889bb14a2280c87181d129ca50ae8c986d50caa22442d4919b0e6a0dfca155523831a5304045908b0eae126447e88fb134a284c4e2895528fa13448ce85f10eba548caa083912a9321e43808782aa8353fc3c646f18e6e1cd4378917aaa47422c24c88fd134a2714a3e919d0eae134447d8a1312aa438c10c8269081a1e34126915f02b20be48cc88bd117608042448c5caa2311dc0fe548baa8201cc038908b22e2522c8a7917121160e4ca889522aa3f17d4a8f54d78e5a535aaa3c3610b7204a2aa2c74f0abe4bbaaa0d54100ee042aaa1c70f0ff5547e24c951eaa8346148458ed522e20164aa19540aa3f09e4a8f54f18e6e1cd48bd94f12335550e13c8757281d547e3ab951f2a7d5506a9e914eaa7f0e4c3c6553d80f2042aa9cc46f26090e568ca937d072954c610e89f68bdf06ec05145eb8bd619fc2f74bd981e200b22d9c1ed1fc50e568c283951daa46545ec85b32a72422c0c682a70146011c82495312326069c87155318f1e453c153878522be028c0228f73008e012c8bd802f002a1d5c03684992a7a13444de89c314a6284c48589552a620e4420a8417088e0782a98c75700da08643c6825105f20c8c8cc9531018154f62f886670cca060ca9dc6990d7e1b92a9cc18d054e028c0239537a09254d60c790e28b6746541ca8ed5230a16cc5ec54fb8be217cc8ce875d27054fd603384990bea07b4268815d137e0034524891701cd16ce15385b321160704051804b008e0114a9a45b3854e4fd48a7875700da53ec7b985b30146012c0239535a2f64124a9991930b62078c3528c04aa67078c352869f0cd116ce24c81cd038e026c8c990490bea044401c84d1137a294c48f81270b5216cc2d8919b22f61cd4a92c49f097d53ee02280fb0146438c7f181ed293d4fd610e876104ca51d41da94fa97b346148b88bd927ea5492a98c5212a5f208c8cb5525831a028c0239049034a438a9fac29f229e4fd48af551fa93613429fac269031a45c404e948b27ea422ca8f90e3034a06cc82491930e5a044c334869f263d4fd6036818d2916422ca8f8f7321c606940d990492326044ca92878d01260e449fa919caa4b1d5c0368499129e255c52989a51362271426885f10cca535c2ec803d22f5547e3ab806d0432063424c80fb21c63f8c0d281b305ee41248c9824d0226255c4d289c509a217c43339513a866061ca87c47328712f668c2950f0e3a2f64a89551981d651bc4df5513a2e21e0c3ae94c697b35444845829f229e54645ec550fa2e24614a87951f21165494a89552d8d4a078aa95c77f2a3b1bfc3fd5513aa56453ca8e951301362eaaa95c21d0ec209943c183c10e6a4674a94c8812335549614f914f17b33dcc8af826922e20284a928fe321c6120c5f99529086210ac0fc846917ce4da41eb838517b154a68b8915f21c6120c5f9952788961232a92c75700da086424c82f7014e0934a39894f12ae07ac52989a511c2271426885f12866060c824810f0072003aa8fd17102965444a8f914f0726548e871914f22e2457c13984832a4332f4a8b8cc0aa3f4614a88950f1ee645c4a86917b007a1d8410e826305de12643c287830ffa1ccc8cb8521095a26dc509897922be0b3ca69833caa23052c8b8829f229e0e4c8af917101422f9c871951709062fcaa87d171230a543ca88914f2a3b09cc8af5511a30a543c3b08269043a098c1328471008a45c4051878301f61cd48af90e31fc6466c241951121160f04440919caa23052c0f681fd18ba4cf41f68c48aa1f01148b895112a1e422ca8c9512aa37093419f93fba7f62532a89d4792a26464c8ce88990eba51d48cd5519814245c48af90e30906453c5f980fb1fc60bdc5e2846b091a54562178316aa1f453c3ab806d22e212641c9878d12ae25344d28a51138a24e426885f10bea464ca8a950f08ea32f2a8ad0e322e2457c2419514aa2f11a41e1842d0919545605080fb0cce3f8c36381ed04255446022821d053e1d84132951121160f048ce9513a8f222348c955118ec20a7c10e826504c611c4a87d0e3029603ec7f181fd03da30a2a86c761053e540aa85ca5112454e4e24f9392aa03157c3f3472d8bb2176c396917aa9df185c1db8184a9d70dfc2ed88648127086404947b18f161ec2a74c843086d537e088815ea9ab1d7c9d354b98b421a22a50c499073e51f43c6949ba942270a9c9c051272515062a085310d11526630c8688a7eb185c0c346f18b72466a1cad195072a1bc4a8086f104d21c749f9c7610f051cb6396919aa7574fd40004997907e10da378d37d0de10efe1dd83bf086d1bc6375918500c24fcc8c2899729360184a4c94c1011a4eac8a786f122bd4eae8ce80610dde530404688fd134a) (q (ReplayFast.packedGroup 6 0x249c51e895329ce0942436ca5112251be65248a3a872f1264003919522be53c415381cd0f0a532405187fd20920054025804522f63dcc1cb87470ec21d6c3ae914f2332467410c82f9136e01b48458109146e09444ab89a51482292c3f287eb0df213144364a378722105c0c0846d03f6231a4dbc21900d604441cf85fb04a2254c51e89272a6a057a1cbd1950f0a1ff43c194750e3a1ccc8cd9197059e14841cb89b7142628dc45587b4a9e3457c00391951daa018427294c122f61bc482494f10e8e1d843ad914f23320864a8dc27505f20934a88c94d14a223cc87181a3011153ee03081910222518aa78d15f1daa53c40e29195000e13948bd87370f060a748a7875704321df43fe82690de2412424f94c100c2438c0d1808911f6284c4aa8979285609347f182f92332208c8cb848906820b3c7b98051097a12fc35085310b8e53ec0fd8688a9ff4fec19d54ef838a53baa7dc75704321e34126839105de0604a7cc02301f1518e1cf85fb28c61e32a78c061000e13948bd91950e6e1e0c3be829d229e1d5ca6ed08b232a1bc48248191053a453c10c87fd04d21cdc24f94c121c60224a0888fb233a284c4aa8979049a0be48cc8823232e12241a082cf1ee6014425e84bf0d4214c42e394d391761a22133c26729b9533e10c951a84cf099c8c254c98392530e02380a2a96f175c33246f18e6e1eb2263c94d14a223cc04443978e6e45ec38e86f1008212c2133c267098e3b541cb9171298e070c30b86650cce2f6634c89938d7a1b921cbc267098e3b548a7917122be09cc3ab806d0932001c8ca908b072654fc4a7894d12a2254c5298a51149228f44d88993122e249c1cb871d0e6e1cd4399917b2336465c5ec8fe305ee52fca3993dd81da0034262816299e700340ad4bd981f6438c7b98199090600f429083f9109e12c21cbc267229e01b48b8915f04e6422ca9f8953147a249c4a68a5112e2255c4d289c5098e3b543ab8499232a52dc8ce83c90bf6519426990490392011c5ec8fe305ee157c1cb93dd23312f661c9919519e61df4871870b0e1a1d6c0cc919902be0be40878bd9178152de133914f00da45c48af8273211654fc4a68a5112e246543ae877d296e3f8c17b83978ffa0e5aa5bd1950eba1df4133914f00da45c48af8273211654fc4a68a5112e2131c76a8cf38ffa09cc07d90e31ee6120c19f834105f20b3ca979198898f453c8b8915f04e601b40039195010a1394154917b0f0a1cdc3fe87830eb61d748cc919d05f2024c4a68a5112e20e5ea69833e84cf45c40039195043a1d841ca919304ce01840358067098e3b548458fe3053e51e43c1826328ea011c022915f0e660c348cd904907163dcc8cb82e906c20b3c6794395800e465427784e11daa54348bd4267a2e2457c133908b072e46543b0821d22e20e5476a829f2a1a1e0c131826528ea45ec39984712336465ca5b80a3008e0114824838b1ee61bc41b0852103262f7ca618bdaa96f466c8458fe322be45c40e490e303fa41241c581ed09060d842498c46872b457c8ca9171000e021427294c1051606748bd8089093e1cdc47a8a53123e0e5425f899980a2041a1cbd15f22e20e5c133c267296e46723d6c5d9299d18a653089990851099e8ca8761043a001c30b83c110f209943808269053e1df476a84e5298245ec1338089031a06a433285d92091099e3b0821d0782099c177826504d223ec509897929910e5e8af91950ec245c48458629233a0e5c76a829f28ea54a21cbc3970bf6001c8ca84e529820a2c0ce917b0e6e1eb4a679049022253860af808929b3249c51e88f88f5b175ca944629a2be46543b0821d22e218a414f950d0f06098c132947522f61ccc18683bb2336465c3d68047008a41241c58f7305d21bc41b08521059e33c467a94c38d42153a3d6d1950e66465c8cd870322be45c405180fb01e207247b982e9005a41241c582cf023a1bc41b085a119e918a684591950ec208748b880071daa1394a60828b033a45ec39b877d011223d447d88f314a6284c528891f12f2248c1ca94cf0c520e4413382ef299118a68459049022245c476a819d02be17c40e78664872b16a42ec85d72092466c0888628800f46541ca800729b201ec7f180751daa01fc8458081229e0164008802122be530c8c9819f04ea0bdc50194f100020e7c47a88fb233a294c5098a33136225544bc942b0de61bac3a894e1233245ec25e94d70a2e1ff4411833f232e23343d654c3a986457aa79d45929f1530e3af8275298623ec509895528561d54a2c919ca9b301fc03a80811daa016403d8fe3229e45c413c908b033a0e4c501915ea9af1d7ca2b548b8e6a5362a07c279281d280e10c82f7000250341254007872a46548c2948b000e01cc8a7806f1fc6457c17b875700e2422c02c90e31406464c9fac19b27e9280e8af8fe321c6422c0f682f70eae280c10c82a7297a063c82494d704a20e4420a841706f253962378490a9af12644a7895712a2294c4d28a491362271448b84d101ce17c400194d70cc952f65cc9511178952ee08881950b620104094549f8e5a4fbc8bd4a03a97e527a003d195072a522c76a953d229e46143ab94bd1406457c03b8fe300b209d4a15894d14a223cc04694c1000e464aa15c21904ea52ea501ced52116521ca9e908b229e522c02c94e5230a) (ReplayFast.packedGroup 6 0x23eca7b8a412116245c8b884bf229e46144808ed504ce018400284f1051e19942ec81f922f600dc04648fb800a13c4147800103f3018400284f10e960a3c47d88f3142629444aa93ed0f1a50ac8ce83911fc653bc20a841703f23dce22384909adf1daca7644bf922e45c48c28ed5148212fc8454a419daa521c8c289011daa00142788267051e2eaa480ced500c20014278874b09320a3c730818d09b2134426786b5148223d447e88fb14a6269450988e1145625546b7914f04320934a1582f905e2245c8b881cb038a412484580330222043400780b90a1e159405489db14b224026b7c0050e96126426885f1122e45c40e2908b0bf646743b583b5123e4e0c3bb87212335292e445919c9483063400284f1051e000248fc81b0009245e44e80048fbb1e543444267800a1dbc1568267211601f43ee88bd89421db49bd47dd800a1dbc158826721160ab476a9185097f018400284f10e9612641d981c500fa087414784bf117a17c426889bb14a223cca7a904902260234017803722f6127c2ec84bb005a19a434d87dc917b07140c3811329ed12fe030800509e21d2c24c83b3038a01f414784d917ce2a0c26885f110d612fc3338665030e06148ce8699002a046c35f876b10f24e0c34485ed0e0254cc29884bc84cf3b54a4382668e5b220c002439591fa50bc3bb42679daa00143b782b1055a099c1c8839500ba001424c874b09e21364a3e84d1233a17c43b584dba70652b225fc1cb097e199226cc00509e20a3c9d544bf800a13c424c85a90bb21cb48bd8037095e5004047426780ba001414784bf209200cc0888267230a1284040876d09b617c4a704267897e4124088803300ba001414784990e9613c4133808f0816101447a88fd1ade294c4d2891f138a51f4268919d0be21dac9c18127109e466a25fc1cb04ce0e56a48918484cf0174002828f093213c45f383b5233a4eaca3e4005a32a099c3af84a1000a136476a4007838e530a002d19504ce1d7c2508007000a09a4a3a9505233645ec27d94f3232500168ca82670ebe12845208005072a017c8ca82670ebe1284003839f233a245c8c984fb033e45ec39b94d70ffa457c45e801100f612fc25e8fe30d420bdc525946717a71874a4c4a4b8a6214bc7b99483232e022416788fb0676284c4bc472780fe5352002c00522bd13562e58688800b4654133875f094213548ce872723260014520d329211500161ca821900be1d541278953147a249c4a68a5111e617dc0cf80048e4f0e5410c805f09aa46743aa824f129a2944479919504ce1c9ca608a4100fe422c044818d03224124a5594fc94830e5410c805f09aa46743aa824f232a099ca6a908b290e4654a60894d14a223cc1ca805f011113568ca82670ebe0e5402f82191482422c48b9193117a01ec7f182f7049625344a98a51147a23cc49384d49483128403f861f09b513561ca805f232a099c3af84a1033e135248bc91723290e568ca82670ebe12841ca914e947701a4a324a378d4217a24dbc75f1227128426c472784ce46543af84a10e4e136603a84d88e4f1c9c8a791711daa09e402f8267232a22f403f908b12261cdc8bd8037136e46743aa941121c526de00391950e6e45ec27d9193122f099c3af84a128b1244e1338727232a1d7c154878289ab13542f8800582be001404448bd84ce4df48ca4727a32a099c307c75f072f12841cac08109b1099e1338059230a12648ca83971daa01c4039806f2116453c7f182190eae183c3ad875d23324674181855f0bf60e7c1ca460fa2be0e5c76a8727232a001c8c282a72a0645ec2709193039a1e0c399919728ea466c380878504ce01bc7f18073229e01c4845805905ee1e248cc88ab12260e4420a8417088e22cc307839f2339183e1c888790c1e22f43fa820517a60534622491385ee1d5c10c825112a2254c5248a3d122e249c87181ed27ba039a3c4c2f70eae086424c855f0f1228ec5208a49134a26fc4a8891d09a609440ac80ec8e4f461413383971daa01cc8a7875700de3f8c038908b00b212648ca917122be09cca9f8957134a2714393875b0eba46648ce855f0bf6134a393d15f22e2531c8ca948b0e4d1e262af878b10061f9a393c267072e3b5402c918500e2422c039914f04e654fc4a68a5112e2255c4d28a4100de3f8c17b8757003e00848ca877d29b61ff438d87892a02466441194cb232d0e5e1338059230a001c8ca84ef09ca464c8bd94c10de241241cb87470ec21d6c8a791990432546c8af4397a30a001c272917b09de464c13391950e6e1bc482494c100b21e0c1348397053a457c8a787570e4e4674a7d908b00ee3f8ca88942a8e4f099c02c8007230a13bc8c984e522f6465439b87830efa0e5c8af829d229e1d5c48982690042004425f85c7097a1a84a58919b0e4e422c03b861729de3f8c33381eb0d7e51cc34480a70a623dca393c75704321ff428b86f1209253040c889b7049a0be48cc8823232e1c9c4558a371ee614c4a694a37859e02243da88f51467294c51949b78de241240c894c1098d244e0e294dc872f099c8c2800709ca45ec27791932962466c4499170872b0944a4d84d284cf4614003919504ce0e5c8c984ef09c20e5476a917b229e0a9c0259503043201b43ab80a30eb61d740c681c1038e46648ce908b209217cc088839f02be)))) (q (q (ReplayFast.packedGroup 6 0x195ca2e478d80da1e321e5c4a107950e3e250838ea2f70874a1b51718436510a8afc21d281108ae395822aa29f1294a0550e380da506a845c6bd2891412625193b29fc71ae49e44e63850e4f5a730c49f27692ec6235933e949701fc9c849f7893e4eba4dac07f274d255e3b093ac8587087c1614263843a098a130c21d04c1145625185148487086c12142418436090211ec21b047908fe10d823e84bf087412f44bb893e12ea260c49f09810d5611083548b4f12942d3423b843608ea25ec49f097912e624f84b8924f01f49b6478f80fa1e3a491c475279d245e040935a91c3127c9c4461f80ce01b47ec415d8a7212f2002c005230a05740368bb1229d07e620a8447082d057e0b2802c800b07e40af8071094200149bf919289b7136c25d44bf81de00b2176c29b120100160af80051142222444a9171233a466c30f93a285d30ba421782ec82bf12fc0fc815f00e6422c035936f230912fe0fc815f00e64dbc0ae415fa116453c25f815f2651135e33d8429136a283a0b1c4f92915057e0fc806902ba001418681cd233a057c43e919b02c63f8ca9a904906fe176c07d866910c61a7c9a2416383f20014034815d061a46741cf815f22be09dca3484d710fa466c4a98a3d124e0734a9a9049008e52a408794bf02c5057e0fc806902ba0c348ce839f039a00148af827728d2254c51e892709ae057c08781112092011ca5489f689af07e403a84a10be2135a25fc00522e212fc845914f22e20014034815d03f20c3452546138082522a2d9c075095b1d949bb430d8942184c1e5415d83f200148c2830d000a23848af800502ba52921b8c7930fa50576491891722e2057400291850e9607e43968617076e453c13b84ad291905760ae908b06e254da257d4af25dd0dc68af81f9230a00141b8830d89da138c186919286e3422c8c280051762453c13b94a1233a12bc38e87210e460dc48cd917b2326178c41d948510c912be8c2800504ee05743a58499095e26944ab878d02a216ca5d8c1f9000a245c8b8872d294928ae39e9392937711c499349b5943226824d8c2c5017525361ab8148924707e400287210e46466ca44917a82bb00140ae88e19136464a396c073053635ba0aec15d000a245c8b8872d233a2384a56492183da2e3248fc9a512ad23860fc81c9008e176c1bf883b29524cbca75802b0052116435586fd0dfe4eda2dac04700e2136e089802d01a61aa4289854a86e307e4002871d0e46527a0aec005113646140fc800523260574271830da2f65224a56415da6f6464c0ae914f209200148c28371211652b400284db061a457a257c0050e9628ac48f430da942467408880050e9612640fc9489107645ec3918041061a0e4425691990ec621e42f885b2895b08642da430d800a1c8c3a5830d09590dc60fc9193039a412424c800500e20dc4132917b0e460104470919b10fa16e48ce84af076e185c4da8415030e28f41ab810f1241238682481f923260dc400281cd11c2136c00293dd176123860fc919306e209948bd8041000a1c8c03881cd093217c4470839110d6105420b8187233a0d5c087883b2946198c2d4935491c307e48c98371039a001447083b7294923860028ba709b709dc8af43718296464c10c80050e9609a48af837123361c8443e919d076e185c26d91990b6b0be440493fe86e307e48af8269232600143a58499291245ec39183710b6713444e18a13099f28a4256c81b0eed0dc68af8269043200143a585f106e21e34126839110d60be4a46919c86e307e48c9948922f60014391874b1cc6398444184ac861b0864002874b093207e45128a2314a629444708923129a26ec007815b04a2133c06f82ef29a201bc7f14265809651e20aed37b000a07e4039829b1ade4674a4b81f926f60a6c0399185000a07340ae84e30146012c8bd415d83f24dec0e6829b00e635bc8ce821d209200148c2874b10fa466ca44917b04ca422c08885fb02ba52041c8825f082a105c223837108d610dc871830d0b6509960fc829b00e635bc0e6821d230a0ecc12f82650ece46642da8611276116d6177818503d603dc7f195450abe16ae4df946f01d912fe4509192895b010424c894f12ae294c4d289b1138a12b425784d1099e16d42d586b50a1a19ec25f8600a6db08741e0936ca9630874a1b81fc923f247c3bb5499843a0ed43b58260a92f22248c94d6f843a35baa2cc76928b1523626d919893df29644f7548b892e1c8ca465329a652464a8cac49923294e0e3b583b52705521e03f935ca9074f64344811b0b4d51f6040935ca883177ca20546584320c0c126542f8b72509e24b84aea7db20143bb424f8432093a9eec617294907e60fc915e89b700143b184daa75701f410e83c1284d4dee002889d22e107e60fc932991360012480c21d1201465e01981ab011d46562fa84d09dab0864a4b4a418bb2072c33249fb8cf612fe4fd8a4f141507e60fc9193097e001430994a493ef21f48cd4901876627da25fc1f90e5a12fa47dc74d285513660578688897f46743b4810b04cf01ec9af41f9a3263b548c28061000a13c43a5849904ce0a3c48084bf229e245c8b881f90be213444e189bb09b2284c528895511e61e341c88415290e422c30b919d10fa466c1bf9049006602320fcc91722e212fc8a7918512023b541338a412116) (q (ReplayFast.packedGroup 6 0x92aa35c29f04d200147e290e121b6042486c80670aae0bdc3ab9411049a137c4a890df12ea28aca6590e8a1df001426490eea8c751c412550efa74601c49bc90e51f8a25dc87085571c1217cc8779411199e249c86c945d84e6436aa08c269053e50aa9d1c07126f251749d181c328214f6e28f93daa8233f1487085572821517603893791829510e27484df22fd50de30f8fe522c2506c8a8542b9f8a438486c90db00ce506e3ab82f727234e4487154158e7a12f2a08cfc521ce438486d806726b71d2c40e935aa79b207440b91a8a76b17cc7f753a3a1ca22848734c15a1ce13a48704977a1ca139c87044c980e200149bc84c928f230544bb86e726f24e8c9da85571fb63f943698cd51c2609cc2f98fd9124e3fba9dac3cf22ba461c24186d3092637529d1c3cf1c16333c3699161090609cc6e791510ec2098c235952692ef00144bb8e09199e4dec493938927460a348cf85f3235d4e8e9d19160a71345741469188a65f1b4c66a5045a33e0a348b04c15800a29649b681091456543459dd36d14b22cec30f84e722c23f948a8938923412cee8ae914d1fc2462c241827305ee019440b94cf0e8e540a26dc0bd12162452264c071079e0014264821d09b602840848b3b182a199c9ee932f0aae3f6c7da848320894cbe1e78c03034a4104825c4830926373a60ad379079e4574241932e96774de41e78c1516764f74a0881b3034a412a59dcb3b0aae3f9436981b318112cee59d8c03036606948258113275f030c0164c15879e45748c38483036630524bbd3b5275d136e264829f043a01c49bc800514b2070c084897709d2137c7f3917f0aae127ca448a2b279a176426d53cda35a0f3c826838b034a4f4a4bbc07126f229640e183cf22ba462424184f522f252248c7897727ba411c1c581a506c2124c5eb4977a31e0f3c33085d9208e0e2c0d2836117ba15cc5f044c984d20f3c0388005099202844bb93cd0cce4f74a0481a52823300c2ab8fdb2817120c60a54098c3e41047da903f27ff46743ab82f727214f5e6018dcf041a382a9e6c005279a29824bbd379079e45742418977265f199c9ee9047208b069460ac49317e525de00293cd230d13261e7800504d201c4050810912ee187c2738a610cce4f7460a87fd092613247ed8fb5090606945fb84c517f5132626f855727ae120c5fb8de9034a132481f82f7299d305626f861f079e121c8228fdb1f6a3f7c0d29489182a0e2c7f68575265d411626f855727ae30540d2903f208a1d5c17b8a2b299e205c8274c15903e30529ebc3cf2082456c0d29489071645a49e9c36117b929861e78a6092ef0f3c134937922ba45347f0848305ee01949e993450cce4f7482381a527ae1ff44bb53dd8226544a9ebd3d70aea124c5ff53d789262fda9e9c48326da461c51586d30366462c40b8977867e25c44bb930f127e092c994821294c345847f284830aae298201cc0a7007202f410a893f121d4f3e34f845103cd4f3636981b327931b9c60453c5aa4a1d047f653b58aae4ece7f288a11fcd4ebe8c388a123114eb634f81e2a753155c2aa8feaa74f03aca38824c94b329648c384e9233d4e8e2f9916aa7271a0c2f45391938a247c126537ba6f6458c1399152a71309cc3ab848305ee4dfe40b94cea6f709ec1469146a6e31d9c131536da6da461c26f917ca6db13cc2739178a6b74bbc4df89e726ab16149a2c6c70ccd4cfe8b090411fb6458c03388110e964bbc8b289bd14564d448ad87230082548ca135337a2ba20748c4532f86c22f8a994c1eb07220612993d04d09d2411a007d353001d29868b08269055645449ce82f700ca461c3ab94cf049a205c4a88955234251bc4e180eb25de029c26f8f75145645f252cc4ff09ce462206fc0df11c5294e998948294a30174a08478980ca1e22501c2751405293e3a694a694930194a394a4780be51aa51ec475279928be0369462945b13bca3f4a2180da547a50fc21d26e1057624f815c91f7016c47d4a1d80be50aa50cc49f291d284e036953e942321f4a0a4a0f842e4ea20c4c1af031128369e293c293c315bc9e941ef83b207ba0fac1d903e922b645288ac8453085c1144227842e089a116c217045912c624b84b0935b0f4499b41f783b207da0f9c1d903e507c60ec81f084a30864128424b8432092a268c49909a1093610c824c899b126426644d38932134a309c4f90c2524164d68904932326b44c84937935a24da495c9ad1255267e50c899e9207286448149d5943227824d2ca1913a924764d2891c91fb269447e459b9426166a474ca1311d1270e50989c29237284c48d491194262442473ca4711cd274e52389d29397293c4e5497f949e25fa505ca591415267652c899c91ff296447f49cf94b2273a4d0ca61134102a653080a8930f29844c3493f947a24fa4f3ca4913cd24f6524893c9217294c48548df94a2237a3c8ca2f0f21282e51687908eb328843ac46fb943e1bea504ca1d0df519ee508867a940f282c33d49eb941a19ea4d0ca070cf5267e507867a933b282433d459b93d6166a214c9a10851266e4ce8428920f267c21448ff933610a2054c8ff0151241648380a89207241405448e7920602a2007c8e7001d2396472800e91bf237c00748e991d2003a8cec75700da155c977519b8eca519a8ccc0672a89464e0e594aaa30b) (ReplayFast.packedGroup 6 0x31c2822c005189653ac2ab94f3208a333a625d089210a423c8418557051a333a551c28d21b5184ea6a8925021201140c684c9000a312c0e38aa31f6e3ed47e28fe71fb23f947f0874d00da17d436984d1137a27049a88a050c264f147ef4aa3a9aa249408484c9000a0284a60855728c24ecca798aa2a7674ecc84054c1a76a1c7a9d9c0652112423c84182772835312e62593b31fb9312ea6a89250212132400280a11896518638f93938aae333a66cc47303f9315e1c9947e98974e24a70937b29e64212615c34d02392a8e8cf915104ee4582492c109031a13240028aa30c3e07240e694d510224ff484380631ae207b49ce8c57053e01cc3b0904d2a0e51d41c8838b1856155c8bc9047231e044402083610b72056c094938b124930ae61583ed1895315e30f81cd039253549ce908727fa35c40f68063102201140c680a1012a336462b8557208e4e4c8a64c5787164e7484393fd1ae207b44088c570eba1e0c380887908ea545c0fe8c6118560f946254c57a73a421c9fe8d7103da0f2462b81ff29da1a0c33e85ed0cbd3366a3a870b0e1a1d6c3ae94dd0792315c0ff94ed0d0633629ced16f09be45b266ccc5703fa10c4215846d023a0e1401680c719b215e46c68dbb07a6337a66cccd907e6376a62bcc5707c230aa9c9c11107264574a04815b05ee51841254d71a1be137c8704aa3899200145518fb7273a52347f084e71fca07240e694892a1a3ed47ee8fed07163f641b0839327264ea46b853938eb64e4a9cec075273a5302a57d16109ce4572551c1091456127c022800529aa2a8c0e481c712ee2964a6387372a4a12f409780a1012a031c59d821d00594136039876129612a8e084904d154535c66b883c90eba4e4e0509502a09b1cdc02280d309792a8e04a8aa32912132400294d5039a0e2ca4794bf182a07b48268109145607f4236847708e60014050825f290a4f349bd883509063322826d04d09d252ba551d4d50212127c02284c9000a25dc0e98a59298607b415387372a4a12f455194d129b92a8e3508a5903a60a9c551809514b20a9c02280c729f600b2551c70d154651d49c981fea9f7168408e842d08620d441a68491082153de9bd9175229209dc8ac54f58d52078a843d08909be421a7afce0b29da31b2257cf5f211e4224843874b0aae019c01e84af27b553ce2ab85f51c1146462fa85f72321187e9b68075273a187c8be84f5233d53c63698fc4a78b195444a85a927894256818908506c24252822d04522e553b635f81fea9d746248c388a122dd539e8c386d321c153868b9919f04f64542a6ec5590aae4632a6dc5e32625535603a9378a9a701d49ce54d18eb6540aa65d4c72812139c8b0827322a1531e8b784e722e5530e84684e7211153067f393a3039a52247ee88971fd941368c491ad209a155c1b08c4aa97f423c2749088a96f423c0f690e6a95f225c8c754a9a10207b486c549fa10a07b486e548b91d22552264c4c9288701140845409a29a45bc139915ca7fb3f8426f8fdea7bb1d5c8775389a71245ba9dad189229a09dc8ae5337a7fa526a408d443231213d48bc461f89fe13cc8bf44c980e2001426493790c3e20440519479038245cc7ee916f21ba1b4c27385570dce382a821c785137e1ff4a4f481184d20a7c153915922923f748b7875700ca0bdc2ab824d283643bc4a884df28de279c8b680eb0e6e029c25e8f6f0a2e150c8bb90dd102e52a4a67461f80e24de426480050c3e028ca3c81c1037629648b98fdd22ea45bc86e90430da6019c3a5855725de26f44df935113ce184c2c2857f22da204428b941522ed187e038800509924de4a4580a10212187c99b829b1fba155c8b7533784d24de4002871f0aae3f6c7f3881d0e964cdc33386650b5252b49ee8fdf276a5022a56cfe7296e223c7f653c9815e14c482453b5a9361c8c0208a25267f4d44a1353379f8a0aac13480051fca1b4c99b81a72812286c9ee83b7276a384a99bc0051f8a3f9436993c88e3f46247f0914d22ba4cdc3a694a1261e288c3bb949b0e3e45e4515918a8c3f01c49bc80a104d2187c14d8fdd22ea45bc8ac8067103a1d2c97789bf27ca279c51185810eee526c28b871d097a45b230fc26926f20aaca1594ad295e50dc99f93450c3d4cfea1b914728fe0e4450d9345267d52be9bc942b18061b4c0d38e0b27ba5022a56d1891fc245348ae93370e9a019417b861f21de082ca67548b80e24de4264800514b2070ca47829b26f2001408493cd26f23054a42948d04d2522c2ab9189229a1d3403294aca9174de460a9485291a522c274806722a61d5ca56c2f729571224a67548ba9162962a54c20b0b05529e31b8651180d187e30f8fe71fc23f6440e9329a8e2438a30fd3290b0a279498793e50c3e462487191528c3f52848a6861f294b1d2c97754a180ca0bdc3a6824ca6534cdc40e91530eae43bc994947ea67f451c8ae90e3267e51c2a4fc9e70b09526e3918776a92f1d949af548fa2ea13a48b7548d9fce13a47f0548ba312453427a874d21de45e40f594b729de463c43e9190a79b521499b881d279a137c515917ea90b45742749162a9073f9c27a8fdea9031d2c40e92ef28e34fe42c253a39fca13fc7f350ef80ca0bdc126947101d91326038800509924de49d190ef28d651e2a3fd0e329361e32a39c33f27f6))) (q (ReplayFast.packedGroup 6 0x1e14a818fef0d8e1ff43ad85fb2752134c9fc85828cab13240fc8fb7000a0ec42d583cb29a64ff43788fb529123fb47f0875704d20a9c7ee838b03260d8451d84c517b90f2ea468fe729060f2ca448fef10fa3fb20fcc3b103f219540398811853e1e26a2180a28cab07e4039935d0b560ec426480051022012c051829b000a4d74a42948f297e30540cc81ed0906199ca768493172d07e61d8891903f253542d584c9000a199c36394ed0caa137c49281090f1228fc8a547898212001426f8a591ae2436ca818a2b0eb643a43c490ea94b31d5c03380050aae07b451f915b05ee03b45cd946f137e2544269815104a128fe3c2950314561d6c41849e98096254e39b84bc924b155c3c287fd210e420402587372a061d5c25e875b0a2e424c2c1830313ca28e43f54655876216ac0fc89530cce199434c84c929da24643c294d5000a42248a690e103da457417b86550ada53743ad88230dca51d4a81918b0d0a463c4588545115631fa32ac1ed00c61e143fe86670d8e001432a80ed123628fc5cd818f208e29048bc851d23161ccc41189250fd646324a9c1f929aa13240028953210a45249ce916f293e4374031804b0e6e155c25e85170212456451582f722ee205c36b865492a724640fc94d50b560ec4264800513d2296426f85571676452c86c94890de206644a94b3b800a155c4f4839313d2001459d8d7129121bc4876838b206e064c9e94b3b833207b45cd8cd917d529860cc8bae94b343849a2819903da50245c694ed176527a60029089210e41dc2ab94890de240c484a838b034a2f7248cc1f9054e09a4a6a84c9000a04244f48063123215d42ab916f229a43848ae839305ee120ca394919800a1324a6a826903f20a9c1d885ab021227a448c914d2292436426f8199229652243788953a2ae0e2c9e9903e923307e4153826929aa132448c916f22b2527c9ee4919800a1324a6a826903f20a9c1d885ab021227a404e946b0726018c0f6891912a60bdc8ae84df22b5254ea3180ec923307b40cc839300c61cdc3788a2b097a145c48c8757142643bc4a9904128be04440ad49e9a11242148439081210641dc033875714560bdc241937f2121246603190e122ba4d148c581ed05ee205c32a41f9a9aa001452c8c4909920ec42d58c4b291e2ceca5f8c1503f2155c3ba918883f307b452c8a6100c62044a44891913d228aca4293b505ee09dc07691a928de1e244df89512356134c12885fb072207e48d7491983da018c40880a701d2246449f866714821b1c993818f04212cee00284c9167652fa0fcc76303f21054520887910860e32625ca5926f652fc1c994bf182a06640f68ba719b22e32624d4d5000a296426494bf04d22cee002948505ee29840318c1502124f34a554a618e9a1d5c8c44a59a29a13a48a949e99eee13a47b8461f85ee4e9a2d5c3b1000a187c2d593a31fca534c2738fe08c3f187c025807326ba028c14f8a5892ef1d743c149258e8e1e0a2d5c5ab000a1324a6a8a59054e187c0258737097a145ca618977295e0424515892509ce45448d08789123a468a492c1ed00c600148a694e723160bdc40b865529ba24763ad87828cab03b42c1891d13d116ae002861f09925354a6394c312ee0424a6594af14562cec04b85ab09ce29822d5c48303da066403194e7229a084c1c982f712724c3c12543b1899224941d881c9039a16ac7da8fc51fba02847ed84830caa31247f3876128ea0e2c7f68361092635da624cfc51fba3f6c241828d1547124c66046559f8a3f747ed84831f6e3f641c982732a4116ae1d881cd0392535449281090992001455180a10caa155c2d58761209a51d41c58c4918da07b481b90ed1b0e0d84a4f4c49871642546c345ab80ce00142ab89c118924524a4f85ab22b1312662481ed29525174a154c49999e31b40fe847308da36bc1ec8dce8cab422482390e122de45740f684830caa50243b0904d28ea0e2c8c7836118912a8e0e6800518de155c82280730142312c8258aa3293e31b2551d04b199e31b4a5b81ed1545412e0fe847308ee097a625cc4b0009411600281cd014253dca30504388960792637d08921c245bc0f680a122ba4e24241865598523304309c46d03f90ec6a6a83b11fc213247db8fe50bea24940028fc50da61b9c70943b18c26535449284c9000a028432a904d2086071c39683b10aae411463790e5234e07b42fd8c70a08b425c7045043800a410c2ab904518de43940f68c6ca08b41dc842904b2105410e84490e122de45740f684830926317232ac4c9124a53540508613000a19540e383b10aae019c5028c6f21ca45448b081ed0b57467417b85aa98df53cc0024a058aae41dc84690810da6410c8ce43b1a112411c870919103da1d74a3a95030f0617ac8c791790e0216e443c8c6f076207f232ac0050caa155c502917322a245841399436940b001432a855729e6270603390852102420c139941a8cab422487094e7281207b466a94ed1851184ea6a8925021201140c684c9000a184c8228fb71fce3f947f0874b0bea01ac26889c1140a53c49e286551fbe16bc44488a11fda3fbc9c18fdca9c31c7425e54d1a11a4214450908ea08b184ca6a89250992001405090450e5a46442ab8e09212e53cc2fd91a6a12f42342f99096a32342248c390e129ce46440f68e1329da) (q (ReplayFast.packedGroup 6 0x4047d982e9228a0b2c0cd8ba1012e43845dc41a1a552010c398924903424b7c07f810120563ecc05382cb27be2a8e4a2890d017506861d890d725da49ec0d092a9249213cc48c80a1228a120c5514919a5524bb427983b121ae24ec07d902b228a07b43698918927715ac954822324923ecc17485490596147c5dd43b1a5524bb4924908f212e43ac7d980fb020240ac8a292df09e61b4c1d8927b212624ec8765093a492423c021873126a24e148499427045a41d42d48357212250b21d8c1c125524bb496f84f300e20ec48fe829b01450ec692483b125ea0a9c05150ed890606cc10a50eba492423c03880430e620b2c9ef8945129224349c390e127ce147c872d2df01fe02ec053902aa1c3334c976509784464bb49248047008a027404d90751f660ba41658ba1034e451284ac06d0eae3b52849c5b1284d42460dd81c124f60d7483a508f850609ac13f92f523fa1e3c93d508da6fa4bd2844d1fd05da312a843c06505ee1d34a67508190123f7283bc2e10475413629c92dea08f4b7c954873702b9411614f91fc99b30a841528cd8a07f1cc49ef9349284d334e27c84e119a64bd281bc81d25bd40c63b087391377541c1318241137608fa7f7c19b22893fb63a282409fd310cc1754fe78e8a08fa7f0c04904753f7e44e92f49fbb12b497c400f8082125c088800f29753ede27f84e725ea3ed64db92cc9eef225c93d4d8789d2137c97a86f1255135c644792fa99b3312c97a4cd3a6fa4b324a3d353128d32f644e927a98e3225c97d4c6f82721144636c6a903c9315e45092ec9897228493d494d8086509c11685a912990ec63a683b09893225497d4c158e9a09f4126435b91ea23cc9c2930f045a4f7c126824f08820d6c15a846311fe153e4c483a48a931524340854e98071d5c03682f90aaa4e4251dc74b09d24bbc4df93e513ce288c51d4be7862a2eae3b3936a897f044c25f94328bab0c549b844d58baa13525cdc1110326056a035c06b23292e66201848c85bf0b7c3cb80ac9677019c8cc82fd2a312966089939894830d4ca104a3f85821c6a502d159111645aa3f3c2fd0fcd27062f184c093671c1c3e949258f3602b605682c281db018c076481185ee0194053803d0a3e03ac48a886d26a2242c4f293e7017e160437583310c3d03b60f680ec8aff438c9fc857e8f131ccc3bf471f88ea10da32ac69d1161132621781e6875b0eb40c344af80ca4ffa1d8d4a1103a4cda0aac15511c507e623d80e98d8a080a001c4c9076207e4001807301d23edc3c4829b1fb63f747e28199281503a6001807307622044001807326ba07e41d884c9000a03a425780a3005e012c02289c1231245e47b885870a3e029c2d5c9b3121a02f2257c00509920ec40fc800301d201cc9ae829b140a12ba09ac135023912be8ae84af22dd161e01e93da895f43840f6819909062e643098bf281d301cc9ae80e90146012c02284ae81d3423c039935d21121d2c033855725de26fc4f3829b29a2420c40e9354800707e41d884c9000a000ca6980e91fc216ac9d486551fb21d5c7db8069000a3f1438f8c0709a2063c0cd89bf1f6a3f944f386f1268a3f7c3c287fd1046161c28e8fe88e3f17ec2fa8fef1fca199c332869911761b9232ac2a71fb23edc7ee83931fb63f140cc848317ce545c5f945ab81d2000ca698fe11fb213247db81f90762438c4df89e70b563f140028c03033619547f245ab84d20a9c62b8fdc81d307e41d884c9000a16ac2ab871f01d2420238fc5ab000a0ec426481f900061c7c4928a05800a27062ab80e981d2300a4dec19921b524968ce89bf13ce155c50286558f0a199c3fe8a3e8b570ec400284c903f2000c38f94d3124a53743ad914d211243842d581ed0caa51d40cd918f230e1e143338665104653b434c918b116222ac63b49258006534c8a684c9076200140fc871f2112333c87081ed01d2195238fd4d304d20a9c38f855713822494153914928220664601492580ce506c62b91588e3f0a9ca69914d22ba45bc17b908921c207b40cc94bc81d338240a8814f1b5e3364636400383f20ec426480031f6e3f647f38fdb04ee16ac0018fd905563f9c7ed8277000a20743a684c91f6e01a40fc83b11f8a53547f080e9031e066c7da8fe514823f7ca4d8a23261e4f94a34815109a103a67db80051fce3f6c13b881d0e9a01a460385f51fca199ca5694ed1fbe2e64a4d815914464c3c1274003800a13240fc94d5124a018c1d8871f021216ac02294c127c653dc0518557180607b40c7819b0006454c8a3935b22a1000e2ab8063233a26f44df935128de03a4076800305ee458c8209161232645a43908665148216a4a13915a8cab2e64a5e81fd048e11cc5f345ab8b56336432a4a3f8d8e161238fd4d503f20ec4264871e947716043bb851729c11c7e002892504d21c7c2ab9189229a4384a60915d0e9a07b47b880a714911c7e002892500c609a4a15810903da1c7c6018a3b03fa53b423693d694770aac1348c7102a251fc6299153228e10043a5881d18ba4bbc1069470924b42242ab93b292333024a768b988cab2eac669814f185116ae5d58cd302a232f21e5c2f7049907e61d8800503f20f2c7ec807326ba4ff4a46804b053e028a1e5c4c903f23edc2d583b1000a01a41e594d31fc24ff43ab873713d2145c32a89770cce) (ReplayFast.packedGroup 6 0x25149c2930f12ea2894a50902b01fe4b7c40e8777067613a417c92cd25f2207e30a919a8ddf1bbc625800f079e492440f8a611386011407d9479205653b48a2849321ae120c0f68c2694c31bbc6258fdf079e003c39b86f12a1a4fbc132907523fa0f2432e90d703260e4c5d349c39f661bbc6258bbd25be003c7ef92a90a92147c66684df259a01d439394d32992435c32d907503262eb240fcbbd25be3f7c92482a5053e02848da91fd103e40ac07d8fb305d24514165848313864aa42a4893b0a3e34141f183ef19e233f4234930493873f7c00787370de254b49f7481f98962ef496f8acd2492019417b91450906207ca6746ef98962ef496f800f1fbe2b349248c4920562eec377829f014247f43338065079643bc2f889551386134c96691450e4e07b486b46efa28a3f7c5de92df001e31248158bbb18962b341e7924902120114a3c90d714c207b404a81c921de41d48fe86ef0ec252c48da947506ba0e2c6124c4b9fbe492413f8273236a1bbc8fe4c4981f63ecc0378bbd25be003c7ef924926fa4b346248269054a02848da8669059600ec2d4952d0de2361c81f92a898933ecc5de92df001e4924a648c49236a0ba413f82cb1936327c2b98ca098933f7c0248739048208fc22781e0977b31249248ca9090a1ff45de91fd189609cc5668065299d32a665492f924922ef48fe82731fbe2b343c2810101fe025c7d9902b26fa029c03292cd0abe187a654d249177a47f41398fdf159a1d6c41387850efa0a9408080ff0e3a46d47d9902b13ca019498883ca9897492417b8c4981fe40aa5decfdf053e1d845de4acd959a4bd43a4874b25f216cc9664acd8e8e2b348fe829f177b51d444992fa977303b48a24acd8eae3ed24f2c03b05964f7a40fc81f249124660348393049d244686b861529a9243e00787230e424aa4a4492fa8edb16fc2dac9f1140d0bb633e8624801f16d41768075001e46d4024876d04821bf49bb476da4920bb403a891125ea42042da800f236a0124051890f1232335c9bb876d0eca47f497c882f05f2040465489e50dfa08fa4f2c44f26712466146827724f647f41ff9530922326dc176490f85da01d484682ed00ea16d400791b50092028c25092ed09f213fc95492df0e8a54940808241047e050422794d505d6167421a941f0da705a408e45b5801e46d415292f525da0a8462542ed85da16d4966800f236a01249769249054a1ce4120844f0dde47f43ab806d0da6138427392a925be238407f81010b1a162c8158fb326721e0417b80a70eb64be42af80eb1ac251bc31a89bf09a51b4e00791b50dde47f42da82a500921ce4120844f24921b4c815806f01f6028c8a282eb08664cf4487927b090609cc660490f8b6a113c00791b506f60782369d2cd001e46d437791fd0eae16d415280490e72090422792ed24920bdc36992df02024ce48a28ca927ea09cc86b927b101b01c40e080a28da7003c8da86ef23fa0a9439c92cd25da49242ab91450da64ca43fe880d0f021d6c97c46ef854a012403990308b6b003c8da92ed19b2003c8da804925da08fc39c874318924bd21d8cc4925d90bb697a800f236a4bb444a92fb1142125493d400fa5da0bb407f92df001e03ec11182e924923ecc16583b1259a139c8a286d300de012c24f890f159a345c86b908f1936028437781a720ea12fc8c285b509750ec603784ad26fa492496f92f9101a4bd441784ff1a310bb6924902b0762435c038908f12324b7c0808fb3228a00ec1658911259a4df497a9081141e25044a2930f12ea52841a091fd09060bb2488d02b12324b7c0808fb3014e4924165803b04460ba400783b121ae423c038804b25da019c4f292f513d2145c05f890912224c3c4a493df044e1bac84883cb208a028a4f2ca0f0e9613b44a08c9b27ca0284268863f1771246692483b121ae423c81592ed12321b4c8a2491980e22464032806723fa4dbc966491980e224642ab85591fba4b3248cc07125da492448c92f526fa4b3427384af208a333a48cd2ed249213fc40e94810b0a4b344f2930f29424222176c2ed24f50ec681592ed07624b7c8a2891925ea2eec5de84e71f692ef636981ed02963d7a5ddc5571f692466815806307624b7c97691450da607b40a5924909fe246496680751ebe24fe2ac8fdc9233155ca40490f82964bb496686270bea139c68a46efa5be3edc5dc43b1829640ac11192ed249204047d982e9228a0b2c0cd81ed034241d41d880a1038e49ec13f84831846184c64c43b1971e2ee40ff94ed0d862efc31a8bbc834307b405382cb0076018c10b811101762424487891110da237c49f894901ce1bbc107832927bd003e10b92ed24924aa41d890d7034209a4141826b04fe4bd48fe927b00e61d8448c80ff020240ac7d9800728ea018c053907525f60d9400749198762435c97692a9228a0684134924904d647f4039828325ea1d84a83839104c60bbc11192df09e6246481580fb1f660ba42a482cb0a3e344a48cd2ed0da6066c0f685b1127208422d8c06310da542c67980e683434aa49768919012a334c8a292a925da068483a85b1123202840219249207e0b2c7d9810125be2eec99741a19232071c0d04bbba5524bb483a85b119a21a642f38ba18d061b8248cc3b121ae4bb45d092df1fde24625d0c3b121ae4aa411192ed2492))))) (q (q (q (ReplayFast.packedGroup 6 0xcc83a802f0e92094451d92fb0e4233443bb8559145240aca3d80ab00f600048a2938f032e2ee2668c22725ea00bc0078f4f006a46d401b92a9006641d451d92fb0e424be43a48251100e1ddc51389e70b02145c4704a3b8e8a178c1c184c101aa090a30fd2f9044e4bd43a48251001e3d3c0308cd127ee00bc01b92a90c3e4b7c4038a3a99a3157c2aa902b01fa4b7a64dc93b011d300e44a92ec937f1764730461f801e3d3c01a8037236a4aa4307c7450ab90ec62f183b08ab71cdc2ae42278c1e492412892f9001e3d3c30f92cd00c2156c26984ef09ca3ecc97692a900621bc483a89bf11ea23cc9c2930f0de647f43b080791b0e46d416589e5044e1cbc1ae8cd0937f1bc483a800f1e9e3ecc018893b0111156e97c861f259a1d3c0078f4f00c24924128855b25521cdc4df91fd05f2300c12692df12aa51ec2ae808d00623eca4dfc55b25524be430f92cd0e9e003c7a780610c1e094403c8d87236a326c01a89bf25bd361e02b87ea99371cdc2ae8fb32492003c7a791b5006a023447a938505d20b2c4f2822719361cbc14e92fb24f60d7483a8cf380aa536a2aec05102b9156e97c861f259a1d3c0078f4f00c249241288e791cf600dc9fb808d0ab615742aa88f511e64d449c2930f27ca1bcc26891fd19e646d439889e5284e4f9c34985951a2b149c67ec9d313d533ce3b0873905321e0a668d27b25f60a74a3a4bb98226435a484d1b50fd70a6481846f38ea23b5230fcc490c1f492497c800f1e9e40ac17e86f324f6187c987886d0fd647f43c790d70c1e2ee2408c9e711ed183e2af860e8c3f1bcc93d8cd9001e3d3c924805b04a24be44798909011a02246688fb3014e204483a891103224b3486b874f0abe1e3c30f91fc902333447d9800f1e9e33cc95484e509f620449664cf399b21cdc02a8ca9097a46d428b82cb017d33460078f4f09a64b344889075009a33cc95486f125da140439b8cd099e7134c966800f1e9e13ec408d2ed0e4e204266cc00f1e9e00bc01a8033236a41d4654c2a30e720dec12046f3801e3d3c924825125f233647d986f3005e00d401b8033236a4aa483a87390de24bb40da8ca911e600042808cd182ba4b7a654c00f1e9e4c3c9f287eb195247f4307c60f25991bce0078f4f24924be417e805b04a2334c47a88f3270a4c3c51c87eb23fa1d8466886f30ffa255c8da8cf1a62a1fa497d4ca989a646623f5c75114391fa61af8ca88de71fa437987ea99b3003c7a7924925f20bf402d82510062029c66988f310da33440754cd3801e3d3c0468089036a06740d492ed21ae41d439386f1259a13949544cd1801e3d3c924805b04a24be42af8cd1259a435c9be819d010202248fe88f30ea24c3c50e4cd18abe4b34666c07f26f932a6397822c993f14443cf4c4b80620222624c75f071d251e4a38128984b4bb40d89144977b51ec04444d3801e3d3c26984e500a24aa25ddc00f1e9e2eb60d79144959b227c9764a61801e3d3c27b84eb255254149664a258e6e4aa24e1d40d049926fe2aa93f6927f1ce43c1493b83464512488c00f1e9e06440d590d70e4e4bb2487d42f25f5204619e90d684cb09a40078f4f0e72090437790d704ca01f481846ef801e3d3c0ce819124f60dec83a44d3801e3d3c27584e5208d09460078f4f04a246d41409248867b065c8a24251801e3d3c1288265a3fa09d4924425184d2003c7a79249051e4bd439c93f281db0ddc83b400f867a09a41328045001e1bbc93d81cd2492028ca3c805900ea01cc037810121ae4b348fe902b25be45143ab82f704d609dc2ab91b525ea03b439c891b28de1e0c11f8955137e1d6c16e825109a60c6c0a88bc8867b099419e92cd00ea040407d92df205624fc0078265067a4b3403a80450dde49ec0e680a3054e4bd4924829b23fa03ec81594a112a251bc17b914501da244219ec265008a003c377927b039a0cf43a5875725ea47f415384af80e6028a19ec265008a003c377927b039a492419e92f5054e040407d80a328f24b7c815914500e6435c2ab81ed21de47f219ec2652492243c19e807300de47f481594a1261e288c28f810125bd0cf61328045001e1bbc93d81cd2492028c14d810101f647f496f902b09d212ba132c33d04d21bbc93d829b23fa492413290d700d20a9c97a874d054246d47d9803b0596283c4a0930f079640ac037824d05f24be49c28a25121e12b4966851f01fe4b7a28fc81d09d21dda19ec26521ae3ecc00786ef24f60734924851f25be03fc8159145014e018c0f68811002201d403992cd23fa0bdc3ab80e71492246c135827712aa25e48da92f504a21ce43c28391047e1ff420b82c508fa0cf2408c51f25be003c377927b039a451407f902b04ca435c7d99249000e028c83a8049031e06848da451f8ad6003c377927b039a147c02594068a3f49247d9826521ae4aa424b803d0a3e24ec81580a700c6270c03a8073259a47f426f85571021270e13290d71f66003c377927b039a492400380a320ea012408891b5042e0b2c46f8909017d24ee00786ef24f6073413290d700de001c051914520ea01240c7893b236909967d9800f13860994954803d249251e402491b505d2423c165873113ca251448690e50ad6147c2a48c9c93871bbc93d800f249209a415082a7053646d497a91fd0e4a0b2c3a689e51282) (q (ReplayFast.packedGroup 6 0x16c3fe80ed04d209941ac8397259a0e548da829524f6315c28cc00f1e9e016c1ca91b500ae1d14a9285d718e1049e9c58126899b09a40078f4f011a000401a81b5147646d21cbc2270ece0e5a1d7c72513c90eae3a2805709810d6613487fd044e1d9c0078f4f255213f401b808d28f628a4a4d874b0e910bee057904884cb09a43fe800f1e9e091402d82270fbe39e473d92f5104e1dec14c829d25be46d493d8217006a121466988f511e623dca3d9351270a4f944ba89e70fd20d0419f92fb058e0b2c16482fb1f660994954849709ee1cc4a13822d27ce16a41ab83590a36146443289a3106e1e4450487590aae13342c286af0b2a19ea132c0512a4a175c56640ed8ffa003c7a7902b2492089c07692f5104e4b7c13283af236a0a0411383ab24f61d9c132826305de33640078f4f00b6298404688f712ea160619f848922890ebe00787eb009e041a132c3ab24f61e3c86b8cd9001e3d3c02d801101024b342758557075e0a048da82650e7232a4120808b20ea0d5c1be88f511ee044497d938b13ce04a42c085a90b72145c26092a8875f003c7a784eb19b20ebc04643ab801e3d3c02d828b090a0eac040807d259a435c2758557033a00041d7c8f713ce161436b91448757003c7a7828b044e1d9c13182ef067e25e4a3d8cd3005e00d448440ed913a03b216ed35f0c2a315a076c00f1e9e0a3c3fe82270ece016c93d82dd04c254c4a838313061e4b3400e8011072a46d4076843706de0d54380824085bb49ec0078f4f051e1ff4113876700b60ecc1d783ab21ae0b74187825b086e3ed40178c25236a013c02b80531f664aa483a80a7092e13f43918111011a23d4a3d88e314521bdc3bb4c25801e3d3c147839518493ed693d800f1e9e0a3c0768c25a6ee4b32512c975067503b60078f4f00b60e548da80ed06ee3ecc11d82c518490e563a584f107290b761d583af044e1d9c0078f4f00b6098c00d801101024b34278874b05ba46d41cac0350e4a0e5216eca25058a30947d980ed05b930963a5800f1e9e13c401880a71ebe23d4a3d890b145202fca4d87770a2e53849544a25847608fc1bb86ff058610da4dac79b0585251e0078f4f09ca28943c048bd89e21d261cb92cc8c3f1c3c37f8864844f089c4da90d7128e187c7d98251001e3d3c514947b1ebe40ac03b88bd001e3d3c128861f1f66251c514947b1f69089e97c8251128e089c97a8c25236a1c943a493ec9f6b00c40464f5f8062016c0464c25a5f2089c97a88051f6a4bb4612947b14523d7a7dacc2511e64c3c97c8251001e3d3c7da91fd00be1bcc9244fb59f6a3094a3d8a29128e4be411392f50e920944a4d877725521c7439088a100ae4bec93d837d052a0902480c295120130964da90d7128e09440078f4f1f6e016445ec05f00c247f400092cd117a30927dbc947001e3d3c30f8fb30062094404649b5928e003c7a7861f1f6600c4128805d19a251ec51488f3261e26d48da800f1e9e01744a392f9044e4bd43a482511f6e4bb47da877729361c7439088a125524bec93d805706fa090414a92490de647f27dac22725ea3ed497c4fb7a8f628a44da91b5044e4bd497c8f5f1f6b20249244f5f928e4be411392f50e9209443bb949b0e3a1c849548ed5a5f6175c6c3c0572a49334619e808e872b0e5404649b5844e4bd4392800f1e9e01744a3861f1f6600c497c874904a2361c0464947844e4bd466890d7128e46d439289b4928f003c7a78cd121ae017430f8fb3044e4bd428192df09e24b3428292ed09fa4aa401882510e8a238402b852b0a6a549430385d920ea0644044937911e64c3c4a34cd1844e4bd40078f4f09e24b342828a4b25d926d630f8fb3001e3d3c018825100ba26d45dcc33d011126d60078f4f044e4bd427e92a90a0a4bb427892cd0a064b7c30f8fb30062094447a88f3270a4c3c1168947136a2ee4303852b26ee1bf4383927c977314d42e884b91cc21d0483a836525f5251e11392f525f2003c7a7808100f6251a4dac00f1e9e089c97a84f126f24b324a3d1fd19a240aa303c60d0c0e1a2230fc22725ea09440078f4f0c3e140c278850509fa4b7c96692ed2552014429c855d11c212ec38e86fd0e8246d42d485d9136a4bec01a907521ae0d940c881110fcf251c116461f801e3d3c30f822725ea1f9c8da872525f21d24128924910121ddc514947b0001187e11392f50fce46d439292f90e92094430f8bb91b0f51ec51493ec8c3f187c966800f1e9e017402f90d723fa45140d892ed0c2a521a5dccbb9100f0944007808d1e9d1f9e5dc8251001e3d3c403902b00b60234403902b25f2089c97a874904a223cca3d8a3914524924404949b0eee4aa4376871d0fce15742ac92de9277003c49d8f4e900f187c966807b100e003c7a792491daa017c6c34ed584a24be40078f4f20ea45140d1800111e64c3c3798d87a6de47f251dc29524f5201e027821b1772187c96684a125f2089c97a874904a2003c7a78d87205602ac03d802d0226435c02e808d28f628a407e92df100e526c3bb92a90e4228ec97d4d87809e2ee4924800f1e9e016c97c822725ea1d24128880905fa023447b947b12ea28a419d949b0eee0b14954872122e20e0c97d4cd18606305216ec2dd086d2ee697c822725ea187c966800f1e9e00dc9548035236a1d142ae92df100e) (ReplayFast.packedGroup 6 0x22c9548037011a23cc9f2808123fa06040c2807f0be24b343ab84d0860302f40078f4f2056016c04592a9006e0234479930f010247f43758380817b089c0078f4f01164aa427e92f50eb6139496694670be213ec976872721ae02048fe902b00b602f4479886d2a1645140cb81ed28ee003407382f7249102f604592a9001e3d3c27292cd09f64bb427e92f50e4e435c01b902b00b62ee2045c0df010247f40078f4f2056016c73c8e7b00aa022c7d9857f017a4bb437885d925ea16148da803506020234281904d1cc10c0639280350e9a016c47a88f3270a4c3c507822d11f63054127834508820bfc18085b18c52256c16b458581be015405e92ed0bb21d14a92457f81be02048fe800f1e9e09bc13c827d236a49ec65492f4817b037c02a94db11224bea045c0df00aa022c97a94db25f6300c04592f501be015404091fd0e9a003c7a7902b014e176425d8517017a253c50e9248817b003c7a78031017903b638495428117037c37892ed001e3d3c07692cd09de1cdc113875b2056029c01880b900aa549425e85df0a2e022c2a588270f0209a47af88f5017b242c05e408b8e6e037c02a84bd0a2e54942e786f125da003c7a780ed259a13bc8158031010247f402d86850a56188496f919d0aae27142bf8e0911fa18e404540ed8e6e037c37882270eb60154a9285cf01da1a149be946700fe1892076c0df0e6e0154a9282270eb65104360946681bf02048fe800f1e9e40ac02d9075006603b493d82790352022406f90d70b0a1d5c3a692cd199a4bd22c2d02b001e3d3c02d808123fa41d401980ed24f609e40d4808911e64c3c1c0c3cb2491037e479950b261e23d410c89190726044437a824b01be2e6a076d07501da4bd41c092488b031d146c3451ba69e18021c0c08123fa003c7a7827d006640ac02d822729422554a3d8089011a06440d584f121ae4bb440f92cc81db003c7a78033010247f4815805b044e1d6c1c091b504de03b448892cd0eae49241e5895528f60234266c4eb09ca4b7c9548397904e515a076c08123fa003c7a78381236a09bc019902b00b6022404091fd001e3d3c1c091b504de00cc815805b11ee25d492482f701da4bec39a83968773209c96f4397844e1d6c3be87fd0b010e0615182658e72247411340ed85021cbc1b28089128608b2071c0531951020604092f501c649ec14e80ed0f09038e0078f4f175a020497a924901c646d481580ed044e1d9c132428f8e622532071c08125ea03b40718226851720fc1aa4265801e3d3c145803500b6022447a938519e1038e39c80e2824f1c743be40e385324faa040c00f1e9e40ac92482270ece0a3c09386f701c6063400088f3228a0204131950705de0e440ae90d7099e32f20aec1ed0b61020637b800f1e9e4924147902b01c6063400088f327ca016c0088081259a1d2c977855725be099401a8037006246d49548fb30e8a0572132c081259a1d2c37b800f1e9e492414780e3031a000447993e500fa435c03592ed28f628a41cb826525510c4e9a8800f1e9e00c4187890b136208f2187c71d0e8a1d0c48792a881c7049c0078f4f24920a3c1138767070241d426691b501c601f426782632a0e49ec189830f077206a421b800f249245140818483009e0b845d484470475038e37b800f1e9e40ac02d9249051e0e0483a8033011a23d4093822721ae06440888a6914d6238c5d780e101c62e345d1831303f9133637b800f1e9e40ac02d9249051e0e0483a8033011a23d49c2812701da089c3b387251cc608b4507927b06ae133c86b8191176a0c9c5d1841504b61332267c07d0766541a1c0c6f7024e003c7a79249051e40ac113876700b6133c03e811304c6541c189830f07660ee421b927b070246d401a87250a36023447a9351270a25343f4822d25524bec1ab93968703014c1c084550475133e37b8127001e3d3c815924900b6435c2c286ef099e00bc01a8037236a3fb495444cf801e3d3c815805b249203b409386f721ae0a3c04688f511ee4e1449e84cf236a283c8a2819703da2ed4199820e899f1bdc0078f4f2056016c924828f011a23d49a8812721ae161437792fb0e42014c12087452552509c2d484cf02911bbe97d8721001e3d3c14783570dde23d49c28759045a1d223acd2fb001e3d3c01a8749a36a0dec7bb46ef801e3d3c0468001006a1bbc8da46f7844e1d9c00788bd1e9d161686b8127001e3d3c924828f2056016c28c91b5006a1c942c2835706fe08b493d8949033a2ef22c2d02b2492049c28c91b50a36133c86b800f1e9e052426685db01024bb496686271459146e0078f4f051e013402a8fb325520ebc27e894928f63d7a28cc0530e860e0c12044cf803a133686b8127001e3d3c924828f044e1d9c81591452962065c4904127844e1d9c093874886b3014425d4127801e3d3c924828f2056049c976835925520e5c01a8031236a3ecc14a88e124f614e481b8518872f0e5c38e87250e423b548da4397801e3d3c278874b2056016c924828f011a51ec26743598e96003c7a784f124920a3c815805b006e0234a3d8a2904cb206ca4d4127801e3d3c278874b2056016c26688f327ca01ac86b807d09a217c443688f5044e1d9c450927b052a0ecc8da936b143600d41779075035618c4093810f001a039c0f5818a81db003c7a7902b2492))) (q (ReplayFast.packedGroup 6 0x143c482890313c619ec21485650d9a120410940bda28a020497a874b001e3d3c2788215236a201c47993e509a217c486b8251261e0c048fe878d07223054177821103d601dc47a890b271623dc49e947b1452038c187927b143641d492480c11f6604940558187271e071495480bd25d904960078f4f261e305417890d70e9613c49f284d10be209443c68391010201dc93d8a1b20ea118c10c92ef0932037473c810f11be143c481898f074a0d14092421180ee53e40c540c1801e3d3c97a84f10e9608548da8251041e084419683250eee526c0608721255218dc28b92fb25da175c1d5430f801e00041e782ae8603020403b8215236a003c7a792f509e2201c479930f0e964f9426880e311f2265447b893d11ea242c000822717ce0c5414a924924f60c04011817701f10c0610a91b504a2003c7a792f509e2225c97d87430722020403b821b228a120c1fc835706023ecc02780ab01f200b40b68a828603120c10781eb01f2004c05289b1048504a622a82ea81c717c410a91b50002003c7a78301061e435c07182950251038e007800104a247f4157878d0722286c071430f800209440078f4f033a054493d878d052a47f2180c251010201e403b91fd21ae05443c64215a5ea058c96682151f66003c7a7825100c213c4924803528060eba10ac00f1e9e058c966806125ea0944040924901fa40dc1ca4163844e1d941c780808003089c040816100024b3206fd14509124922006c081001e3d3c05580f9228a07ac0d88212800300048da8227042a4bd43ad800d0e5e037a006c227042a4bd49248081011647f43ab800f1e9e017c128800d000246d401a816325be0234479930f049a0bc417a93e509a21e3447a938527ee154424c821901ba39e473d9405045a27941648325068a266c2148cc11316240c24988df079e055c1d24163844e1d6c41387810e3a058a132c6bd1185085600091b50e4a08540b192de842b020400091b5044e022c8fe800f1e9e017c12882150ffa0e5210ac00d04a2206466b4163801a003c7a78001236a00d41138081011647f402f8251011a03f447a92491f664e144f2400d8102089c0078f4f02c24b34278800d25e9058603d84ac801b089c3ad800f1e9e13ac1dc89468003089c0078f4f0002003425692cd09e213ac97a92df0eb61ce44138780801b0004113800d095a4b3205ec033232e50040b1400d844e003405e92f481bf51d497d400d801e3d3c1138081011647f402f825101be32f4006907500a614641bd92fb04821c843a292a9006e023c47a889526a24bb4a1381cb109e2e92006ccbd01be089c040808b23fa1d5c24c800f1e9e017c1288033011e23d447993e521c61344006837d1ae1003635a800f1e9e00cc9a8830f044e020404591fd01ba1f7c73c8e7b0482015c02792a91f661c8ca13858706261654006816082532eb493d40df81be038e49d907481bf14646b84001801e3d3c040807721ae0cf4040807700f64b340078f4f04ca4bd427880df044e022c8fe875721ae017c128800125be08541bd90750066023c479930f049a04443c68463001e3d3c278825100be0dec83a8033011e23cc9f290e30aa623d49c5837d25f60d5c09485ad01c508560078f4f010201ec966826525ea13c40088227011647f402f825104821c743a2874325524bec01b8cb3011e23d4427933e81c7003c7a784f10eae126402f821904a2020406e82270fbe39e473d835706f60df483a92fb00661c8404788f511e651ec9c588e3261e4f945148129049a438c28f85b7056e1544184896f0cf500060078f4f010201ec966826525ea13c4113808b23fa1d5c03b90d700be094407189550f1a000447993e509a205640798c2882c34d4402f8219006e1c8c471942727ce143c349856511de27aa071c251001e3d3ca3d808f006e00c4954860f1f65037e1138081011647f43ab90d7001e3d3c02f940f24f502f63ad893e811701e42ea4081801e3d3c04091fd01be022c137857f00a646d2045c161017a003c7a7902b00b6022c9548037011a23cc98780df010247f407191b500a632a497a88fb2491038e0078f4f01164aa401b80bd2056016c04688f526a2058406f80e303964bb4a498301037a435c0c683cf270a047c04091fd1cf239ec9ef822d088249241638a0307320e74314897b06d1038e05e800f1e9e40ac02d808b255200dc04688f3261e02048fe838102c202f40078f4f2056016c04592a9006e023447a938526a2037c04091fd0dd61d5c3a692cd25ea038c8da924913ca3ecc026828f003a4df20b0d27b017a003c7a7902b00b602048fe9145035e058486b83930429058605e800f1e9e40ac02d808b255200dc04688f3261e02048fe8161259a1d5c1c0416182c2003c7a7927b228a06bc2ef85850dde07ac06f8113017a40ac02d808b255200dc04688f7127a01fc0c3861525da1b541ee82128ddf02f40078f4f2056016c040821523f9177e0078f4f24f645140d780bd2056016c04091fd07220856501924882c349ec05e800f1e9e40ac02d808b255200dc04688f32a164c3c04091fd042a435c5098393281e4b343a39145031a07b40b085f128cd08560c6927b017a003c7a7902b00b6022c9548037011a23dc49e80df037e451497686d5090e08522e7c70f10c9161606f8113017a003c7a7902b00b6) (q (ReplayFast.packedGroup 6 0x24263b193b6920b375c481c8c91bb124062d0811c91f709bc8e048f984b603d418b48f78d7a1b8a45ec58f0dcd228634f8226912b03449a3881f919a385a40ccb1104162d023c8c0d10f21201e1d081ed06091e460f082eb05ca04dc3c6478f8d7203940fb478d8e7e09023bbc231070d1d662ce86228e9303449a343a3848e0e8a3a3c0d103c11c9635d865b0dc51c8e28685648def01e401642118e020842377c96b13191b363e488b6867b0a8419e46158f960354175460f86fe218a2fcd3730ac9177e22a82268bab1afc98b45b7889a12421fcc47707f116b63b494668b0f1124a724585a7b221922bfc6b902b213149ba81f68aa711bc35e88c329461d8caa14551828e079228cc44729c9143e4f885ba892311ac24844d388d60c72268c5c90d111336262860489031a0c37143fb82a20e921ccc6bb07310fe607b9438877319741d8c6990dc50e7620684928733195c371439588de4d621c1c76104c10d6e4b789e2867b012405143138ed2244a180c9a514bd0bd63a1823c859311a49ac4295a03644cc0f690c4851f1454344425194ba274c293422781a2079a10ac2bd0fa5084638787d2841f143471841fb88d20fec98141df80a608ea0cec253062d056e477856282af1ce411e41278d3e4d2a071c23d04761bf4008826281bf039465640c18d3e079a052c07f26f1023e2348b9881031cc44f2406b809208fa017c7350e6e4a9a007c05b011100360ef86888003089c0408001014a0584966800f0eae47f414e9249001a023a007c0df0422083c01782270102058496680c1014a000412880dd001e3d3c73c8e7b00d6435c92480e3011e0a748fe8cd1042e126447a88f3270a4c3c9f293df0f1a4bbc26882c9058e0e741cc8157120e238c28788e6811f02040078f4f04a20304108802f01be083c86b924901c63ecc05582230002089c93d82a9033a01e418a808f01f223dc0f580fd127a4b7c8a284830dae084a035d249001b089c0408161259a01ac479930f042a23d49c29351001a41d4089807701be08441078223005e0304052800104a2003c7a780e31f6602ac02680f903f6049c954828f037a05b41894127809a1cdc9e4829481bf003483a820f0e621cbc9548cf325f501ae108802f02b50036107802f044e02040b092cd018202940008251001e3d3c73c8e7b04220cf493d829d23fa1d5c035800d06b6326a006c00d044e02943ad812680d70034113808102c24b340528211005e03043ad8251001e3d3c0c88382801b037c113808102c24b3400080a5067a49ec14e91fd0eae4924108820f042e00bc24c80c104a203740078f4f1cf239ec3fe882725be02349fb94cf11ea23cc47b855105e20bd498789750f1a0d0416582c9001a04441cc88e311ce241a006c00d25da089c0408161259a0004052833d24f60a748fe875704220304128802f001e3d3c04688f327ca13442f8820f1cf239ec86b835b038a1cc439783010cc9003604080a500020cf493d9249041e037c128800f1e9e089c41392df0ffa0844060802f011a23dc4ba834105963ecc49e88f327ca0a748fe8161259a1d5ca6782ef00d61b4486b807700190e0e04788f3261e08541c0c7fb0dfe1df219ec211041e088c0178227010203040008251001e3d3c1ae81a9011e23e44ca833d090a492219ec3cf07f20e44189c2b705510846113808102c24b34052875b001e13347a7420f844e02040b092cd014a1d6c0078f4f099a029400091b5054649ec0078f4f062641d40d4822701020584966829923fa1d5c924802f018209444038a4711e623dc177930f27ca24f43c68a1309a20e4486b85f1042207ac8a28483041d0c4e113808102c24b340528001053247f43ab9249054649ec01780c104a2003c7a783132552139440388f311ee4c3c9f2893d042a1e3450984d10722435c2f8821100ee2eec089818703d606fc8a292ed09061b54109431380a6089c0408161259a0294000829923fa1d5c151927b0e7200bc0608251001e3d3c378952525da13bc0da88071442291c47990d705de4c3c9f2807702261e34268938f072217c4059821103f65102017c2270102058496680a50002003c7a7802f006a00dc019803119b246d495490751f6649ec10d8299093e1bc405584d323fa4bb451090d705bb01dc9864295a882549210ac0c104a2020411382ef062a47f40b1c7570499056e060880681c7500c4f240c1844e02040078f4f00c2058496640a5844e003c7a792f5042a46d4052805900ba017c03090d723fa4b34480876705ba49ea05ec11506a9029605281632599029610a91b525ea003c7a780a5005e00dc01992a920ea1d14a9285d9076102960078f4f25ea13c43a58499042a46d400082510102089c40388f511e623dc98793e52a1625d426880e3017a052c03592ed018230548fe8079062a0a5415b924924f60e4444b92fb0e8602940e7914500a60e0c241824302ab0b1419b40a5810202940f58b9b02b641d40878124814b29bc07c8b91014a0552187c9b5086d0c0697d85d725510ade03c8be6824b176c4a540c1842a46d497a8001228a03048fe82951979030697a874b001e3d3c278880711e64f9426880bd0bf24c3c07192ef0d6a51ec51488f7127a23d4485849904a2020406e82270fbe39e473d82190f1a118c1cc815902ae237c15b92490182) (ReplayFast.packedGroup 6 0x163c3eb87930f2a22fc304868892972fcc3258693023e211c681844517461eac52d89f10b7e19d4128856b150520662ca86330b7d0b561ca8a3b000610a416d869f13260e5451d800317e620640698dcd019602e46bb83ef044e10a416d8d030882211c34f856b0b1e03f49f08dcf0f5214341288dd91eee047c4a58dd10292192c34981170a4e27444eb897f13e2259416a83690b7e2eb466083450b2a35246ce8dd304a61aec18d8a6985f61a224a5cf770d3e207e2ed88f684a31a5c1288ba290330e540018a3b08520b6c9a393ad1bb2218c2ed894a885308241058bf285b737541038c0880070e5451d822700062064214820b1ebe207c16d9347135a218a16dcd17103e3624423843d167a02e406980c30196381466c88cd1c2e1aac22c8f7725fe047c0958e0f005a1a4c5348cd5065e08941b682db130129a604a88cd1c2e0fa421e8c711b620d141b4898112c2274c5348045197a356407a810a9eef1aac7f7481f88a204e40f286ab103d3d7e214820b1c12207a65ec56b1979011621e83250089382635588cf88b222d2214cd031baa10a46e686a901a6078c09b81391aee233c2c68c03198208ec11286d70009300e050810c919f37540699347119e3762214cd03180610a43d087ab1bb22e6e3558b9a99b31d0c1214c03888a11046ec8d7714071aac7ef44299baa1a3c5868d031032280c6ec86ab08b24d1c7f78fdf25fe02e406180cb023e04ac6bb8dd1005a373c2b7850d0a4e27444eb89a512fe27c44b28429116a211c5d74429812a076433b8e091806088c1128cc118e23674232834508520da415a83cf1a9209541544c71880a09641544c0385b210941b54a5f8d82230a501c8cb1ba9233e4678dd6863f15bc6e7431b863e10cc18d49ad827654b24cfc45119b1011615a82d680073ddc1ca8a3b03b2089c34f903718e2340c6bb8441180637647da80031ba221443928dd30d6e16544cf80451b9a1d4c4d640459bb235dc6e8885108822e8c0228a5e933f22942c58dcd1b9e2e8c2868994808b37646e888a503b21adc2ca8a03133d000e81b8d771a061a7c09d865d03ae078c8268045014203ec7af823b198208940014fb58d2a1a5c6e88fb51b99300e81b8b11161a1a7c22c93471fde4bfc06980c3019604ac6e88dcd005a40ac04a86930172340c6bb84410ad6163c6eb8dcf0f52143429389d712ca2eb46a48c03198209541579047055141de2ca89a09c231fd481f4cfd8d3e1b92638cc71147641dc7bb8cfc9c0f00b4389851482eb21dc0ba4cfd8d7a162c2c786b90d3e0764371865d0cb6121c244856b11ae23347038e111c2a386428685950d2611649a388b701721e842938e6519f941de2c788d71c1941d609d85e6935b1a7c06989ad275941360eb810103c5411e39c8242935b04dc09d89aca08b163c815503f88f2231281bc69f26413f7e09c8fee9eef3f7c7bb503181a64d1a815c69d13253fbe22c81e49fbb11647ee93469fbf1a7422c81e50396278a7eec53d27713dde1ca8f7711ae0e5464d8f771f6f233470c4fb582763ece06981e29eef326c4824f5f8d76196c3704f4f868a248216dc96105b622da130c76b04c10b6e3d082da9dab112c0474e7b889a22da49fc6e30cfe1892247c69f0896079423786bd127e123a73cc07904bd0c2615a80e50611398e86781ed204505d60ba83c685ab0fb416a4e0b92fe0d9a704c8471169361e237848e9ae3232446a8e1699e31b049e0436d888208941f6836c99b304e40f04cd78e7e08fa2b2c0e506b70c241ad856499a722dc2e7c73b0b9e1f5a2d8c2b50b61334642085a6997b149c2868e0a9967111c2484c29817230a249ac9350611241e39f823c900f11940ec899b120e262c4b58806995323fc4c483a0926b24d44b64c77848e0c12639c3cf09252f9e9a1836694772f9c63a8a3b18ee232c6398c9b8b1e31c634f899298bb162462bc69b13250e6634c839885ab0cc411282d5084a0d9a614c11f03c130961298318982b0d141eb836698071ff413483310ee60fb43c2920697cf28ec4648c76977b0dfc2494bbb8e861cfc45c4bb981a64d3251dca3b18ba2ed622694e4975f190c2df4bad856a0c9c16b4ba38f561a5c4564b9b88b222da5ccc45925fd29a63d088b6947728ec5344b8d84a6101415442c7884a0b1c1b34a618a1a149a51dca610d3a28ea530c9930b1e2982566c73b01212a0e37286e70d76176c3324a6f8d7a29ae2c786e494d323646394a6191ae31d2523c25b286928864748a08844f089c51087491477233463b4a2d8f8a1eec38d4a298b160a3a510c2270b0e317250dc401091922562048492844f161c44a8226941f115406881e1025604dc04a80a1283e1e42484c69d08ae1af423a88b7118623143df8908940714346e749e78b161a6c37040c5819a03124f1c69d11ed0316062802c938b08c4154454b8d0a152a4d8c9f10a1616ec2538546935b152c2a389a38e7a54924cac99f14bd263643589ac91471dbc451496f84b20f0a44ac20b11422252180c3010a45253628685228e8f113c09c874692972324373858f1bad251e34c865d11ed24fe0e586e2927b11543a3422788aa22846ea82270d5624ee4658dd89243119435b815910d607dc1d2891d931624c248cc741097924463b38260921f1fd423c831900f20c72450c4551141)))) (q (q (ReplayFast.packedGroup 6 0x9f41449146a8ff01bc0398316a8f305c45235477a98a4f44362876328154f6e9ed8cc707ee2ff2a39cecd04e23b82a38c595255151ae360903ea8d3138c79254639e0622ac77f5461840201dc10150f1889e050c06b81e09f9343c47e483032215517e42f8386a8bb01c40c0545b8eba231aa2cc76b00f2098aa28c75d1181510e2d38688a86f50dc142827921b150de75c826d1d6d1dfe3ae88790e021dfaa17c071030d50ae1f18bfc9cf30f8473c542780e6541aa0dd23b246e1ffc91c4bab80e62eaa4b7c17b12dd4cae319932aa82705341d2534d8d4a4d32a01c8cd1ad105f60be81fe943f1b1423d8a1e8f6b500c6e447b390ee231a376c7b50dda1ecaa08c7b9193d503e0a0838aa81b1f2c1745407919a501aa05d331276d50261198384a80f235c72054058f8e4ee2a01cceb048e35a2a00c1c504014ffe32f81d6a7fb08849da425d84ba4d022a5c67d0a954fe615e843682bf05ac0af40e988f6037407453f782ca24029fac6590b3a516a992c34d264918960a186249cf33fdc73c91b6a7db1b1498b53eb90be0e229f3c131028600b29f0c6b927954f761fa83dd17dd4f6e1f983f517650dce227843506e60b9250fca1f00f203a29ebc6fd2a394f5621a842f147d4f4e60d815917394f36096802ca79308049998186908b2fbc6e1814f18b10d3e1a78844a78b0e1c1c48053047d2df65be8b810e354efe3d38d1ea76b0d3401649359fc6119c49a42e385c60e329a4c87526914e7618c939d06394ece228834b274f11e443a8871147f4cec51f8436a747118422e8c58a72f117c9cb539d80f2541a9ccc7f527a14e5e22e8d44a7230d3c21b538f8e021bf443c5389946a251211cc23905d14e0e984848aa6ff0144260537b8046061a9bad31104594dc6420871aa6df23246ff535d80e6097a9adc0b105854d56a6288df27a108de11b82e886df0dbc21b53538d8a11ec463534d828e07a29a5c7f90e354d26438871aa5eb1a9497a5345919a36029a1c7f7193d4cfe3ef93d0a66f11cc21b532f926e47f22a8c4510aa14ca60ac86b703e54bee3438544a5f30afc0ce5249934a258a8d3c45103c91fbe3f787f30e3515fe232857e941f1d1c50750e5a5f24bea844c27521c9381e2518e06975f1a345d742c788820b1a843c277210d147e3a5851e949f01a4527481f8e82207a65ec6af24911cbe39791a682eb11d40ba4c71813231c216dc59d05b50b5607a82d4941715bc65e41f18d6e07c23bbc03321110eb62278776823304641d648a78c9a529a1e5c0650795166e24e859a83b7229c50540a983b602a2473c1db11cd058e0368162805f1ccc0174ba3888a2e8a2a8c6a50aa14c9e13b94a0a61b1284a2c530388da50e2937d26f10fa222c444926c86eb112c97f411586ea04524e0c74113813f9e02b8fe6a2e3015c8b852fb8d8a4f44a6293170ec621e297cc46d12c94bd60f281e701564d8a977c14503d14bb61299434a5bf1af4a2845898d36162436f481f89721aa440f52cd81a626b2954d3bf03e549f622892fea4f71adc0a781f2a49318b4995419d88e206728fec50d0d2619ea8dac16d08e60f0a8d7c435085a08c417346f786320c7405586f68fa31aa40f3453f8fa24ee2297c4790fea23020fac6b9118622fc22d87df0bf207d2210c47b03f90ea6297853f0d110e9e1d48421074d2a0e8bd820085171ad42ca8a830bfd045608a828a938301544e051ab80e2044c0dd81869c27194c328863f1c25469e1b2822ca33b01dc07c519980861cc49ef519780224df250ec75714390b8e027873f05c608fa8cac2690f0529463ae950291bf1d8c3fd47e78e5e0d943f3486d8eaa29422ebc7410bad1bd698893de82a70864436930f049a092c07386f502a6237a8c9c01101f1464603c80f8a0eb121404490750681463617c8485299d451617c94ff0de543be16788130675423e39e804b211d43b61d78a25944a251264bc35f192d43ae4a28975090a0d02872c05f098e1bca871c2a30f09438698886f2a1af23d404445d78bae12e284bc70f0fb52cee053855f16750ebe14183aea1271e4ca095091846e0b92847c5370979423638387da9287250c04441a1831e0682844c05d0322022205fc0a7017d42061538784a0eb51ec4bc43978eb60e5a826d38512e5411e02e819129bd3fbe3b0826283e3053c0f84fdf8d46114c9ea4fb584a610141574f5f8f721f0c38d4f338e7a1cec2f24e058f321a226c4c6a501661a226bbd347009a3dda66ac17902fa00b2660c2bf063932f63478a60981b1f043db871a980f215442c871a97e711cc361817f04012eb638486fd10c92cf6239816d03f905be361816f03fd2a0e2b18a3b91de27f24b2c6c302de0802467c47302f607f240fc74119e65494312c0d903d110a634386850c490b6e32c9074844f4a3479984e5255d024641280908007089c0018a3b040e2a0c51d8003072a10a416d869f12ca3ddc40f88ce9507233460649d784a60c6a4b2ca3b044e081c001839508520b6c34f8965180e1aec372858f11ae4f824b2ca3b00060e5421482db0d3e17c433288f692971e5428a42d5812e042a113ca3b072a000c21482db0d7a089c34f86e50b1e4f844678902844f0e5451d800308520b6c34f822705aa11442a880c103ca374405c80d31b9a252c6ec88590d7a23dc8158665116e) (q (ReplayFast.packedGroup 6 0x18d43208b668da704b436955a788c249eaaafd55f078d344e02884bc8a87150c68955a5a42a139491155a3ab1e564678d95911e79568677e8ef509c63bdaacfc6870d0217a2acec4531171566e09c81d6ab2b086caca55998d5622e2a0ec44728394d36228934c826b168409a5597a7ce0792ac3c2f92b0d4e269c487aeab1f563c94b84e52571565610f82e6ab27563c78d959189c63c9aac7c4f109fa4a02ac6c68f0d1a3772ac5c5810a911b4e2d286d2ab13238425c8e610e820e2a03cc07926d5525639d94950fb5561e3a894ceaaff55fc25d5585ab0a2fe431c8df0ab0b19143168bfaab0721ac8664c858c6e190c642558188a6301c45c557f88a2050c02881e0a84345848df826f1df5425e3809096871311449fe8389070e086c9f353cda79a3bac1358ed6a79b0a0413a9150a6ff1dac9d58a829e1f086c787434d8c9a374a067c0cf005904d61a68134a2eb1cfc03546d3869a1b4a846c6fd2119454e21894208ba73ccc3ed44d18ba613427e9d35308f613741004fcf958e0c8c5704f53809a4f32787c21d05513bb619188fa9db31cf425c4d138e7a4dfa60bc43108560e321a9c47510e20d4a38fcfd31faa3f3c7e68f5309c60b3c2908d1286df19441b74377925a07ca1b7c6370c86305a148c37706dd0a161a5871e84f74e3c4c2427984f209ec142827105123bb213dc279052209ec77642859d9e09f48a4427984f23b6413682851dd93b668e7826f1e1d09e68ba915304f23b62abed57d2afe09c41448eeaaaff3b5c13e9150aafb467c79e826f23d955ee21a842f071955e631b86431be155de1d5838caaeb1a443478de4aae74c1c9e5557188a24ed699d93b5086d55be03a810aa1f70bf417b90faa3e30bf417b91f0aadb0c0c91d556b8e121bf442f545f84360884a2f47d181a61f42a2fc7170e0a517aab4c20914f9559e7c382d122c15596228870f26b64e42ab0c6512ac1558e32686431ba10e8e23183a29c431a44347868d1c4155863218bf8aabf0e2441d93eba94e4faaaaec6af0bf94dee00d937a84a31eac2228250aab71a942ef42ff88ce076417f55598d6e05640fb55578e2a1c0c43254ad88f652b2aaac0a102150c1e1918306959b38245668b9a8f1b0bac029878c860f0ad418355018d464f1c45a43a18c7e053ca54927a85ff4c1c4c3862903de0bfc1d053d3a89a077c0f04845a5fe219241fd3d310890d561aa883ea9c31aaca05541388ca504a6c7cd8f2a0236626c7c84d1b1d0b6e35282daa7a753849e9430f80460d441875511aa223662aa9c47b08b24ceca3b40d781ae554609b81e0aa9f0edc209554d8d8223129b8d33126e21a2298bd317083152b699d94ac8467102c119809f05512476232891caa97089466340d98d5204dc06c431182ce0c42977c6a508aa035c977554599d208946984d8f9096363aaa1c43b06d1036606c81e2aa8334e41e88d44aa7f3bec77e84ed1ded0bc617883a0aa7b277c2ff55378b2a12a42dd54139262262ca0954838d26520aa9ac2b5088223faa99c44b2851504e1a283d5282554be22188acaa531bf439f949aaa4719cc9e555218026008c0a454f19eee35dc0a453bfa77e389c69987a91c814efea7887a5277d53c6a788d30907f20fc9a5551f91ae2df2a8ec805220d546e17295198f261cfc3e9551787aa0e92298c6a10d1214c42f65501909e38da1e2c3c52a0236021e2c3e907ae369a1a9c35307890d9e1a28366aa27094c238934086ab1c5401583548a7f115c29f551187a23722a85c21b043a0aaaa45c7c71161382e24c948a9337382c4cd4cd9855633641574a1b97fa235c60e47b388ea1eca234c469143554061ee8d72840b11cc102548b80da522c0b1431186a24bb2058c311016133660248cd8a8b34f44a6292fd11bd46d659e816d28b246d2a7ec73905d14ca62329328a9f71bf44304fed80ae3fb248ec1590d6e0e9448e81f2a9f325fc49854f388a650129a5c7f7269550ae32590ac90b7114c42d86a311714f769ee94f29c1f5304024838498133024329864b1c1d302660c864718114f769ee942aa9e74f746d354f18f56389248ad385122953ae22e848aa9cf18f46fc54e182a2053464654df8e1e1c1c43c503fa07e230436094dd8ed621e2a6dc76b055d534610f821d0631291e12d8a4700ee0c6aa65c6c1118d531e904915905a23dfaa61c91d074153061c294a7047d095e12b831a82f705ec0bb802ca97f52f403e8316a97b0c7418b87672a0d4dbea03936ea9771a849c654b79d8a3ae41388eb6936b233460f40b1816226d2a57c64b1c6551de3558b9b28ee1e4c9e854ad8d4e4ee43de94768c4b1aa4228862487f721ac1fd54ab8b4a1a22a04c45102865022a54c931125206da5a6c11f10312d265a48b4d0059529e1c2874307114dbe9b78e00a94711440a1838b009e0782a50c9cf13de149433a85ba92df11cc4b7533786964cdaa4fc11f1eed51c635b863328e14f161c3873f2789526e15582b100e64daaa49d00305a23f6a169c2b505a5523e236933c840b1b0c0bf8204a91b21ac2ca863102b21802a43c34b02e939e61238e78a3830a1c8e05459a8b20f1a776cee31d960a1c77654118fda5042a42c67d0bcd516e3ad945aa907149c33a85bea90321ac2ca92a98d6e4aa2a39cf7706fe382247dd47322c623ec77e5473a8e6) (ReplayFast.packedGroup 6 0x155c55f8827250e483c41487fd093e13bc25084fb250a1e2c38587030e2a1e0c134829d054622448e991792512017c1668229129e1bca55fd58f09de141427d92829463309c25184a5157e28c4326863b0c8e2dd45b586a3160f1b043444a31957e22a4250849f16e21ff42ab870b0e06008400c8f1b1e4e30b441488270f063cfc77d8f4104d21d3c3c58a311e1a12145198ed70fd63bac17c806d299d28ce3948043059a4e24aee4a318f16127c78d872909423c9c14e82a31dd63b5c51982cd14621eba575c4e109da3c7255fcc2716ae2e1c25088cd165a2d7c55f8b750c76551255fc4a1093e2dc42ab8c27094a248c3608b070c42188c9e087f5104e4eac5758c2d1dca194c44f824715223b9c2068abe96af1c2c3818b570f0619346164ccf898a2c6a5abc64d0aae333c24f8b710e061c542528f1b185a20a44138cd710c256b45ab88d90bca2ce433e93c099af232c46c953916712ae62238d868aaf155c55c4ccf8b1a2dc2117c043045d30b6250849f2b212dc624f84a10e161c0c61695930efa3cf25abcb7109522d5a616c7030e16128461684e1199d2d9e5b38b750c5e2daa616c7030e16127c78d84a11e2e13b43be8f1c984f309c61684e109de127c2768f1d0e061c2c66b877c9e6313e47944c2d985a335e613858f0aad30b6613849f09421c2c3818c2d1e2e333e27c877d1e5130b6613849f09421c2c381850509f61df49414c27893e128438587031572309c59d958e984f128424f95931e7a2ae45a2c70b0e062cee2c7877c9573128424f8ab91e363c9c26f8f309573128424f8ab909d613dc9404ab98942127c94584e52559293e23b820294730b2caeb488b8e161c0c3be45578aae128424f888a944f13f4a344a238056008400c80270ada15cc5a4488b91163c5c2738f18911713cc2708f248aaf13ec2ab43018a1a0c0240ec47b1ee51c8635e93308aaf128424f850109de49fa2aac7030e2a21842aa80850942127c27d8f0911264afa2aacb4511962d0228fc6fd0e0e1f5a24ac073000d05563a58049103a1254274928b020203fc7ca9213223e403c0aa91d70aaa493c241851f22ea08ec11f92990dfa0b3ca1381fb19311556039900f223e130c406872d216a412c94f862703da30b228fc04900e6028c807911f24260f3c241851f216a412c0f68c2708922ec4047935c8a3f249c445929e82ab029c02482f7264e29244a881ed12ea42d4877880d2532493c66b848302a9125640e80490436155c9458ab9144601bc07d80a3223e000c0f580ef02be333c01690b50aaa043c94d808b23ae293c9278495253a1c8428f899f0475288e2ab928b103a4e4c807481da4260a84927829723ae2074274928b01fe447c80784830ee2421a40ec2a10aae493c909911f09064a2c24986e70dae37522abc74b020203fc7ca9213223e403c0538557052e475c00181eb1491155e90981011f2a03fc8078b3b2536029c3a58049201e447c00181eb1492475c3b38073284e028c0b694b08a3f484c02482c52516147c40e8a23144e4f944ba85570682403c037911f0906493c1508ab9141e028a519ca390e9e0be43f242298e5628cc9c287af045222a41ab88608eb31674a42875892e3112c248490b8d7e1b8a375d5a52b4102ee2a189c103d1002e165803b12e625c44859385261e2794375824d001602eaaf1c5e7123217a2af0d133220a0a348894c2d8bf630b2aefc6990dc12d6e5ad8aab01ca2b9aa5ec073203609a4aef80a3008e52f421581e0abbf3ea48998269246e267c04d95df0f2208ec8cf827f24d2001c0e0906d03424312aefc269085e0ae40f093d3038e467c13f9268a97b01cc7d4901b226609a491b8049008e467c83681e104fe06842179269218a0ecca5e55dd859a09fc9ef54a59fce035447049c380be09d48a2408d84ea017c4e1808c8aaf019c2ab94a4abb716542da88189c170864705514590064512376c8ab0dd957662419086abaf1d5c13583cb2bab4c448cc55d3a09a0ce2ae8c2cd27bd573eae784e309da3e52ae7cf9309f23e7a240c69909013dd61668f74ab9b4664ae5d04d0681572636e8606ab8f1d049854a8387662a0aae2c44b03c1570e3ad876705594366a5b828904fa436217fc46108760d1424582ff134d570635f846d040124360a693cb07aa52a2117c731045d17be03880470bdd187630e85ac817f0f2c05f890d12a14fee03682f90de64fec19c55bf81a61522046c05f04ea0232aded25709c24932addc4c51bdd437686e90f304de3af2784d259249613ec78455b987f21feaaa2c4c51e4d51f6aa28d96878751f41e155b7a2da13848b74f079dea138477b4ee79e0e13847844ee59dce138477255b5844a0fac8ac55b389ca45f2ad8c8ab1dbd387e34386810bc9349e69387ab1c3d56be35085e4845f08bc25855ad9e7e22ac7a14ca58f523292240c4810bc94c2e34c865726151f7679987dd0fa556ae23c88c0ab531d7ca334c9f8f7a327aad3c0e50bf15696ad284fd09e2483aa3bc45928ed523635b948caadb081cad3555988ca5562188c405062150c62259430a7ef04bc9fb534385824d0a397c03f0e5d53462249428a84300d400246f7a9a21bda0a9c06302a51e4622a8790897f01dc25f53cda79a50821c3c38719e60e128f8d1f12ada46fa532c20d14c955a6105956896cf))) (q (ReplayFast.packedGroup 6 0xec114849f12e602fc2f082a7092512964b9849f017e222c2f0433f893e25cc05f85e10e161c0c3be897309be02fc19f92d5045200ec24f85e1053e47a43ab806d054e03ac61382690ffa208c8c68554867f25cc05f82290076127c2f084df054e03ac15287eb184e09a41668339128a25d4898848311161ff41a040eba49e137c93140bf92e600ec114849f01d602fc152829f054e0cfc252924f239a49ac8b9815501fe4022252c33f007608a405f82a7054a03ac4b9826909b601b43ab84a5234220542428e7b104e28cc8d144a5867e12144b984db0eae01b405f80eb007609a438587030efa1ff441384a514664ba2252c0bf0e061c2c3be88270ffa25cc26d833f007608a4134849f059a4fec94d81550949136e19f8229007602fc14f82a501d609a424f91d722a247bc1668339102a43aa252c0ff203d0cfe01d8229017e0a7c4b98269237e01b43ab833f12824c3c12682ef0e161c0c01080270efa209c8f893d101f23ffa19fc03b045202fc152916101d648e4134822b02023e1a19cc2cd2331055616695d6817f03ac0aa92e1067e406c24f9297017e1ff44b9803b045212948f6810119ae3ea4167875704d20f2c4a8897505ee575c19c919f090a0a8493444a5893e4a5c01d826904520a6c14b9269246e467c2428b572b99055624f897309c600ec11480bf0e960cfc8078155094a475c14d889c894b1ff401d8269093e484c17b94ff079505564b984e3093e08a401d80eb253205548be82cd19ad0556150889c817f127c0758973007609a411480bf09c64a640808cd702aa204c5b882e915b102fe19f80eb12e6406c97080bf25c6157c4008b60817f03ac970833f2036127c94b8973007609a411487110e161fec177810122663ea42528cd7007a0b3c29091ed0eae02fa252c26905360a5c9349237233e2d5c8cc894512ea120c19b433f81fe08a2075c22902020cfc2c680eb09460cfc29d84a5007608a448a868912e600ac01080a101fe222c97188bb25ce1b143608183218a0a542fd8aa881d7245419f851712e600ec1348229093e1f7c07f80eb054a0a7c18d84db201e3ffc7ac8fe51fe6020403690e089b71f7c2af91f115c903ae4b9849f1f524a5c80d8cd7007a019c053855f05fa136c0754915867e25cc24f876f19ae14ec4b984e3266200ec114802b0042127c2c686c50d8202840c1881b216a2acc5bc814f15290cfe4b9803b04d208a4250849f01fe2a8c3fe8829104a335c19f84e32b9e055494d900f22fa019c053855f05fa0ebc48a80ea867f3ea497191332036122403380a70abe0bf4075833f123625e244ec89d249d2a8e388870314471f5c3a487d292e708a4250803b12e6478414d9259053e2a8a4b9c4a1093e4a0401d82690452361c8c3897324b20a9c91092b909ea1d3495680ff020240547cf8ed7079525ce1e78aef0ffa128424f92811b0e461c3988043048a00ec134822924420aac2428b3312e64e14aee808125763e7c41480d3092622f49568a2316352cce1a0833f05960bdc7cf80fb20292bbe250849f25021c2c3818aef255a13d43be92b895df08a407f84a11b0e461c01d8229202a2bbc92c82a724424ae4993894f270a0ebc0808f9e95df128491084a1202a3b946c3918704520bdc57783cf094204048948f9f09060b2c5998bb115b13b9e82683369dcb12843b8888b25713b5e98883ae9cf7124c5994d87807608a415282a109424964551c89d257108fe14a81bb20d900ee00c803b00421c0c11480a3047e1d1c120403b8e161c0c250803b15461e0c95c4aa3894200ec8c3849f2502010c11484f5255a040407f8f9f24422a8c80a403b893e00ec2ab8cd7a46e138c9094c27a45a137c909403b8e161c0c3c1803a8fd7128424f936d000900ee11484a1093e178408080ff0fd6309c27195cf22fa403c01d8aa3814e0b2c55183ae984f127c94b919f1f52406c02180a705962a8c04047eb8452008424f85e101fe040438587eb233e09ac8f694bd04c52dc6250849f16ae138cae782cf25312d5e8cf82cd25c128c61658faa8fd7138c141917c8bc3178494584e325a5178627484df252d155e38587030f05155696b84df253508a624f84a114622afc381870b0f0608a424f84a114622afc2ab8021003209a476b87fd104e335c2aa8d8705461fac5b884850bc2139403091d725361d5c519c2f9299d17863fe84a123c24af402f95868aab155c24f84a114622afc76b8cd710521ff41348229006a178414e8b71090a15545ab84e50e6228cc95d4b57893e12845188abf0bc20a745b885550aae3b5c66b8485006a20a43fe826904524a643958a33859a572c11645e1946200d42ab849f09422afc76b8cd7104e20a413482290bc2139403091d725322d5c94d45e18942127c94091e125764af402f82cd2baa1bca2aac3570aae127c2508a31157e3b5c66b882710521ff41148c27079e12141af835d0bc213942aa92bb257a22a43c58a328bc31c0c38a849f253a417c94c88650bc221841668e7b116e115c5654ed7893e1284518888b157d361e1148a310942127cad9918699af08a451884a1093e30b690984e524412dc61148a310942127c92c84e5249d08a624f84a114622afc385870304521df25abc72b059a1bd43794229893e128451884ef0452227c7844229946213bc27d84a1093e) (q (ReplayFast.packedGroup 6 0x1c51f4b81800e4f525bcc00726912dd600393a696e3001c9d94b6b800e4bd237bc0070ded2d9e0039092945b001c51647ef800e1fba5b0c00719a904fe003813e96bf001c6064b57800e3d7a5a4c007180d2d160039362818b001c0624909800e2422507c007141d12fe00384be9683001ca0f4b39800e4f1a506c0071419296600393b68e37001c38d402d800e00b205fc049017d06fe2ec81bf14b12cce02584ba86270c4c3114b2d808e01c40898187230a0522592c761053e509a590d53513510236018808c9637213c1164b17822e4ccc21581e48bcb167432b85e4962311bca654aef886a10bc1c24ae585060b2c87640cf800e031c0674ad9800e032c9d74acb95962ea41f48ba495970fbc1fa8cb0955356145544ab3800e1cfc8494aaf802a51b2554cdf31bf218cc5fe4a21842e1cc40218a20954727c44e84a958d862452548c6bd117d2a0635d8cfc94e72f643324a6d9fbe198a530c475118928ce06e8a32949f1b149e04a33a1f63f22496c0d105c909b6a7b826d04fe0a0c13591ce84db24b413691c081d711bc460403b89d2140c78b400781d600ec0034979895213142b6927e92e7121488b4935a292456413a8ece925b46dc138920692374e0cab6491581ee293a457c58b2055227670485db1eed226e1a594c08fd713c478c474b898a15822f0c4790e9503ae46c80ea866f03fc15640eb872a03ac2f083370d821faa381c7031fc51fae36386671732197a390c7c717351c66091890c8e0724b436c46cd88ea1b1410094c5076e124a2f0c8cb1671127e7f1850d01ca15bc2fc433f909e4cb2015c4570f9222ca010c4570d99006622f848a800f0cfc7bb80210e420cfc00c8e09005605242ed8006804f0894197915880430cfc70486ab00422cb45de90428043178419f872115223f7c5b5864b003200ac0138021093e2d2419b871928ee1b045578b750cc6060c0a78e4d0e051c8619f86ab08b24c8497f95571c110cfe1ca833e8947039449a449f8946127c354858d01a6151a388d55b02920782381c6c116be1c845ba45e18e221c0c2f08b9b0e921faa2f0c5e11701222e2b88a60901b034c9a647eba0621f5a3c0c0f703f11d2e3fa831c8e431ae40ec8595265e55b2385c7c9173517864648b868aaf11640f4433f867e2e1a29dc47b12c913fe3548fb289430d141eb886b12390eb68b4915704ea3b7a003c00716810cfe4668b2c866f1aac99842a1a35e0eb2114d43721b903ae0038b10817f0a94120403b8d3e1c82005c28304d647b2003c0210032127c114803b017e03ac00384e109da128419f80a301fe040413484ff242a40447cb849305420a6c8bf91d905960bdc005833689ff03ac5a284fe867f1284075853b067e124a29dc4a10076001c27684e101d608a43818019093e448407f81010142124c90a90111f2e07040e38409216e418412081a122fd13fe01d84ff0c9a194c54844ff894200ec326864706ea2daa250c0bf007614ec05f803b09421a643238b20894302fc00386e30d76333c592448da44a45741688f82800f12340758007067e1c0c114870b017e00ec250849f0efa1e0c3fe8829104e09a4152829f113e56dc8e4920124ba497c166833905f2574a246c0eb000e0cfc01d84a1093e227c92540078076127c250800711364a0a003c0eb017e00ec11487030942008400c84f9000e028c07f810104d244ac91190171f4212348f182f701024624150925b03662a045398bb1283a090a040c2cb1dce0202246c4a11f42488c895829b052e496c8c481b305962a045368449091a10cc1724007894200ec27c800709fe496a003c03b09f203ac11484a1000e488a29dc64d1659001e250912b01fe04040508007202d13fe44f803a81d700ec25084ff01d6138427c84f3255d13fe114803b0a7613cc2ab84a1093e13fa29dc70b0e061e0c11480a1094214ec24f8229054e492c05f803b223606cc2498a808a7700ec250849f09ce08a42ab84ff854e227cade400789423e8438180210032028c4068007217a419c0d09189133e090219fc229054e178205fc03b0942127c05f833f0a7617842aa84e109fe1c562428487220115562aa8487091247fa2aad10d090a43fa29dc5550a7517861148021000e0064406803b0e161c0c250849f0f0251d44bb858f0bd6189c5b3455589f213842508554867f00ec11484a1067e0a9c29d84e109f215569118489225514ee250849f0a7613b49078489223514ee90a84892241136e34f86e2867f00ec250833f09b613fe9008489221d136e24f84e123fe122488644a58e56574219fc485090e127c19f84e121fd0cfe2509100817f00ec11484a1017e138427c84f3255e1294153833e894b00ec05f84f90942138427992af094a0cfe92b8487224d02fe250849f007608a4075833f017e129600c8021045200ec38587030942127c406800728ea25dc31385eb0dce2d9a19fc0eb0942127c15380bf817e121490784e7242103ae250849f01d64a0c27f927e81d713b4273928c817f128424f95bd09ce492a01dc229093e00ec4b980bf0bc20a9c61380eb090a127c4b980bf0bc200ec19f8229054e03ac15287eb184e136c449929d0a761294457845725320b34565453b8e061c5459c885f11962cb434c8720894b136c252849f017e0cfc9459405162e15e445e8b2c89b7) (ReplayFast.packedGroup 6 0x3e4386821d0e2e086c78780a12aaa10141568879104e2302561cb4f15352a765a78a9b169e2bc400b801f00521c5c012869f0d7a317447b8e070cb6510a532ca6515392b063fd8a9a9467087458e8b13161a2b842548a331f992aee35f8a6a956f2aec5a78ab695772b0c55d9045158129ae34e8a6a95872d3c5614aaba5ea4832546c45310c929965328a8d15554bd698b8410951b2a74ab4820715194b5e22887d0a5ab081c9e54b2fa5aa2cbc46a8b28a5ab2364389870d0e0a1c5ca8f4a65aad2299254eca9d2ad22ca28d7c44f050945f623c91ae828311440a04e978e0a1c5c5c4ca0317322e22578d17d15e22ca2140c21d043624d41408e96a5a7244413088bea53f1c3c3eb4a25894a0b3451247e782221f9a33dc6970a1a19ea946c0af0a5a4122945cf771c12176c4f145418d8216742a082daa3ff1164acc51f18e6a1ccc45851ed83fe07f433e8f5ea3d312f4a9285350a5647862e38688a3b300540088186895f01242574fed9fda1522559d3a11565475e23c88c2a3a71634adf47918e8e1e42573c46515cd2bae2778aea944f13d4513427580be09d27a9d1c11ea543ee23c90fa871300541c445e58d32179224ac29b0929335e39a943e970310cc5c045338a66335a05fc739017d39e61348e7886ab51849e4422184420d5281fc479207d33562288cd4a1db1ccca9443fb87c60fea7e9c6c51fa53f5e2a8957e928f1b049d889471a8d3b8e3608d47118536f6360844d08de2df66de93c0800f52cc00381f896770d440b394348f93115c3e44b3581aa503257fc479086d05062058140925b11544964af38e1a1c1459d4a9b95362bfc4648b3495372bfc5974a7194663f247eb82f91f8d28a654d8a708503087410d893504d60a0477147fb96fa1fec597846f16fa1fec9ab8b2e8ff723545be87fb176a2ca23fdc7130e0a009434e86bd2056278c76787fb1452145430490ed116a2bcc4584b7d8e261c34382871711ae23645be869d0d7a40ac4f187fb238211d4514860910f1473e3d08b9aa1d30f441a295428f931f24aca4adf843a087c8744a9b9536053456f484588b2211470451cd86fe104a422c7050e2e40dc42251c98a9214528d7c6bd11892b0646b8ac0a31b209418d50ed80521c5c37184d1288543a623c90f694f30fd41ee8a7886b71f841ad4f6b87fa43b27b1c6bf04010506110821b02810e16135828323ed05061c2814128bd3d868748f6b231a3d841668f629b730c942454ae782b236e2569cad3064a2b9a82dc6a729152e0e31f905e95ff23348d74af191b223345c14aed891623649cb4ad78c2e199a2abc6ab0aad29d653a8af115fe0f9c53c4ac595ae2b14570833315d92b5e82d8ac7065a2b5a82dc325064e2cba5c4c8651c112d3e237905a959f2d3c56d8ad70f4a2b3a5a9c0ff0dc92d3e5a78b890f522d4a5a7c7ab0f4e2d3a8a8d15105a20b3c8b451519ef20b347c650f78fea0c621d6c78311f506ce1d681b3238a09bc781505b88964cea819d15104ee467a7c7c017003e028a752d1ad04ee455a74fd17724120b2c7c74e979de609bc8db41b3850209ac77841898312069c0d881b31d3d06260c48f0d034a3a920c4c1890346416a0cdc19b1d2e065c0d190329d2f066c752818f1d61066e0d381b103363a5a3fdc7130e1a230c3fd88bea1b34364a5b90f704de439a787c0a11e1d1fee23c87fa94531c4c01286db1451417e35b814f20bd2bce22b87d694eb29d41ea83d114f929d653a83db15e5470622c933aa35f235c5c451a38d7a3842561cac3119a2ada55dc8d9157543a68c690e9059644228c6c2d1059e436a8bec8d911962cd28bac3452a2d1e7e3db9175118a19f434288b7085e1e7a8bac42b086622dc340879ea2e72de49d2517190e6419a8a4c5710e4543ee3fa88c6a1db094c9cd4f1795d63c5a875c46d26ad37060ac83d710d6119498e4db98c62520264fc8a50d2a26725f8c6bf1d9d251e1608c9e88ef11dc07b81fc8a7b14f42c2cdc7072a23646d4453d91ee0e546d48db9113a37042c28bf1072a36a429e955318b5161634f83951b5240dc4a388cd1b961af49a38b9b1c123b3c66b873b0b09438639a8984a1bb51cc2494dbd9e12230a003c0ef000d2c26225869f01822c240f24389804600741c44d4790e621bc38d4b09ab823e5c9814ab385724d8418b933915660b9229ec2070a7a24bc4668dcb1612116482584791b7a351a29ec62b139e27bc29e8db9919a372a29ed02b268e3ddc7048b9b0ad602e429e811f108e1e84a418db8a1271af423788c2a10f12a429150678d8222fa830c6bf2872001c100505f840e1184a5481f2a09b19d42ff4dbd9fc636f2825c6bd0d3a230c78488c4a03f569c7f148f78d3e23da7d9c14f28e13eae4f889308deb00d4137805f0dea093a13ac2750de53e5e055804d000d3e0e1018f5f8856079a7a9c69d0d7e11640f280c11aee50e410080ab000d3c263b188b70f262962773c41921f9312e03d937880b7016c6254ee58a9245c40024ecf8d36162c37243778d660ddc36c4e7b850a21e26c3c0510a8613043a088b899af1e5416ec0af0a29001e00382dc99ab001cacb4389800e0e22667c0072b01309e00393fc981b001c9da4c07800e55c25ecc0072a012ef60038f52974b001c9f3417b800e05ea0afc00702bd2e1e003934a947f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ac24e8497109616ec4f88a5b0a122c545d188a115911426284856b18ad29ae284856b0d762c4a284ca69163229a42848a9f170e271ea5a8617298914265c3865b14d229fc32b8b1f0c56125c24d81d90d7219b459b869d138e2bcc34993470a1202e44e88524938f29a435c8b870cae2c7c31581d90cda2cdc32d8a7f161e1aec4e38a6b1661271e35c849909362d844e3930713b24f2c2b08b010fbe1eca5c5c51104352e265a3837515092e1e5348b89170e278c4648b36970f2e2435d93c3043e11bc3ef83990dce15ac46487fd0932126c5b18b6f16861dc43238b61170e271c5bc89d9156a1ae42b04b89872a29a445e8b3095b7127424c8ada96a31a6c4854a6996d629a45a888cd16a92d465b58a690d7a29ac46b8b50970f125c24c92b925021cdc5bed45b0ef92de60fc81611fa52dde2c5918496db03bc25f84fe96d71af47674b61892e12643b885750a0d2d7e26888b096af056499493bd0bfd2c76a3393790dfa004425e4a6991ae2d5c53489e316392d6e25e85e496af29a445e4af7a8ce16b457b4b2990d217f257bc7f1152129a657b851716ae2ca416ec69f0d7a264c5ad82dd0fe2209ca338b5f0bb2171c534952c96bf125c24c9289111e4a0a16ec69f0d7a2a44462842b08ea07940f394df05ba13525adc5db09a254b40f282fb28912ca65ab865d15ee18ac46b8a9316ee2d245948ab096af1a7c57b88d70a2e199481b8c9b163a116470488a119a52d4e4f789c895ef195c32d88d708fa125c64d8b1d12461a7422c8e0903ca207c8e685548a13125c24e8499139627c42de811f0246068c8d3850915ed16d62da85bc969f148c55185ba96931adc2e293bd2ad92d163b8850696734f44a6287632b721e4c9e887990e1e11eca5a94c50d7e1a744f18e0511624ccc30b85c90b4d2cbe23c8a2c965311ec7a98b1d919a2e2a58bc34b07fe05d256dcadb13f217fa589c69d0dc92c3622c8a2c95f729fc5cc8b1e93d71adc0ec849d093618cc64f89ea828f2db40a38afa93d727e42e2415b82b627aa336c6950cd92c2610f86b70b8a280449b956d092e127470488470b761a4c579d03116292bc642586950b752b8623a8a2c8cdb125c24e849b114a212c287c50f140d171624e8499029e17fa2e0c5c10cda171237ac39f0de9002e005903295bf1a9425f85ec95b7126c24e899c95b30f741f183d717ad22e634e88b88993286426480b695a704ac50c4acf8d7e2b1e0bd8200958b20a43c34ac38a6e3b62560cb170d112ade3ef946a802f11bc22686a7002d2a763a490310a3e2e6a257c0f706350a5e14b84ae802f005c5be4a9b802e36f253ec0171dc5251e00b8946800f005c0034a79802e3e5a53ac01722e5299600b8d4694b3005c7844a33802e4182516c017209528a600b8b089433005c56c40cf802e033a506c01719a9265e00b8cce9213005c9b84861802e2f62422c01717791fee00b8ba48fdf005ca70417b802e05ea0afc01702bd1f9e00b8b868fab005c5bc47c9802e502a38fc01716d51c6e00b8a2c8e2f005c3f74713802e2d8209fc017027d1c3600b8b5e8e0b005c5ab44f5802e2d2225fc0171689031600b80c487ef005c48443ad802e12fa18bc01714310a0600b8b38843f005c506421d802e296210dc0170e3500b600b802c80d301a4a664141932e22d2014d169238a09c4921402583c2078c215801f8cfa080200bca9d062e1c1438b8b89005209a47c78141062e1f240148017003e0fcc140401f862e05040148b4f04d2087c20c841708a60a1200bc21d043600a45a7831704d21c343828017043e007c0128ac714fa0fdc1408419082e114c606847115c20c8c1d641418e1a1c14014821b043a05048ca88fa82830c5c42283170f922d3c0148adf028223647e74317969e2a6c64d8af08303073445e403f807e1f9a014c0290e3e326c5618029805211ec8e0414195a62ca2014cab7169e087400f80290436050418b84f50d5647049a38f770ff611e423a8a6f173638240c08a65239a41e415582a91452208c07d8fc889eb0c5c10f821b125a1c4c3868705002e007c38f869f14de1f5427a858b097a2b3c9bb92172212489400184e315e648fa27ac7050e26087c10d892d0e3e1a7c53787d5062e1c3443080d3159e4424917877d0e0a005c91f84bd000613d490b486182821c7c34f8a6f0d7a1b843828713043e086c49687d5002e00a401293ad263e17648e484d4862f2adc43083170d561c7a18bc141156e218451983170e3e1fec4148b9a8e3f2d3c5784317969e299410f821b125a1c4c3868705043a005c00f82ad020203fc9a381e708560c5c562858d26ee12f43ed871f16b629d456388d315b529d610d8f609467050455b8b4f14662b04a85821f043624b45a787130e0a007c0128adf106a03e408480d30fb647047bb8e0908ea4732519c141156e2c345a78861165e0a9c5a7886114ca28cc5cd8af094672b7c00f8025104628cc06980f9021128ce10f821b125a1c4c382801f13d21f6c8e093471eee11d407d9369162629d453c855114652c4e10e90f31f9641ec17b8a28961b007c012810b153a2b7c07c4a9d969e2b02430c21f043624b45a7821d0d3e1af45378ac508f20c5c43082ad15e61b92430c6bd0d3e2d4a0a0cab71d2e1c1400f8717004a05044308a9d25fe4fd42158ac315be) (ReplayFast.packedGroup 6 0x47c56985bd150a27b2533c3ab037e051c2fe8a7b011e063424b849b16de2e249a38f770b8a02e45698a85139a299a542c6b703b2127424c849b13be26842f185fe94ef023c53b8b6f0e922b4253bc5fd14f6023c35b81d9092e127424c8a77268e3ddc2e2811f15a616f426485e32a7a27b253bc497093a2b7450780d11daa040cae28b0b01ba047caac8fab0b790eae0df81470bfa29ec04786b703b2125c1d58a8508aa03443a481e116de2cdc08f8137041629dc2644a8583b2125c5648add15a2082c7bb85c5023e395c2644a7b8d1a1a3c5a343ab828e06fc2fe808f0d6e0eac4e689ed142a29ec5aa8b37041627ac36c4a7b892e127424d93471eee02e408f85bd168e299e8e78528875717f404786b703b2125c24e84990936277c4d085ff0756299c58a8b550416171472b43ab892e4d1c59b820b1cae390c1d58e4f1db20b4472f4a67892e032c5338f77166e082c53bc4bb1cad299e05c811f15a6178c2e289eb05ba2dba4f5c56f16c5178e24b84990bc517f604786b703b2049c24b849d0932126c5c28b6916964d1c7bb85c50d262b4c08f85bd13da277c4d085ff0bc7395c73781ed00f63912047c6b703b2049c24b849d093622940479321133e1d1c34580b91342273444a85b511a62b542118b4a8b6b125c24d8ac908462c52047c8a9114a1adc0ec849d09360f0c71085fd13422b6c4f6815914d6112c0478b028787049c5b485b515f106fe0a381270d524b345dc80d32642079c9a384ff01b210b4215812b132206fc5568b850bc62da457c81d90b6906fe0df88cf078526460f3842b113a07f47c1816b13d6057a44ec0f3113924ae59e81b7113b03bc01643c3800e2ad20dfc6af023e17c424b849903b217f45b78b370992082c72b8e5b1cba22740df81cb07862c2a2fec1d911a617f2467c8d3153d227624e849916ad17f658f85b515e9178e09386b516b916d64528497093a126c34a88510a1d15a646c88d51661132624b849d09361a342da448f82be52d20a3c147024e2a3c247868f150a1a4454b8127151e1c8446a8a92891f049c547848f11962a5a247c127151e126424e848f10d25574500899113f227bc24b9553173638245338847107616ec5448fdf14ee23546e08a9314f621d4386448f891e2a5c0938a8f0d5e127424c955314ce1324237847514fe29ec1058b5689932e6c3d084590d56125c24c849b11821f7c54384c90ac2276c4e781e70a46034c54244c9824e2a3c2bb856f15265014542448f824e2a3c469839514fd07ce0db84730d4a07f410181770d0a28642648a68836f03cc4674147828e053c2fe839511b2052ca5a8a9e828f0e5424785fd03e6126424e86af0bfe27f44778569092e2a8c7bb81471c122c7c44e85e3223d051e24c849d0d5e17fc500892b1eee047c0db8d771c12116424b88db07ce12140a38721284a43fa551c8d90d5e126454f8b37114a1a4456d8b791cb115a61068a9f267e15a2211c7ab0a5107ce24c849d0d5e17fc500892b126e07645a4820903e6108c56d868b0d1e1a4410481f308b608245799043023e06dc1e795268bfb049c2fe8aad16920e545954a69897e54b250bc7f52a2527ae34284c8938303cc5b645c588b21aac6c3855700aa2704260873d23fd007e236801f2085123e2478127092e126c2e28a17155a1abc106868d153e2ee455089eb14d2149429180b9268e2ad43d58af094d3049c556856f154927ae24b849d093227344e889df13e227aa50bc5c52a6652d40a58499093a5314434860313fa23bc9e887df0bfa15a60fc80dd0932126c357820d0ad22c624f5c5ff031e16f22e2c48f0b8a27ac50b8127155a234c1ca8a9e942f232c2fed3d10fbe53144348127093a126424d8b5d0d6a17f44fe88ef01d215a2503c8cd165527ae55a8127170a54cc4c9c8d9166d19b612383a68b8b142434686af092e12747049553108e16ec4f78a170db22a942bb856f15621c845504509824e554c556448f824e127424d81d916921adc0a785c513d627e450088ed13de24dc24781f30846281c346869316562ee45a5448f824e125c1048b851eee047c70488470b810b7624b849d09362a8a093c12714d22c645348993153e19b459b902b0ad60b742848b23161e18bc58080e515c611e48be82650fbe21a42474b018a1229a45918993153e1adc3368b37205615ac16e8b0f0c5e127424c849b0ac615fc4ee8b0111da2ca496f499394d219b459b902b0ad60b742848b23161e18bc24c849b296a07e40a580dd05162c62336ca69132629fc16e85a9093222a433681d9153e40dc5bc8af510a2218c73a466d85ba1a544528a690a122c8c587862f0cda2a7ca5a814b16262b6a336c2dd0a1229a45918b0f0c5e1adc3364b098cca278a579caf3166d264e58482dd0a1229a45918b0f0c5e125c24e849913262a7c23d94b51ea6052c59b86950b7a27b44ef85ff16271ad458c4b098d3e0b74534811f0246469c57a499385ba14245348b23161e18bc35b89eb0b8a2cdc4fc89ef16110b7653481270a122c7c9458b3711ee23245988c5d05b9123e24e849909361ad42b08a3b0bf9049e2848127091e199447b412791ee1a7c4c986db0d3e410c09393c3251a1352578c58715312a8e3498525154616f2284c3950a1129ae24b849d15e114265348b870cae2c7c5358b370d2a)) (q (ReplayFast.packedGroup 6 0x2a4e3cc8a8b81661452544ca8b15b22a22547c8df11892a2e56c83f507d22f52544cbe507de35b2543d4471b0a212c6be47bb88f61eec3e28a7c950b2a1416d42ed8cfe0bb2542c91927e91fae1a583cc844f089c51387eb24fd29fe5a080b694f71a0405b4a77804616941474a6b802605242ab416982e605a2130c91104c22c420b4c1690059299e46588d51925085617282e90e66085208ac8cb180102f608a80bd23fe1c0494f4a4f8faa14ba510c01d00220522504c36f295e306a503ce090b9e2e6a3cfc79f12a927ae3f0944493c327ac46d89e093d723546fd49e191b237ea4d0c7e12291264e2388c2493230efc42194dc925727dc41648e98cba577a472c4a90a4902663bd80991f69035e22a80d691c71e943d38d1c91a70474016401f803e2882467c01f11c91f2600f8a088df7007c37d479f803e23a2365c01f11c51a4615288348cdf0d6473093ac87470d141d1466b8cce567a320d3911cf5184e1b78663220917f646588d51c7d178e0a683768b8711ec2268a4f21ca02c4a7494c4815711cc56780ab28710bc6497893111fe262c17845438d72150a2dec457145916d6969824707b215a619491b68a871f840728fe326e645222a0d41327950f2620c83c88a472864aa844978ed2125a284c6c10b3a1a8c45888b710ae10ac53e8e05118913263a084b8893b1cd441a449b8d460a044584497a6be137403d8420883f11d443888c68787168c1a74309918a10ac3e486890f2a22da16ec7ed0f3d051e43b90fa824f1f842338308803f051c093801f05ba2da43238b3e85bb049c0a382dd06ea2cac1e188cd17090f0e5cc82dd828e049c00f8a8f0ca62cfa04fc45501a207a204cc09f062202640164147803e232c20f84c905ba051c29d83c3092e190c5ac44978d621aac54d801f083e076424b81eb003e082c1048afb0c82000a24bd3471736150c3d08e09108e02e47bb811f092e127424d8e570d961b444d08d15223a27b47ee8b47092e127434685c289b328649a344c98c862dba20fc01f1196132420f8b990c6e2dea20fc4c90c9a0b6c9fa874102762d0c2ab841f1a2513263288a970c6e148c54541478ca2051a003c47b000d0f0e3218aa685bb18dc16e408fa5fe26b4216842b0196030c047436b89fe034c35480d90256264216ec64316c906fe09c86d3133e28640b9809503a105d6361859d0d4a07fc7c184d90e25051e3218a88804b1b0c44e81ff06d63e0a00fc01f024e06fc16e8b8516e6142409386ab15362cac26483c3040e4d1c7bb8a8f023e034c0688b9926422b545b4802515f2051c42789f511e243a4aa1836d160a0d0c55e840502e90f0e09386ab15362cac1e188d716fd132609383cf07ba0fa41fa8b0515f2521c54743c3824e1aac54d8b2b0d82116424b849d280a1c2c24c8e11004a2b54704892316d22ba421e8847160a0c942dd83dd13ea26ac57642dd85ba06fc46c83c30992148e3528a9b093215a21e1c8d9037e0f0c264c395166d0f0e16e86c111b2125c24e86ab1c122a6caa988470ad22c7c54f8e110d1a16ec57183c313da4c1c7f18b1889332e6c70487b70502108e3f89170883f150409d855687870b741e182092aa62a7a1e1cf77023e4d1c22c8497093a126c53f8afb0a764bfc09585bd153e27b40ec86b3134240c450c85c502e6178c724436b81861c4a16ec01f072a236459141bf9196049c1ca8a06837b16940bc81311855051e0938497093a047c09d85bd16d1007e0df8147024e007c1ba8b9926ce4bfc4d6842d0856032c061808f037a0b745aa868f17090b7609386910d2e2d2a0dec0b9024e125c24e849b037a2e145a58aad15aa22940ec86b70f5626844e68528837b02e424e849b0d5e06f40ec8993114a234c4d089cd0b6905c60b38171143106f61b58ab4811f4fdc44e815f03f9007e0a381bf011e007c0128509037a554c55341bd9eee4d1c08f80b9092e12742de89f313a6554c55089e1154900960938a7b16d21a4c5a5401f824e007c345866b0cde388499083c31709007e00f8137025606f40128ab4837b007c0958137023e125c24e849b083e16f44f989f513a623c40de80b901a20b74550842315310b7606880c30172049c44e815f0c260dac2da82dd169506f609c812b026e047c09388cb155a2be4495842710a22c140de90e928622caa213c89d23d9107e5538025913a07e200fc127004a2da45b78aa7003e57144698b1e803f032c061801f06d500960938025170a2d2c556841f0196030c16e801f1655107e0938497093a267c0f08af908aa214456a83ab8b764fc45d142dd824e125c24d80b90196030c068815f15aa11dc3d58ae90a524924022402585ba0eac55a8b55004a032c061848e804b126424d81e303c2009433e842b0296080c06e8b630ade0a2a1d5c6af093a12641b5899f075627e42ff814b004a233a1d5c497093a27bc2dd885111a62bd21b5c0cb0186123c46742dd892e126cae280b90196030c068801f156a2a6455087ab0a5227444f88a6a803f057c00f408f828e06fc24b849d0932076435b808f0bfa29ec1d58a7714ce2a145aa82dd2b8a02e41b585ff13f2273c4f08b6286d7056476a8b0a85bb125c24e849b023e04e42de84c915fa27cc4fa841f084e274c47889eb109e0b7429182d106d52a162fe8a7b092e12749a38f770b8a) (q (ReplayFast.packedGroup 6 0x3544381c56f0e051c7e4658dfc8cf30b743fa8e11149e19f43e091f110590b4e19182d283e719e42ff417b836e07cc077871f14d212fc21680cb143205ec48049c588aa03444e2814303c2177c098867d113a2dba5dec14f08ce15bc1bb43a787b60e9a5d8c2dd149e1f0445b4b8788aa03445c344afa9be56aa07bc6c521f61fd407b84af078210825d2d37b08412e260588b7e970f52d40fc91d9075a078227ac02b05ba53149e8876309e92e1623c93250572113c2f0890f01e203148488c0c96ff537c9a94b41857a1f52577c7630c812716068845521e207840db813116824cda12cc0d107fa08c499a8aef05761fec04b82591389283633e8a0c96f7538c5ac4b7390d2186a5b7c1ff2356040a5b6d18d173511de07b94bf08ed2d5e15f842f0d4a07a45ab80f5097d29ee46c8a7a8a131a8c799850888d71ea470141f588d61b0c48a81f496cb23645cb4b6189524a625aac14516c22d5a433c0f516a911ae433846b16ca2da646a88d917fd2ca622c84790d824ec418e831b198221bc439843505820954594821a96cb25c40fa47f3a95653c212bc7f304ad260e61c87ab19251c6e238941688d707d4363846b0d8211e455a946b118622cc3fb87f90af90bae4d2898284bb11c422a82b901a24ce417593a10e361c5c12e4b63828a2d860998b5d81e203d40164b298ff613d45944ab388e2115415c80d115652d663558b9b0a3e15da5abc4710636330412d84be96ab096c18d4acb91b231a2433cab503e91e3656583eb10cd193e15c878c85cb0344172464584121acc322446b83ea11ac55a85b714cd11ae0fa8ab50c9e11aa5a5ca15260e4f2c29e464f8b6e07d2235c20908d61b0449188c310d232cc32741f5872a07d25a4c20914cd2d1e4268250860f118c12383068acb0c9c15a84670a1a1f842b24b4391aa2f4257dc8cb11aa38a2327c6b31196235457d8dca893f1acc24f46458c8a1c622bcc5790c9d1e3622580d1125a1e34ae247c587be19b211cc7c504712bce5798514965b1e943d48c3a962b1e943d48d0095e71e7421b464d8ca219343218c0481d328544ec80e903592b765a08af295b7236456e4523802a148a33dc8a50cf51c8e0209546835b15bc3914189831206b2562c733158922ce564936e8fdf0ae40ce461b88e23daa172cbb1057211ac22482e485ff0f4417f45e385de39e20ddc1bb165915f622c87ee869f0b74229857709ea19fc45987c10e1a29941a741f591b207d22bbc45309ea22d20fac1f5063f0c7c6ed85731b990c7e2bc831e840b08146f1856f1bd908162bb857d1bb507d646c81f5040a186c6a58bc3187a1a3c4918d3f08ca178a0fac8d903e90f8e4658daa83eb07d41028ae915e2186c56d41f592460f8c233861b040a07d45a18a7b1b3e19440a68b1506ed2d0e1f1861b040a2b6e56d81f48bc719442f14adb8ca21a3c49184670d660ddc36c814d142a4c1c56d43e3840a317c30d81f512463144231868f0ca223541f18c6905ba38245cd870b0e7630cc5718a65056a2a5c42a90670db2311c2098825142a0d142208e6b1cda18a20fac11517ea2e5c36086b30d1e23545ff82dd17ee3f8c072850d260e07d450a887310de1b64386849b2ac12c7e068934c962b1264ac64adb98a23f8c6d04a978d621acc630468d8d1e1a34607420591b2009456e802515e2009458f861b2aea232c35886510db228544ec82051b560f8c0de8adb162a2a5a56dc1bd08262b6a54dc8cb1a211ece7c8852124a9081636187b3040a1f7c54d4b3f919637da59bc2bd14f92cc646a8d549657114c42c88b2965308d41c64b2388a613d44594b1faaa6045258cc71304012c56361859d02ea36240798b1381fa29a230dc8d90c3505d635286c302ea032c7c141bd8d8606f458980cb0186227438981fe96271b0c0de8143084e1c4c44e8202962326944b64a9b81ba1c8a30dc9230c3526862ce94f08c372684588820915d21b0c23d93d1298a07e4a5a94611526185c07781790c361c4c3448a190d4a55840a18a8710c62a6a0a1c45102860782588c9a104120094355934717363824360873b0a664f645718b0f91aa31a24d0cbc3022a1b045fb86b117ea554c5cb86ab268e2e6c70480e501721e8439d853327b2282c57189cd17fe27644d040258d862e6c35593471aee14cc56080249617082462f4a7b91aa378a101c203086629ec7c1404f8486014c0278556960b1feca534b03a4de4b92580c8cb1c611c8e358872295ff1dec10d46e991aa232c61042e788921ba41734afd919623546b54afb8a82366a172c29105c92be639994fc95eb19f4a4e45e78d821eca189c04b008e179a176c31305d92a861578aa10551002e0059161237e09c491b41ada0723a6475e81ad1d8526ce37e89b285d70bac39f82e495e700b406280b695e3232c6f24ae9919631aa571c2dd14ca086c3f8906695bb232c6f74adb90c62a1c88c4ad99196355a56ac8cb1b092b465f3952e8c9f193c1bb4acf8a1a03940fa4ac991b223544658e02957b368c6cf84a91b392ad63608e10956319fc97d4aad94ca419a553c7132969265e3538996954b1ac4286856f0ac51f9e3f38946828f1b040a34aa38b020ba2550c7390ef92a7e15c8afe95372a24209926c9533104c54491128e630bac174805316811bd63aa87310de92a5e54484132221) (ReplayFast.packedGroup 6 0x290623a8adc92130b7424d82810f82290438646c985d63f8a351c2dd0d464e3c484442383f211eca6293d126b62bba1a7c423069d1ac616e86c928a621d43584adda68e2e6450184591736382416f93a10f822192365c2b90d961e42213c74916dd0d6e1ad8e2511ae37820b5c0d1113a109c0b58adc8d97115406b80d103c21b2c5d8c12b16b92e9e0b881ce9713359c6988d9708be371a1adc8b3161e2e243a4835a8cdb21ac1f08159291a4d3c33645e79b8237e21adc8b31bfe34341ad85e71b4e1ea49a38f771732280c05c811f1be636041e28693109e11041a283691302274c4458dea8bcf37fc68687a91bd61e0463386b90ae214349a38f771732280c05c8171023e2b4c6f98d81012a03d412d80830d26130c44589cd13a227644f88561067e1f7c2f38df886b734346a982b51bfe0c9c5d38da708c62ec4633853b03f237e406e835b1bd52ec66868dff0acb15946a94ba79a1a37fc6a993ed18ce15962b28dea92e72e9c2448972974f442424392088713267c1c4959b2946030c5d2c09500592e26a03874916de2c3a5b8c6c508f65162365c0a1020504f636590d6825b04b409e802c96df1aac9908b99140d0fce19483f30915142632c859d0a112d2e57384a11c6a3f7c6cb4a418faa29025a4c3f3196d2c3e1ca844d961e326c2264b2b8d6a41da590c8c918010d6e35a850d0ae20d6a472c6930a1a15b44724b05918a230c076876311be2c1443c4b198c120c22582c6091c0911361ca844c8e971ad4286856d0e9511362268c1f119a2ff250dc0b90a5111363a4844c88ff1b0c58c444daaa62ff42268489090e11fc5df8a1b268e3ddc05c8b9b0f6e1f043d08e09173a2ff41878c1317de47345828bcf156a20fc0c2909e960b0114072895b260e259caac944518362ab63ef8aac95e326d407a831a9437286c60e8bb5277515962b886b90ac92bb69f48ba287b32bb41ec938095db2e9c1f28bd48cf724dc33d40e9993e03a2533c7ed0fa927165789466936b11448d38131092328640f3444d8922326c226470b9cca117a248c395092119e60de89c488bf117c1e8834516420812248c44d17fa26d438593990e162e7433c8bef156a124460d46798cf21c2e5fe89b52aa62ff45ce8a67177e1c2c4da4a6797fa26d45e78bfd064a10f418793dd15da269c9838fe3182511365339553089912462508ae717c23f7c60c444d960a2e745338b0f089a304460e8c130a8612445e74b0f960a286a585cb0b10165472585d10b103644f2582ca6711421af434e845917363824570851f0e761f5c3c98a910612537c30489e2960311645974afba6ee0e3cab74af1989629aa55ed5a3157e3c5a535c76529220c6a533c39514ce23344648bfe94cf308446b8c00877b0ef45ba49f991aa357a421c63901762bea31cc0bb03ea1b1c1ca89f92aa60c3c0c289fb0c72210c5338a6d20f9299e05d89f9061e554c0fa839513f6210c527c18517a10c3e5cd87c10e161aac16e845908ea1b245d8830e93f30e544fc4a3d91b2317a4fdc8d91bbd27e605d86ef91b22bc2015c02b29890c1e377830685872e24161486186aa2a4c5bf8514908705440a78c54828752d40db81f902ee28640a1889c8e37083458546c985ba15dc2fec6fd0bf91ac643887d50e1a2caa2fec7f114e9116e232886b25510eee1f3843b091502ee46c80ba8643527c82f42eba612081621e845f1b7102ee0f89553040a02ec5644205aa6607c605d839503e2082458741f181760e5458780bb05d60e545cd8e090e7611640fa85fd0fae1e5c3c988d51bf608140a786390d661a3c36c8377142a2d2c22d8467260e4e9421b8d5503e20eec19045fd8e920baa293caaf28590bae05d86c711662d2453388d505d615bc58042eb83ea17f40a786390d1e0ddc233897115f903a64fc8600817702ecaa980bb2a66531443493d10fbe1b140fa80e90d921b540fc94b501ba2a4c0a58adb0e3e06b44ee88ed197a18042c986890d4a2cfa074c0bb2a664f443ef868f0ca22b6c358856f01d21b62015c87927a21fb49cc94c508f620ec421802b086e0b0c9ad8ba4817707d4363839505d6114429386390e360b743558b9b1c123f7c53685770f8202ec3f88a75030a2dbc7258e4d216a27ec104886093f71abc3478c6118c63144435850d0b2a27ec65e4861957a1a3c23283770ade2b9c6f3471b872a1c6c1048ae88e3707d41758527072a21843fa852f0c721abc228868f15d22b6c0a7856f0db20ddc50a8465260e0f8c0f8871b06962dc406e82bf147a291c582486183ea293c29345798ff607a2293c3950af10bae1ca868f03ea218453582090dae311c62883d5068a2ba41ca870b173638247bb934718661e844238c61023e02e4220850d06d20bac2934a6b83ea0e542bc8861072a2dbc0c2839517a1293e1ca8a4e90c30e54535820910c219e4574486188ea2184104839515d129ae1ca85790c721abc34786c714d61fd4297867910d22b6c574856f029e1b6450a930713be07c430280dd0abe0c6c1e08667219129ae23a8a4f10c31c2c16e845917361f04187ca750fe20c3c430870d2742249453582c2949f18e43478ad915b62ef457445798d1e3194104857918ca082438f86790ca2293a2bccda5029a11942bc8dd297a32a24209907a96df05440a78c50949f2a5c3478c651bd2)))) (q (q (ReplayFast.packedGroup 6 0x2c3c211c45305ba4e6429d842284af095c0228da718ce009c22980bd069e3f7c6fc8df315de03746f580e51aa6113629787f512c61dac18d4321839e02847074257804e280c022844d06421aac0138453017a126c10389b5268e310407a80b912c6095c556449b8d56009c05e849b1c12216442a8717207e2bc224dcc411a8a0d3c7ef8d6515ce358a190d3dd004e02f47ef8e0910b221545718a6d107e0614190820728e650ac6434321a74608144d3930713be0c8462c8c81190e323435a886b2655011605e86b1004f2ed40228027031a40c4686895b1a3d117e28486c5298a4f440fc87f115261a8a022c0451732009a1f9c7c705ba501424d842b0fe223043ae882a85d729ac9bb42d581e23302097c351025e2402140c6a70f8e1634a02842b14fa08868f88834843b152c2a48317118501161ca8027206202f40228d811b1626943e040458442009c0c69031043a0a041a28441017a0f149a380c301723ddc08f86ab05ba554c7048b9b0a2a211c5d687a106d21c344bd8981107a261c4b08b0705aa256c0228d5c85ab179c4c84221804e02f4027821d078a4d1c05c90310b8a063416a841104422b741128dd51be63784254916c8503369c4ad8db6843b009c10e80bc8443331c4ad8cda843b257c5204027976a009c10e955304422efc68680bd186e081c42b421d804e088405e955319fe33dc5df8d0d186e076410384a108be12649b28d250c961c62013d55308b2009c3e8844d1eee088420993dd009e02f410e82eb050215c41038da7198e0534112908526d2044ca2e807d12690a0622c934708260a02175cd81040e3132140c963135203ec12b421d88b2009c3e8844d0442104c9ee804f043a15c410385cf1b0108769a380c31aee3ddc110841327ba013c22c86ab017a0b747048b9b043a0a0425f8779012e0baa10ec2dd175a50b4a4d821d1046419c6048669107e42b2013c221017a554c42b87b70442104c9ee804f08b202f41f988530ae2076401385cf9aa6331c19195b48ae315c46334027804e1dcc2e7870b197d0fce3db82211b0232dc69c8c4d272e10f41f989a7260e3f8c6c647b7844202f4aa987b710af2ad441f8a4e90a7501458747b7817a088420989091c122e6c42b88530f6e086c3bc82eb19b22eac4198101268d24261108c090cd22a62445c2dd0bfa24223b9c32f064a32aa2e7cd39004e32aa2b8cc2f004e3132110c30f017b02f41108bb51bfd1596a268fe1020502f65da80bc87f7028498d435b8c76133205ec35b2aa6088468684590fa237843d4934701721aac2e78565017a15444da8df301ea1a4c1fd8deb0ae2222c4e78a43132e331c1988773156e20824cbcacd16510fee5fe8df30c96319c6d3814d1bf20614331886b219a431c9c794df0fad02f62e7822117fa11643e8856508f2369c9a380c31eee1aac6338d0d132e02f4a71843705660fec6fc86c10a2a29dc4d08b0687f711940ec86b707f515961108d0d08b21f446f0856518cd0fee220834507f518062ce8b068b9f088463384590fa2180423a85cf06962dea2e7c22108b21f4463385cf0c0311643e88de10aca34321fdc86b02a218fc1fd8989131e23fc4ff86770c010d6e0c6903106b5296631f8a08932f0e546c04991872a319a2e7c92308ea11645668b9b1c1256ac28f873b0b9e214c5ba8b8113220c62110c8d7044240c4712494788a652b222fc47d08264f7422f8d928fcf114c52c88b716ce4e6a3e6c0ed083d0f0e4a387bd0f9a1f9c53288550785251e353959d2686265c42c87f9128d2db635b86b91c552d261f48b4896970fd45c14a3f8f9a265a503c57b210d0c8693d8b8885d7104c02782b08443088446b9553191d088623e851706b6063417593dd0442081c46b8d311b8e365c71686b925aa4c1c4d38b4b040a38ec6b3946b0fee2d62175c22108c211f428b835b040e248c46b8d971c76114c7ef8e351f6621a41428b590f364e92110c32106ae11f428b835b040e0bac23c88d70a7a2d2c22c8b9b1c12281c71d851f0e76214ca358221147d0bae1f3835711ae081c6988d6705d62db25c4cdc327c238aa5b6c20703b214f4a918b8888bf35946e18d2b030a20fc723845e864311f428b835b07ce248c46b8e3b0c7e0c82027c4590d562eec0274aefa91a4ef4aac4add865e0d5c013944d1efd256e587835b134a256a556c45327322ad43fa852f12c630bc6468fdf0eba1dac1978c8710660c6c31880fd0cbe3e1a4d4c52f12c61d74a6d49a594062e6422c8e09175a258e16e852f1c2219f410e42d58d5611640f2934715a603d416a825516d9257e355845903ca4d1c569809501ea096c5b6810a92b70d6c3e08b0e85af43a415a8325130225848e782d6825b03bc050812d039d1f0652087c119de10f46a286ab1732280c22c81e51c124d1c6b195411a72047c6b0884701720d141b4898113a623946ac47c194821f044ad8cfe8a130b74284495b8d562e64501845903ca38249a38d2519ee047c6918847017210ec1a283d106d226044e988e51a2d1f0652087c08a1314245718a7d14ca214c8a947c1864a10f49cb82dd0d56554c5cc8a0308b22e6c0f28e09268e1e843e0811f108e02e41e2804512b6257c4b1895d260e259c4bf89a51352122c56e8c4d1ae636340729559288a2ab46c94adda1d236fc6dd88e50005) (q (ReplayFast.packedGroup 6 0x61483e814f029a3712063c0c70ca21ba2063cfdf07860dba05bc2bf01e2144c06380b684df1dac313424b80be09bc9ba824a8b3f1bf437f8a3e8a8b1a84ad78e1f0b3e151212ac09704aa020a2cfc59f0e092156ad18abd157e2bac798481d9026328a3f3c8130506328a3bfc2c106391c26a0d86fb8df6200c40492e08df74ba440992e28db30d5c3c081e880ff01fc096420d82e600ac00b820d03d11ac63fd81e08cf719ec3c7466b82b2560a106c5190419155e425938f130a432a106c557041608342a88bf916d2232c60086b117ca2fdc2f1c0e515dd155e106851916c9083628c820d04124b5c05d8c5e83d3146446c81e90aae05cc00b8b9708b7232c6008fdf0d622fe45738be483d3155c0b9802b002e23642a8863901b6116c31c88cb0d5253cc2338df71f6621a42288ae7110e0f8c1d08285274a047c49281e888b7116c31c45579592114c0b980170d56170c7048b9b10b221542f18475050a0b7c3cb855714ea0dfc3f345e38be21b1c7ef866306de061483e814f0bc5190605d8a7a8bc7056429e88db17c9170e46a8aca86431b4c09c899f0186032c50c8169012a073a0f8c09b174905ce28c88d9064205cc96b801703e2232c5018dfc83e307c45fd432182e64b5c4fd417391b2170c96b81f5064200ac00b927d0bc607d432086d30272280c3a3899f153602e450c8003162e02540b983e3039e102c56d846701ca232c6fb8ccb11ca2c4422f4641ab1a178c1a78adb0d6615bc7f19307142a558c36c45e3869e1bba2e1c321002e0d3c211445f856a0c8c63b445ba9e6108e46c8ae8836f16340db432193c21b1c4598a0325ae07d211ec62d02b20dda015c02b047a00ac46c8bb51a6d03361a584510272267c0b883208057232c01588950056005c06684230416280c6ab442394063112066c0cd002e116c21180b11fbe23646a88d4f15ce1ac469f445b819a0d3c058442391b230f20afc15908b500ae1ca802b11b234da015c3950056033646c8b30805700aca7980b191b22b62015c8d90b85005e46c80b1002e00ac22f8d368057523c01581f9296a2dc4077816502be026c066402b96e2108c56c40178bc600ac0588b43002e02ec4fc40178d8a005c57e45e3805602c446c86c71a6e234c2e1cbc30176352a015c0b10056207422fd0eb047b232c69e402b8162236469b802b15b1088619389ea816302c45b8822081630884a5a81f901de057c04d93ed143e14ec05888d90bc6117c2c385c3298a0e749c7823d12ee232c67d8eed1971117ea5a81f9029603749f6853b1afe35b46bd8d7910d62b5422f93d11afa1f7c65e8a3b0359178ea5a81f901de057c04d81650d8a11eca3080cf8b1a033c08642f38e1253ea110c39504410a46362847b0d4219ac1aa42218162236414888d9016208845eb80bb1af1088605888d904422b52099c58d05e504160bd89c1026607f4a17810489eb247c37d429191aa360a08cc4c5255902c646c847b02324cf4058412d892e525c9a940b1a96a07e4077815f013611ec0b289650162113c0668640816302c427a8b70816311ec0968a1f296a07e4077815f0d8a026c05889650466178ca008291069a1dfc4658cca8eff287c9e640b183f21b1423d935b01624bf49a945e3a96a07e4077815f0466037454d83e31196332c19185e28ec71b1423d877f0ec64d4a08cc67910e6554c0fc80ef08f61b14a30811890e720740fa88730d8e234a439c47b0d8a5184a5a8179019e07e4077847f0b1a5314439886f0e0a1524025810c91a7251c4594763a8b654aa320c47b27a2531446f8763057a19021a6c63706990fce31686351ba10bce06984ff000e011c086416b927a177c06b812b0d0205aa110d4c50d4e163482d83f30f8e20ec1108864836f03543e5958b166905b60768a9328850336362847b28c2031417980cc8233050c3fd86c508f65184a5a91d9184e07e422885512aca04649f5412d88e60d2c59e83ff02da46d40db812c89eb13d42114825864a0cb469a42f3821a20949e8411da642267c06580c3023907be0ec814d05e207bc17b82f319510b0e2c680d50f963fb459a411982320b0c21b47b788c21eda2a7c34508c654d42a741098b1a034c084471790ea21c438287168f1f119c3c74857935a04ec5d348538b1a034c601435388e21fd41a98b81063111de2178476908b1fd4ad5847909265394217890f1ade0c6237bc9ad25fe032c0b8842f025e1bda41ec09b038e234a415ccd7287e1cec416448b840e122a411c005120e3b923e0c159298655623dbc207123505d64e081748e3311cc56347178a924e7c2598b8a85130a2476f91ad04fa455a385c0150022062a351cf11222e068c82e42898d4609c41448ef08d4747dc1378f488bcf01dc9ca919c833f40ec817819f1d31173e02a84bc8b8b3d140d892e08ae3004c8c9454b8dfa519a11bd4e71ba903360668236893710cc59b421b8ec6086a214c18d14b104760af867f0cfa08040ff843101e62274422811c817b05a421440458cfa3842013c749017a009c2299405004e43740228d0d0936009c05e818d0d620d3c0158fdf19fe34ac61b8d25040e2b9a24dc0451a3e009c587889512b63432022cbb50089095e16f935b021100ae358802a808b126c0c6802704ae02f4022802b88a64f441a787f10055126e12b8027017a) (ReplayFast.packedGroup 6 0x1b3c36a89ef2a6a19dc2dd84a907e502a636a80210e3e377c6f4801f8a1a0b741ab844d2aa62e6435584591c122e6c2ef93471eee35446328df1108e2eb43d08d0b017202b408f8ad301ca0ad438684411416016441b8141139a274423a89d9015225fc4f88da5154a06b460a81210b821d3c3f1801e817707d405d423d888218da05dcbfb0176377a0fec39d108901ee9bc80a500f607f2106c8d915a9082e24b94c4823353549bc80c780f6040a010c395023240c406380210f71031e0108119009f1d2437b4021872a046435580210e42031caa9804f11163f7c5cc871b16ca23645eb876b1785013e08c95530e42031c357804f061e083438d82d306de0b5c105823d05be2f7c5ee831117b508f630a86e9178208f45e542df8416554c18787210e36382442382df293e170a16fc6af17d22fac1888bec85af1c6c2f886150d8e2f0c2b38aa917ca15bc072834c85a704643909553009e1c6c063820d061e1aac0108e09108e2e4c5cb8b8f17222e5421d93471eee02e408f82d6809f0464390955317361aac01087a11c121cec42384591152031c50193471eee02e416f811f05a621940a0847511b2013a188c62d0755013e2f8804f062235f46b6802b0bc635ea188c5f12af20db41888d4e809f013c68243119a120c446d145c3a1d253e499442d382323ddc08f80c717364d1c16f80b91406554c35587210f42382439d884708b2219451e814108ea23642f88c85188e0db463141198232170c169463790a21eac56845c397722b222bfc8a510a21db21d5c20b063d0dde42883aa82330b4c09983950846163406385f10d8e0ddc10681150cce229c0a787910bfa2b6ca33811907e7236449d43778be21b1c9668c6f0cbe18dc431837711b22a1a1bbd1390dae4b621a6c6af08ca0564aac83771262000c47684c5209a15fa169c3950dde0b4c05d811485a72364169431f8d1e1c0a169c39507e6108c2f8834d0dde1a3c06380b1063e2b6c072850d11963764262857f154a0f8c4ed80cd12ba27bc56a833f1bee4d9c97f89ad025e2a6c21c80b91432025442b840505a6332a1f9d4b5298a4f4404781f9029621a43ef8adb01ba0fca2b7c6d70ade170c5fa43f3863e0fca2b3cbf70176376a1f9c6af07e627f447781ad0ace13146e643f387e61abc3028cbd098a3742063c0c720621b2c22689710f7329ec05d8b688f230614544841321591b2e22686cb0def40c45b7444d88b214bc3fa844d12c61d7441980fd268d031e46c897115921e044b886af0a5e1fd470888690cfa1a1437b8423022a082438d80c701a6163456a85471062150439e87b914ea0f8a38dc0bb0e36170a37bce110d0a19f43fa89710f221bdc56d479181a6163496680d90a8e268c41846f79c2219f4990852f0fea20ac34184790f0217c43c8813b135a1bdc2f680cb271e12f23c8c82b12e217c43639579150e17c44e2865f257e44e426280028d232e6450184d98e761aac43293d90a2a006c01184d8820b1f4421584ff01a60412161c0d30b1a0424037810c81ab163406a87cb166a0b0c348810c8ed72edc1888be48dd32f1c2b78bc88db351ac3fb8a7c8c87190c6be46a78822075a09ec0a7027918d61ce935908661e4208cc6350231092e01a824a8d1b11943e046518d26281a0cfc19b033d0d6e35a835a89171184245464fa73222ca326c16b170d190635c901e84ab03d412a445f88c6117a172c2e50c9d18e63268c08819b1d1c06646158d1a2c3a309c6b316d917f638385fc8b87063431c40c7831a031a106c357041905ce1ab81728177145c05d42f188c60bc2184c309117d16fe2628b448b6f07b4852459f8b3e559c1678f748b3f468451892388b2f077c7f081d68243213c2cb8121175d12d609d952d01962a121b6c68f0b2a16fc4f689f3130e274c5058c611b82368219fc84f2a6d013e62f8d791bca377c0278b991eee4d1cac68ddd023e2b4c427833f13da27d44c388f11b820db46cf8c71198511ae3d5846a86cf11041128366817b1b04390865927ea0b6ca5d84b5287a144c05e457789ee3cba1b3c3d306cd0c460ec8159062104be0b3812e8ae70d141eb8920823315cc08c454f8f0a09b2226c5e1085e113229fc7f510610f3623a83cc8a3721d438244afa4ca0b3490143a58a1a2d1a188c463068a1abc1eb863710d6153c1d286770a350b4e11282d28467102c1a58253062251e4119802d01e24be222dcdfd02b236aa227cd2d11c634ba066c3ff01990f0e028891884df54c4137950684fb423441641e9a38a3c0c13e9242818f12bc063844f06ae07a415c86c7078614fc30a88b2878718e432040c786ae07a4063852f0fea0f0c31c81f508b60454a9c81fb29be4e3c3ed89771059116e1ab81e9018e0f0c31c86d90aee167c2db88d908b5167e0fa88d9072a2fea2bbc63911b20e545cb43c38786031ca798519022b236408a43c38ca223641e180c729e61b641ab81e90d8e12bc3fa8ab50a5e1c7c0a7858d10621f0c3dc87d5030a199c83e44af86ae32cc0f443c3818e53cc36c835703d232cc21140c7818e0f0c42186e88787031c1ab81e908a60f0c1a5847916f50f0e06381f506ae07a45ac8acd095d0dbe230846517c9031e36c835703d21b1c0638cb316d222cc2e184531fbe4ee4353859f0f7a15dc1e187f90cc6184c89b8a751016))) (q (ReplayFast.packedGroup 6 0x49c6ab83f918d611e4052815b1bfa196c60086571bee376445081370b16379433787d903ea248c13284a91b56185c0a690b8824f005c6ec8e011c061dc4104896b148a37bc2ba87e1052a34441938127104231ac5f881f4852b005c4508e00841337bc00b89331c0202940ad8dfd0cb630041048c6b0f1e05344918daa841302940ad89c71bf9056e00b80a50c563764700815b18d61afc1fc8d570412379414a8e031bde131435a87e10e9627744e588ed07da12a46fb869903f252d40a5835b003f17fc4348593003e4d4a14ac017041237940ad8c6b07a638042c785f1014a0f5c3324209802e38040ad8bf118d5056e6ec95bb1bde005c0ad8c01029e082470186b7014a38048d182951aae280449b878e82b708240ad8e028413005c6ec80a51c02082432e8def06da37942c5813686db005c0528e010cba37dc6ec87710c560db481b8d848413005c600814f0d6e02946ec8e011bde131414a89fd140223bc49b878f1aae08243a586bd1d9e379214ac0170c563804302886910d64b7c6d540a59bb20f946fe863b002e37bc6ec83f31c0615d41d88c6b07ca37f42628e01052a30040a783fb0b16029445087d903ea4aea052c0a528ce26cc3b2875f218e43243ff90c487f74ab405290c2852b005c1f98e03076231ac1f28dfd1bde1ad46ec84c51c021af44f38de50846109c3a589dd11da18140a5845b07f61e143b8829518964ae2213c0171c021af41f98e0307ca37f46ec8def098a1f7c3f08d57276216b43b892b90f0a1e1c050938f0e722e32211c0171c021af41f98e031bde21a421187df0fc24ec46ab4423802e21a470086bd07ca37f42118595077237da211c01707ca37f46f78e010d7a279c6f28dd90e96277447683b118d61ad426285ff25be116a1f9c017117a38021d8c0171c0222f400b8e010d7e279c6f283b11bee0f946fe8def0a1a0fe46ab8dd91c061f843a589db139e194445081f48763005c70086bf07610f9600b8e010d760f943714209802e38043ef917c826f005c6fb8e011142344409b83f31bca12ec25482091c06005c64d8e0087e7005c70080d3026e1a7c1f989a32a110fce00b8e010d3e034c3a9854684131ff42bd87a90fb24a3a09bc01704120fcc00880150026380450c8a69275a04dc3324209802e0fcc6fe8011002a004c700869f14321b849bc8a69275a1a1402a854704110fce00b8e010d76005c67e8e0087db15d42df43e5802e1a7c70043e387f24d521ebc0172a7638020adc0171c02163c35e8a6f18ba23a43458de51bee165400b8dd91c02468c6ab86b703b217c46f78af70a1a03942b684c51ce6056a1e9c0170be2145c700858f0d7e17544748df7298a082c6f7938f1bb212e44bc43d188f209921e1c42b1fd10eae74f82cd059e3dba1d1c69f234d0dde59589ec86df0c942d8436d898a1a4c254856d067e2d4c2834353931e27fc1a7c35b1c310d363c08b70863f0fe45b842db802e278c013416982d22c0c9379273111a4bda0b4c847142249bc973889924e9032609d93f5135a196416d83c301b20744a7a80c902d10c46764913f09e244ba187c0171a1a552c6c04307802e2d246c083ed198d0b7e34994a085bb0b74672884d19690b76425884f19710b5e868902503da44f2169c0172a210a0643192ef1509087600b9402841b005c4668c6681531a5405442099bca37dc6f78dd9041213142549280841337643178df683eb380c68887a91bc9077e254855481331fd423c8098835b005c9a241759a4e1e9c3d28d1a82e7143408f857e8283232463441218f4e1e946824115a68e2e647048b9b0e761aac35e902b175a187c432857d27b24a345484105802e37aa06bc175020902f604f8b63156502ee0ec867a80570f4401540b1860e01e204cc5fd04a6101418c8353057e0262054c4a906ed01e61e983a2803310ec1f28018805710eca754021a89a077c0f1401f95261a2200bc395003e005c36390311165007e00b87b90d8e109c459401791b2008403c801f024202a455a834f002e00ac6bd8c47152e1c841a78d7901760c7c2848642803f008405882dd003e0a0400f86c101ae02ea00fc7211bbe02ec5cc8de92af2007a058c14100421c7c49183e3156a02c436080790266108c35980bd022a19142a08b3f10d252ec83388c315b6142c3ef842b0c8231b4368811f121902f6491835710a602f42088a8710c60f5c88c414180421c7c05d853b08461bbc55a80b100f22b6c359849f063e1f7caa6842b25fe558a03cc02100f2048416e8141069e1b047048b9b0e42126426c4141804201e409080a9815235fc50180ba8243083438f8ab502e501e603c858d0152048416e940520b61f1c215849d14f904861ab807901aa2a6c05486c10b1a1b5c09980d30fa2108c215842f041255344619411022a1fc443780bd10a61c1410e8a8710464b741688fa681530084390871e80f3008405d80a90d8201e406bc2dd1c121a445cd407981522b6c25a853b0846248c1f18345156a02c4072846703b21bbc0c683570daa2a1c4318b3f07e612a40908a9b141e034422a80d70206050425d89d91e46486c7cd81ad006242243ef91dd22e201e2090c35710c61bbc55a80b108820ad409089db035a1f7caa6842b0dde1b541f984a9028218a47388ed91255050625489cd13da239461485c08243) (q (ReplayFast.packedGroup 6 0x17c43c887930f220fe40c685f1119a38e40bd94b523b2001c0fc80ef08f61afc34f84ff10c11e46013874e87f30fe4382c027119a1c121fcc82508e63d8c0bb85a90be21afc1fc87cd0b4e50e40c6869f0f2120962f888cd0d7e0fe42d4818d08f607e4a5a94610eda03bc8ec8d6b14661a7c45089b5104a08244318123109e4162421c0270e091f1694492c509fa3cba366c0ff03f1118e02980068443009c38887fd0d9a232422685830daa22cca62886908f6009c3c094d103f252d4386857f01ba052c231822112d2262c3e29175093e4c142e146cd804e1b34459483f80c202223f0d2c910264b0a388c7810e211d2e3a58f071df51d2e61684fb09de483a2ead53f0baa488428292228bab13bc278923682db52d40b281f908f617540b693528bab4bf4668828e803f20dc45088372a66235c6e7883f0a76374c35a801f0baa367423187e103f20374681874b288a25b44ea914917e2373241fc8372a66235c3fe8903107b52d44f194c50c2e1e4e0fc847b07f21afc34e8a2d2056278c845858b26aa1994549879316bd20de0138d708fbb1e14934474b865a0c9c68145539e8e068c839407f9db22a8a012c5532785007ea9987dd004a0fe435f87fd03f252d403f814b0e96235c6a78d4d1aa21a646a4863f0ee215d426288370d6a03746a5850d0ac62774476801f0c0920de35f94b503f211ec2c588368e971f74a5a807f03f211ec012874b07f21afc3fe87c3179a2f2c5e4858b178a1dc42ba84c5106f4abca2d9457262a1df43998549156229e429847dd91ae07e407787fd0d7e0fe45f9847b0eda1d2c01288371a9e1a648c2859d0cae162c5838b790fba352482485150c42194c38486ff0f0d20de1fc87c316ee2f2a012c8d7004a1a74100c8c90149009601286bf08e608040bb8bf30b520fe43fe87cd0b4e50e43a587918d121e4454993d08f232fcc3328b50804b52d401280a507f22fc46a587a50e962f0c2d487fd27a253149aa86ff0f261e446a484b90c922d823c8c61729bd009634e874b0b521afc37180250cc91db634e8b0513c51d2e1fc87118ffa2dc2339c0270afd18ce319871085ff163c687402b829a081c01582ff134e19ccab9471187ce048c82f417582ea34a2367cb2d186a1e9c63f46a3930631f20a8c14f02a2316a30dc6310d9d0fbe35183ef1d8e069475443ef835206bc81e43bda2863d340d79278847b1a5411e42ab8e2203943a5423581ee19ec01388cd0b0503de01388b3031a1e443b683f507de18540c683cf110e248c08286af01ee1a3c0a7823507da1e3c49888ed06b6190a11ac0f7124611d41a587f505564bb207bc0f704690aae6128aaf085e051a11ad4c527a2299c362834b12de1dec11a937f0555051e1a587f504a64bb430d8147077a0c6c1d694a6905715fc466856690471cdc39e88349043233433d48198eee536482347f9893e1fde46684b48fe70fb412386d68fe3070441e47ef919a127a3e5cfe30899098e04a80a104c51f1e833946688a718ac22988b5108e22dc3d087c7043e37b46fa8de31bf616543e58dd6824f1a4c4f6812710311f8e983878f165e35523e5c50d0d2612a42b68b4e8f8f18ac22988b5108e22dc3d086bb0dca17fe2b583951bda37d46f18dd70d2612a44a689d113e2049c2e04209846e366c1049553189d08de2ff8209189e28a44668d82802f005c11b4773802e1dca013c017004d1f0e00b8b0e8f83005ca3e47bd802e20fa3dcc0171b1d1ed600b93be878b005c1e24791802e4f723b6c01727b51dae00b93a28ea7005c3da474f802e501a01cc01700711d2e00b8b9c8e43005c5df471f802e33ba38dc01718811c4600b8bce8e1b005c6b44705802e3902381c0171c4d1bde00b8e1a8ddf005c46e46e9802e38ca370c0171b611b5e00b8da68dab005c6e446d1802e321a367c01718311b2e00b8df28d8f005c71b46b3802e38aa357c0171bf11aae00b8e3a8d23005c71e4213802e084a347c01718cd1a2e00b8c8e8cf7005c5fe4677802e2c9a328c0171c01191600b8de08c87005c6ea4641802e37fa31bc01719ed18b600b8be08c3f005c6c94615802e36022ffc0171b2d170e00b8d988b7f005c60d45b1802e30722c1c017183d15fe00b8d328afb005c61b456f802e347a2b3c0171a19151e00b8d308a83005c5d9450b802e339a284c017196d136600b8ca0896b005c663449f802e33aa24ec01719c5126600b8cda892f005c674445b802e160a226c0171c5d112600b8e2c8883005c66f4427802e3572211c0171ac90fee00b8d6687e7005c6b043ed802e354a1f2c0171c490f5e00b8e3487a7005c60943b1802e32021b6c0171b190d4600b8c9085c3005c70b4209802e0d446cb869f0d7a0b845cd82091b2a4d1c94585330fe5082600b8d97072a360c1a88be305c211645708d7507b62cbc69d8461041249ec98389a7040a228467c42e1872a0b821a8c01706a10b861708d828413005c1048be306a3365c1ca8d83022a0b864668d9a852b26b409d812f0cba030c0b881f103a1082610383951b0507d608081d082b745f445941378022007438840c5942e544c0628455026d03163f78253018a112417080fb0552101450b80fd1166248c53986e6818b1fbc07a80c506a22a7a09bc2b92a364ce2052c0171c02326c0524127823e0e8a052c0171c02) (ReplayFast.packedGroup 6 0x127c36a807903fa1c32046c027011902f605a8436811b02f4046835101e61a440c6864d0afe057c170863d089a1314a62820b296a2b5c910415f8ca20c94327870c81e71b5405e865107b602341a8818d037a2a5438680f302be127c3a9825f081e15a20afc0f3037a057c077841302fa29a4431843882fb032c553415f81e61b0c0ff81791432080c081809d0e25049e87e83250afe0354068955b0e0601fc36381df05c103ce36180f302f903861ad844c817b0234013953306a102361ca80b1024e009c36a814d014a081c1ed845d03de0bbc5c28e11156a14bc05e857f0d5a1a44434844d065e4f2c31f83a102be247449989310cea16642128929131623b40dc83a70c0a0d6c01984cb1c16023407088e683df009c05282070daa0f6c38681ef134e08142bf80d1269a08e43638ae70d22126c2269335093e0ca418241ef840e009c98387ca824f009c05282070daa0f6c22e818d0162170c1a2843b082612843488ab50e1a00ac72a81ee8163210c1b78547099a161405885b105ca1a2c0a6846503b2049c11e8345114a11244b883fb2a6a24bc3c7436f8b0e049a172d533024d08f61048519024d02c6013866d0ef202c43b58843114a009c2668585068a110c11e83d706ea023caad92ff259a26b4320868b0a8e10ac21787b5017211740ec831906de0fea11ec74f0c6a210c4288695088613342c2834506ae009c33683cf081a2ee43e087b515a102c6421866d079e13342c280b1092e08241a287050c8210345dc837505ca02a41eb85470f8208f224bc027092e19b2058c3fb0fbe009c33686ab10d202c43bcc209092f102445940b1804e19b43bc83570cda13342c28497082202c42c385468d570fec421866d079e13342c294c50d161e4436084490d5603944668f4f0c8210241044791918611bc3a7476b8cda1dac0138779881a22ca3b5c8430ed62334320476b899a1dac488866d293203aa3b5c02712e222ca3a7c7050c8119b62498126899b1e441648640802f1abc35a8643002e13322ffc9230d5d17e604a87f08beb21e484945f39016434229ec1971d51128e426884f1c710dfe431837e89171a74013446384765134024810c88a70bcca3a44478756531a21cc7b9071908de2e187a7046d107620e8439194a337221cc7a70f4a327220ec0a919461eac676441b883610748b2828d23511076143827f247d106e9049271050645da1ddc47111f102f610384611c222ad4297867d0d2221a43db8fb3083610f4363891d0afe02f436a4305840e118438680e51fc61b2449993070afe25ac4d383bb0916170c20e843909460c143ef875301a24e94142823916810f261e48b5a88671d44a3243e5859e270a1e4c5e500aa4c2a1d2c77915fd0e8e36e8008871b19a431c926c86ff1ee4906437788c624f21a9c9270116231a1a7c8d71641037e67080df18610cfe9868a90863f19fc5d042bd88ea1f543f583c884e30e341a58416833743640cd957c844f0f64a258bd6835717cc2fa90d280770af41138a270075067e83f8ec7032240f20cdc1a703623a7475382711d3506560cd819f032a06440d5907c832b3b0c0ca8eac822b162c08a42bd844e0af427b84df1e510af678e84eb2505013e0278e148573235c3c94289a61a466c548426587da1b2c357868f0cda1b5a130c76b07da119c347424781ca17e43c7421581ca0412093c0271165045608a87c3206e049a098c0950136040407f8a7f03e1049e08a87c3004e22543a78640822b07ac0c68207022a04c43558641108615444b881fb07ae14f40a684931096049a098c131022a081c05483951bf6375c2a8869f11421aec6fa86e31a1e114c324846b014a212c2ff4131840e04541ca8641150237ea093c46f260a125c013844707f60984123812701a25714098837f06f6427410a945d0511049e3da85470fb20c8c8e14115829e081c054855104ca045442183951c06116470488471bda1f8c0934265872a37d208ac0a90d2e229435b820703b20e5432083a3023e37b4286884b2bb502a6132811501521f0c0a88e23119a0f94450869f0d7a38a45668a9d163222fa08ac3e513c60452054c0a904cb0e546f140a987ca1a7c05487251c4504564668e2881af1af421982b9057a2a3c13240a9809e054405485b10f86162c81880d7067e2e7a054c04f01520454047868a822b02a4027865d011e2e64966955b0aa226b46418c930dce31f461c8209017215ac1d240a982a2013c5cc833e809f05440278377009e0d4c3158151104a02a418f8c88815305441a781150b2a05441a782091142211418f8c3918ea324c0548c7c908b0dac3c948258f862fc45cf404f86a60544027435382a20d4c0a888f706ef16c41a6868a809f0cfc2f8804f0cc90d4e19f9031009e1f0a19fc79103b2233461090370d3e08241a988630d7a1b9470c8e39109e18c42c58e290cde38c434984a90a1a0cfc738837687f312a494e4353a06e082414a853d02b221ac4c683531c610d3e81b92d70f8505463c883f9031a17c423e834f0a7a06140a883db10d6209442285510412104c858938f2516324ca1f884d215d21160c685f1119a2c246494825840e2d2c250811f074608221a7c3f908ea2c3435e8825029e55b449888cd11da230c7188869069d209623a8b0d0f251f3670285148f27233464943f9831a))))) (q (q (q (ReplayFast.packedGroup 6 0x124c0d7848317fe197432d858b1bea37ec00180a91bda165434986b50952143428740579e5e4afc04992b50006141402b92c4812714040014057a4c23cbc95f81b50162000c27d92890e6e162c3e185cf03ad00ce7978fa5245216042ec906b0066171c470874500ae024c8f483a9256a4b2c28182cf102e4b141c9878304d20a6415191e724c2017c0d4907487271d843ad91e707ca4b3a049c6db021900c637885810b8e2384797853100621af4378858111c2171c298906b294a09a414c82a30cce479c93085f10c2243041c9881880633cbc0c6922907ba1ce40188fa507e24afc1f5858111c21bc4a5285c720d609a414c82a30a6200cc8f3926100be422404492cf11e64c3c04988bb25a10fae91480311f4a0fdc79783dd0e7206349448243006e0faa1fbcf2f07ba1ce41f892bf031a19742c09289048600dc2c789570efa479c3ad9089259d0fc627d85012512157495a4031817248a401888e107be0432018cf2f07ba1ce412180310b1e1e1c87192d1110e4982018c0310e7206341f5c305104e4b3c84491e705324fca1efc58d0b160c121eecf2f258a1f1428285030b02238495f92b50cba14dc965858d102602c21ebd0bd257217dc96343b595e61a221d3c595024d0c4e36786a2813b2384ac4940f0b9a217425e83132631025e04e809700590e86054832b1a950e1e038942f2a1e060a0c4c1d703121f0a08bc117023606560e8819486ef14cc059c5150166040a1b7c4d127b2453a1b5c77100050d9e202878481f3008c00e80f886b715ec001431798d2053c6fd431191c2160429594ba860b009c1ca88b285c30b8440d85f285c3429c40290a485a71bac00142bf898a000a157ce6322750a0622d88110eed097e246825b1ee20b347d1425b85960b3c8c5424384b6090c79184eb2525096e95a85772511090e26f84e51e71021e0438002847b208ca92403b8076000a119c8550005088e254800283eb18143388602836711442bc40e98ca6000a027c6310b2a143435a80e880572dac3e1400380062ee40154003800600ac5b5864280570e54001802b1bae326c00183950c8500ae41b88a10ffa000c1ca88f7120a007e5cd8e090e762c3423a869d0d7a1f5c28f8acd061222fc30494de8007235c11e81f5205607d411e802b0d3a163c02780030e4a302a001c1f5047a00ac2c7804f124606cc1ee8e0d003e356c001818d107a228463a86c91a3100ae11e8233003e000c0fa86bd07723f7c99182430ad6163c2c58d5b181620f41048c750152383421d87b700562b3c1118e14848707d4815823c846708cc11ecfb7193607d2119c233205607d2119c01f000607d42b5858f0b16356c0548e0d064a1af468c82330b7a1a7422b83f708f622dc0d98c750f9e1efc5678a65009e38547ef84a1041108ce0fa858f1f6d007e23c81f5161a468c00f422390ee06ca00fc8d71f6d000e00181f5003e326caa98fb682db07e407786bf122a14ec34f8c9b011e0dac0b64205919a235c02241f5804e07d2101ca1f21da0abc366883483fb034432687bb06ee0ba20fac8cd05c106560ca87c283df0f7c6b641df8d0a1b8a0eac1d507e20fac30a41d5896a0f9c28441c58b020e1a0dcc6b523f906ce0d98db5072a23346ce41b38dc206cc001801f157636ca0d9c1b31b66007c62986e11b5e1af47678dad0a862c046a041b3a08a1b820bec5150f321dfa0b3c4bd2b8e12ea0afd3130e820c5c2ee8511097904fe2ca8a5514b626c45954127914a14344ca8ba280a71fd4029825b08e20b54093831d085e4bfc291865f005a04ac0b381f503c1049e46083b50782049a029c47100a61fd49a04053827e028411984051f6a0aa43bd88570486014c9ff413f88e243dc4b88027085e04fc1ff93d325fe1ee4431815f03661fe20afc101038e078209fc2bf085e10d4a3c8b3b0a4600b2093c0ff039e075409f865e81e70e5446683ec81c307c42d285f88193128c10440ad919a37b2046c67908a206f4a5a847b00ee1e048ec937b180e1ac4056879b16fd01e621f84450acd01dea5a807703f101160138079011a160c05880c901aa011499040d5a4fa0354050840b0642197cacd40d58ca21c343a3857f064a49f436393210cfa31bc381875325a60b847eb84a9237103260138079011a160c05880e10d22194416986d50d822ad438680f30142032443187b902fa245c06a815f024d03560be8245014203243dc886305c214ec1a885c3068a10ec06a829d0afe0c4415a83251cd2201a0bec0a10a760d440ec85c3087611740be80d50afe0ad419285c3068a0b8406486c710c61ee43238e69238a48f447f899b038a293411190a9055a0e7c45140d588aa0354aad80d105021c0c36387b903c201fc170864703960fe20bec0a1024e032443187b902bf122490640f38e1a194436a849f082216d2070c0270daa01e4328808d0b06170c1a2843b08ba03841a8816b011e0dac2bf86c710c61ee422687030d26165435a850d0f021c3419282b51cce39a426b40e190d605646e0898f13fe038203cc0270daa02342c185870afe22542e180f30d220e7424f815f00f1038607082e080f3127c36a886b1b8201e41a8870d08da11dca1440f3804e02342c188950162124c20680f310d211bc52f40f38b861b542c3857f093e03cc0afc98912fa0d9c1ba87b881e7) (q (ReplayFast.packedGroup 6 0x18c03782ad11f6458c76683a9000a093c140819721b50a062c58540849f018c8b181931d9a11748ad87c3137e093a037c06322c6064c76683fb00dd064e03191630326456ca44888f22d1064e031916307ba4574186916b00c6220c8b141819496420a037d49122b9018e031915d05023b34037800507b2456c37884ff13d101be03782811d9a1b7486d8181032642048ac8493090e0cd45ff834f0526221c8b5433585023b340c9908122b2060403790db0332069484190410226040407f83870cae0a8a0c9c58f00dd0606037858f05023b34037865d066a456c0e490410386420c08881cd22b20634031915d0f0a09a414f9147142628bc4a7916b27161d74391931522d101be1408ecd06c20db41408ecd071627a48ad90db032601bc0c091591052124c8b284870c8a14840808f6c871701bc2c682811d9a0d841b6c0a10f090d860c9806f06c20c120c0d081054e06041b0c58d0f8501be1408ecd00c6457400283d922b60d8484082a7030201ba1b0c2811d9a018c8ae800507b2456ca4491690de2410419a819322b20e2c1b0862d0cb2187c15f836c83270a04766806322ba064c8ad83d9000a0fcc84088271052163408080ff22ce45947b68fdb0a42157c37b43f3831a4564229904107e626f484143f38cd2176c1f9916888a7069486d4193831a0a0476686670cd21bc4a4485d1208245a4229800500de45640c9908307e7220456b916a80df0a04766950d228e012c031915d054e540c051875b00de459c18d8fdb27520c0c1f944538de241041408ecd13d214ac0049083031e436a11bd159208245a41c583610c6e009c2c6823685030a04002806322ba0f948ad855b0de253d4a9689f68503018c1f8915c849f06448204161a61a45aa031c9b718923f6c22980050e4e420c7668161087e145c8ad86f129ae541482087fd00c609a4140855922cd058606e80051d9a10fc8ad899912a5018e98681611fb6114c002872721061d7c8b59491228e1d541cf845f00c651d443d916880c71c9c841806304d2093c4aa947b054e3b3421f877722b61bc4820445fa2d6221c8ac445388a61d7c413930d0f8d114e3af872721061e14a2b915b04d24c34a48891322d6451c766803710da436a21ec423119a10f43a48702887b235c64d80a8884715bc46b80a9119a4114690427984f210721e6cda9029a31a21e3c475079a0f1c14d84188807053c05d43b1830a2abca19889a843f0ec4644821f11ae318a10fc3b119121b4410f88c919150ec664d86d0870b384c21985be87071acc3db83b0863f1c6c3db8422845308a41c1944e84cb1fe4466826485e710f43db42ed919a07de2b383ed0d961a3c08286af0cf6212c34a81d908ce184c072814f0b2a07dc093892f0c8a27bc5a68c6c843720ec10d401f8e9223dc457801e852747c43c3426fa7c63252102c205225644cc1ed9120830306040144205840a0fdc22d911a840b44a41ee911e83bf1a64af141d7a33e46241ed917e838f0dac66441c18d02077a09ad21524460f6c91b40bfa4260fdc90740338052071c34f81e5085a4eb40e6810101860c7c2fc40298052100c01387f90052248c019802907fe009c04a81cd0726070443187b925ca02fc3c294d3066a04d495f929d1fde0f6402992d8838300a404a81c7025e038650c952c806700a40e381c1025e07c4061952c8053073423880270066161c2048fe10052038443187b9072607049728b250269070622284330dd103861ba803281ab488c8f1826b231100a601984090b0e3f84013809508e207040e681c704de038401480d505e6075c9bb875883af0bcca1e89130c4d00a643187b900520e1475240e19fc2009c22982050f720cd40eb80e0840b17ac2ce8a3713d1075e3c28fe1004e218c3dc813504860f6c0eb882719e1075e4db92b4826b46948f9826b247903868c1921b04d6477206ac59d0bd219f41764033941e081420880d50f02025404d84710382073436b868f072600cc0eb80dd01e22d7461380e1026a1abc57786ca83af0c143fa831a80671cb4592826f2a6200cc35740d588e207041e7808501aa1b5c2b383ed0fe60c8c1c9829312b2259c22f94b503ad03562088027119a0352238c47708e212d223bc4090a12073404d8027093e21345dc837509761264431849d0446111494e4471804e1fba001c507000511b627d800288bb13f4001445b89f2000a22bc575000511262b68002888b191c001443f89ee000a21cc4ab000510de31e8002886718ec00144258c5e000a1fdc4f100050fe6277800287ef13b400143f189d6000a1f5c4e900050f9e273800287cb139400143dd89c6000a1edc4e100050f6626f800287af141400143a98a06000a1c9c775000500ce01983d6848f1ae412342ff85fe159a09bc455026d02ee35c80ba80ff0d6403f4329831a1e3200cc32900310d760328432866b1cdc9f7433389165672196c3e707b632ba113c3d9044e2ea2151c69f275a011c98f42a192e6081c189429980061d2c4fb85d4848713cc00142158ee61c7c19484d883af085434741b5866a0ccc1968c948357192400141a984120a846874057916e2a344584033835643142fd92e68063000c797805703524ad493080b10a06090c96286f120d600c48c7838b06ba0822018c031006506a63159261016248a473a8e77225e) (ReplayFast.packedGroup 6 0x1af41dc83eb0bca10e4062818f1db60f948c5418f915602940a88e3e818b02c432a80c505de1af41dc83eb0bca09a41b18481031e22ac1898a25014a1edc71f418f84aa12a40c785cb15be2d8c97c44239c720e5421f43f18ef602c411187370e661cd437e8655071f02c41ca94670bca10fc71c410b871e042a1adc4231a0902b62b587370e661cd43bd83050caa02b41ad8457119213a470e40ad8ef61ccc39a87370dfa13ac056856b09262bec153822b11560fc2056c3050d7a02b42248ecf015113ae18286550ad638c422480a909d32bd4767443f919a37d21f8c43f07b20fc478f443fa50a10fc795444f8ffa113a273c223254d132e1ca8c9b003e132c1ca8c9b003e235c100427184e21062272c8d701490f262ce86bb0792179437e847700364ddc311862110ee4da21dec7b30779138e8328365256913869a387d889bf433c0cb913a89af0f9421f92b287eb1a7c4da42f387ea0bca268c20118d1133685d90c307e23ac2265cdfb119a38fa263c233282a12aa109c4c7202105760f6815d1272084a263ce9107ca405a262d0b7217a0f94759422b84564ad479c83e5252512ce94d928707f23c82227c7a9089d12ae25584b307ee0fec79f44b39e560f5c95d44ab9e8a4b841fc92c089533b1c89183e5225902f605e8688894f129c7958f3f07b63c7a253c4a325320fe494244a388da0f9495d44a1887a4a8224bc0052842010c78c422b84564a241f88f22845710fc115448d9e26499c1f8925e88ef1bfc259851488e301540034121814a04842388d0e833f067c0c7c4770346063c75a44778a7a40d2238c7a708d602a222fcec307ee3b02229c35916660432213c451103e3984abb441f8d96088c32243a581e61c3219bc427064a089a09fca5b13e21fd4452884b0b2a18c409f85bb0cfa129c87d841f0a361522129c99304a6275c1608b81074a20b4419873f066d07d615f843703e910f622d83db258110ce1ee922487e70fcc46695330cf50fce3e18bf10b050fae01580b087ab18249c743a99f7a3eec1f28e84871748a44559224816f02dc27f82c3097d0db673e82d11dfd0d8677d83e524250d3e1fc83db1de904d609a80bf817e0f7422d9220866b10aca8a430d844a018a181c1d51dcd089e21e864483df089c0f78cbb07aa32c20f7d44b03dd0a4e3c2818085030a04807901507ba406a140c281201a116c80b428187b60fdc808424f8066124a126cf571eb2116c7ad4237846e3e541ee8f9e846f0fdc22d8f9282d355ac0b441e3a52a4adc1f28f3a820f02bc08341818302078a115cf2f07b23ce20f1cebf1d8a0f747604193890a3c520afc15f1bcd06060c0912107ca44aa0c0c3fb08ba446a0afc2231bb504f62c78784820f14b428a4093820e024c1218ef4820f3be4236921080b7016c0838269054e0a740af81810279057e0af80630eba2b140c98ee11dee3bfc036875707b61cac77a87370ab60e5ca2b8e7d1e021ff4168822b128225149878a3506ba09343d88e8b05de145c9e885710979064e56280e900c600d41fc846d23764894907805f0e56156c12f894327bd057e0af8ef907f2487a0afc3e701263bda083c0e90f0a041c01987c30b1a057c4bb875d14a21ccc39a8af50a8a162431c415f820e00cc3c280e90f861634442922b07ce48d2083c10728ea1d740af818187f22214915415f820e51d43ae813d910a3c12083c1070e6e25dc09e83f91e0621fc782413da45221fc915405b8ebe016ca8294751226041e0af846d1122486a02dc75f00c609a4153829d00b63b840838ef504863be46248e8b027a1df439a815f91223c0a09ec2a7053a3b8413487fd1052209c77f8f010ea20d74181878b12a21be43f241078ebe535c09e810711222214781815f1e09041e09e875f071e041a09ed4d70ab631241cb88291cfa3a2c7808eff04564c441ae405b853a09a4236809300c600d40748217112222140c0805f00b6484490d921d18921cd43c38ff9104e064c90c405b80be018c01a875f042e535c02d92352466137467990a120ae04440af838f1f0a04f47fe415f9456014441888bb02bd016e02f8063006a156c624839700b63d547c58193898e0d7202dd4d710520e5c624875f00c6016c80390050c3a465c0af405b80b623d44799385261e08ac1ae9244830347148dc91c7237a33cc26e855b1892414484c8f7b1fe2044402e813c80c7018c8b081811d9a0f5c04983f908da03a48b1800522ba456c2ad8c49072e54147b68fdb22ce09a402d889f11e64564987829d06ba451a0c0c06322c206048ae83f707ce0f6c8b1800522b627a42c6830500c645840c0915d07ee458c1ed915b13d20f9c2c5800482c3012c0b041819226018c8b0875f0ed2458c444916a82c312f437e891280df018c219916080c7018c8b1806f02c200141f583a9030105860b0858b0326456c0b0853722ca14e4174806f00c6458c0f1915d07f63b340e681c9291208da0f1c1610326456c29a852b0c0e078c2a587ac83c7064c8ad81610a6a14e40f1419380de018c8b1845d07ba0606766915d039a064a0b0c06f02c23b340e6806322c606048ad83dd22ba064e1868a04830301bc0b08ecd039a456403191632912225c8b4416180c6458c1fd845d22ba456c2eb916900c6458c43e816080df018c8b181931d9a0fec8ae81810326))) (q (ReplayFast.packedGroup 6 0xb9c701848901fa3f320c8c29d23b647748a582cd060a205445586551a6a43d4020c2e70912380a016c02d07ca0a74399804123ca016c1348739229a0ce44a28a35059a1cd411791e68083064406280410216016c3bd83050db63b3c40a80a883231dec18287390e6600b41f2918b0e6a4b2c02f80410216016c3bd86ff0e3a09a436d86dd0caa44b4244804d25924f5c17783d101023e8c08386890c124e3c1c8840107fa092c54383650b9641a2026c80b2b0d0106016846d07ca016c39c918704d21ccc15384a30672251451a82cd0e6a08bc95f402d80b60a9c39c87330e6a1c74134802d1da63cbc7958043067225249c380411e4e16bc10b4041854e1ce40168ed300b609a43998f2b067225249c382cd00861cd4797804102161dec0e5804d0dba0db4760404d8e3a0132016c04100b60a7415387390e661c7413483db005a06447758ecb1dde072c021833912924e1c026805b054e1ce414e8ecb0e663bbc16687351de2042c3bd86dd1d720db68f888151156122469a82e71c05013633485a9042d00b64d789410082042c02d82a70e721ccc39a86ff0e3a09a4062836d00860ce411689e509623cfc1ab8e810b52072c5109521009a041c33286690d3e00b436d94aa86db298c1538edb1d6e56c424488150ddd0646134877b0e6a1ccc39c82a700b60644036930f02c61bcc17793d71dba0b4602d82a70e661dec13493d71e960b3419c8945146a08be06288150dd90646036818f1e9a010c16884a48083016c14e82a70e721ccc39a877b04d208bc0208191031e3cbc7788f4d094a5064168c941261e058c37982ef27ae3d42117cea11d3a3a6c754806d008612944a0930f02c61bcc17793d71d55064611785b900b60a9c39c87331da63cac1b282cd032108be2dc804100b60a7415387390ef61c7413480c5096226bc4dc930f11d61cbc765806d02c61bcc17793d71db90646062822e8217042c0c84217818a12c20c8c739015a0014134805b054e1cdc24b873303c612944a0930f0321078e276928e8323016c14e82a7015a1cdc3bd826903221dec39980ad0e720a9c39b8497000a016c14e826903c647541f291de83c709d40f193d705de058c95888151449078e26b929083233c647928ee903c6024e0b1808385de4f5a02dc29d054e02b439c87370e661cd43bd871d04d2018c02d92112466024c91691bd1df2035c39390a1007e415c0e58083032e440a041c727214248bc908821707d64c3491a88390eaa1bd403487a309e900fe2dc8191007d016e04182a70e72016c39b83f1189233343bd87350e660c1491c923d115656a435d8655242603148518fff220a53b437181ed0d3631fa041c77b01060e8c18240b3ab52183498691d68107020c3bd82a709021b7405986db27ae1a245488a6107a9020e24083d105a20a9c14e86dd01661b6c37e870101fa1e04a7780830d12182443c84050cca172c2d080e085a31dec15384810dba47c405987370db61ccc37e87010a9a040c16893d706c603d407886890c1221e42028a690cc90b4657c873900c60a9c39b87330e6a1dec16880c506da4f0c1ad42d1a42e486c7c0921911560b444008d3481671bfc083858b01650db6031825f07ca0db21f8c05b06c30d8491043a38ef60cccad4930d27ae419a199d30d07a1078e0f18f251dd2425479b41e387ca135c13a91de81af3be41f2921e818b088c15380ad0e6e1ccc39a86fd018a0e8c19983fd09020fc406b81e315f613b206bc7330e721dec06b41e38f521e9428b86fd0e0234a458a85e5089e21e4a33886b03c50fc61d184070e6a1ccc19980c507e21e9427240d781ae4c021f8c4810a2e0e8c3bd83fd0e660a9c37f86bd07e2128c36e8363271e18243448107279d0fc635e86ff0dfa56a49bb801b0a2a572426d43a38ef60c1439c80ad074600141f880c504460a9c39b87330e6a179420684ed045614843d287a909d2138c21f84eb01a234a2275c1dd1171138e6c8874919e910fe271836507ca3a8a206c3a302170a9c37e810a87470fc428b877b0dfe1bf41d1859126ee333400d8515081a10fa22bce9308da407221fc6bb2b9224fa206c6bb261a136a1d1c7330e6a47fc062851707e20e8c3d487a504461cdc39a840d0bca2284694440d8ef616421d1c2a70e6e1ccc39a877b0b22128c8ff85e50cb61f0c254840d07ca065c0d1922508ae41a440583a32a424124964440d9e9a3bfc40584891e962a1c4b893d687e31ccc39a91ff081a031428b877b09020fc43e1841308ea10fc27584e5054e1ccc3bd84cb2b520d8c1db845711a2053c0a044eda5620f9479a44eb8ef60314206848107e2104c23a843f0a2e1f0c1e787a5014a228426594550d9e20543db44e99cfe0f947ce43f189021dec37e8701080a0fc2251c4a31e560f6c79f44818ef60c12206c517015a1deca99840d08021f0c0c284810cce384c3de85912185120620087010dfa17d222bceb507ca42fa21fc6bd0dfe1bf4adc94b52a9e231a062c77b0162088c39b87330e6a1bf438086550846179406283f190f20d8e54883d127ad03163bd80b10e6a1cdc153822307e21ccc32a8423072a1af41dc86ff07c610e41e7873904d20ff453092df04124f5caa782ef018a063c1b183e51e0628947a64363a5962894914418fa31e0f9476f40c58a2e02c432a82230846) (q (ReplayFast.packedGroup 6 0x1694c92e107ba4aea001c6fd00061ce401782a9122602b401680050e6e1ccc39a877b04d2124c0188941128a4c3c4ba803524ca48bc8f592b1090a01b40b1804d05de4f5c96d4035806a205440091bd243e024c9184035806a480c4499232806b0b3419d834105de12149eb91cb05f2499a017c739015a00b400280030e6e1ccc39a877b0e3a09a414f9491092e00bc11581e3006a25144558815059a28d44ba8341144a1ebc24282ef0f164f5c246403581ae4842018c26900624934947921125262054166848506be06a2018c043233212bc3f49233059a4b72017c005092e08ac3f4924d24ae0f94785402d8ef60c1401680030926040457c80a101fe00bc37e8913053e1ce439b87330e6a1dec37f82690b1619543e18031006a22ac1f180a50542224c87e4035915620540528d35090a111a018d15106b600c4944921b24aa00d424291dd00da451404192aa806314847be8f5d1f4a3e340aa8f78805f1bf40168913053e1ce4399873500624b2c923802f236647ec07f8101205228e47d84041a5d24b241ed92a4807f485c91283db247100c639987370e72000c016829f0dfa244c07f81011126474492e925322ee482480583ab2bad00b63bd8305007e524400187370e661cd48ff8493005a00c4020881500b20f9475d8ef328c6121c0524059892648041c58715014901062498035902a155490d88ab014900c624987350e6647fc4b98200805b00fc00184930ef61cd439991ff29221cdc37f802d095225cc05283e302820454104884d259600bc1f28f4c805b1dec2c580a9005a00fc00184930e6a1ccc8ff94910e721cdc37f826906c60f8c020803100b2016c791921b224a460c0d7803480b700c42908439031e0f947418f0301fa28940c98e951bda039463440599e2a0f9492a40418ef602a4a4880030e6e22ac71880a51926224c2aa82230846197432b87c31c7e4e3c0a782bf078242aa016c03f2922000c39b8735001a2244449802c806b018401a403f8ef61bf40018aa0801f3a2c7fc83e51ff50036007800c806f489c90c83db247500b6786924f07ca4962007c00f1e460f6c797400f87f211b4944400da53a4afc1f28f42800701640208003005a042c02d829d054e1ce4399873504d256a466680c5001a003c17b805e801f00b466686fd26ee56a439980590082000c14e82a70e721cd43bd871d04d23bbc8f7909b23f6455401b803f20a6072c0348357045a2524a3d800f032e43e2034c7370e6a28842f2830480bf09a439a87330e720a9c14e805b021600b4001804100b256a466680c5001a1c7402f803700d24bac86a930d000221b48a14069800609a438e87350e661ce4153802d00b2333406295a9053a016c0858041001a017c01b8069096226bc4dc930f11fa0f2c007875500024c348638197226901a613487350e661ce4153829d00b6042c016800300820164ad48ccd018a1bf49bb800d0dfe16a42dc8069218e40d40e58a210cd20de4ae48107018101a600185b90b5209a438e87350e661ce4153802d00b2333406295a9053a016c08580410dfa4ddc006805f006e01a404491a1209e4c3405981cb144200041fe8379073e1f446a1406992822524987947b00d2003c0008197261a44d2044c0370e3a2c6a02fcedb1d6a3d3479f8043261a0004034894f26a24e1458d84b0801b1c742368edb1dde3ad47a6804305ee16bc25889af13724c3c0a988eb06ba01a4053872f1e9600047408ea9251a22ec30c800c80bb162c3e140598006042c02d877b060a2054062858b01510106001802d18920104236805d1fa200b402e805f0082312402d829d0e723f147e382cd1386016202fcc490e663f5202ec003008200dc0168c49053a0a9c399826900ba3fd422b87271f8221b4986800080bb000c020803708da00b4624805b053a1ce4134805f1fb23fcc19c872712923ee4a3d805d032e022202fc04100be000c01b846d005a312402d87390ef609a4ad48ccd03221834059805903fe0be440190892b0e081c62141919fca3efc0cb803480b300b466680410006312402d87390ef64c3405993d71fd63f0c81682cd0de90106001802d1892016c14e82a70e721ccc39a86fd0e3a09a47448e871d263a54021833912822524987938726ee031402c84b10de616bc16880b31d1d00d601a89430949000e020810b005a3124261805b054e02b439b87330e6a1dec3b786ff0dfa0c1440a8655071e162cad48103199a02a435d80b9020e1a4c0c880031392273c16f85251156083a0c8c62b03561b8c1f5867f001a0742020c02d00b60a7415387370e661dec1348f1f23b600bc891805f060a122402692a527ae0ccc4489298805b1dec182802d00b60a9c39c87370e661cd43bd8655042e06448bc9289250a0b3440a88ab1a6a010488d42178caa3b447918f1f059a20544558d3500823afa0c8c77b0e6a1ccc39b873900b600b40c8806d04d2085c8918489009a4a9439b873307f24a648918739230200d437f93d706c60f8c17794ef02c642e44aa819728f620fa041c75700da020ca6742178e661cd432a802d00b61ce439b82172306437c4558489072a029210bc77b0e6a1ccc39b873900b600b40c88269006a0b342528941261e058c13a8a1d05de08bc40a88ab042d08be9eb92aa842f042c02d87390e6e1ccc3bd8d3515f2) (ReplayFast.packedGroup 6 0x1e8432291d30c4a163411e405f879e0c8411a405d8a32016e1ca8923035a2334454804700aa016c410805d08220f1443187b9114a1a3c36586d703b21a54232834500be0da408f84ff0c8a107c03080d106b2159c90d8ba3058e4fa2030c4ff0c8a300c0f0856b08aa04142b387ab06022e8a02fc6951152011c45286c112f625fc3148a5b056654bc3d08e1101e60ad441580d10251017602d88210d8222a43dc83c510c64464906848900ba036427f810901b61634069812b18062d7402c405da41a1ff420f925508a62b0c1ac807f06220eac17f405b91521ee443180f7031a248c209838c80ab009c02d805507e5016e0c694b5298a009ca99805b046a017433184290f72218caa7926c80b700649e887ed0f0211ec5f98a7d037a000c209820280ab009c23d93ed12ca52d40fc80770416059407781f1298a4e3c13d80cf023a1ee432f804d89720032021c75b0701008605e83b48033008400c8221026602c2010cbf1003300840b6804300d20184010878100be009c047811d0a763944729804d119a1c0c2e186c70e1a1a442ca8019135606e4226404d8a121264220849d093e136428586b50d2621441d3402180b60082023c43b08861942010c04700421f0ca99806d06060344a2680cb0f0254cc02680ab010a103c02a90fc80db01b40428047004254cc06880cb289a01a434f80ab081e01c406580ab0f0208a4061869f0d7e03443e1842b08b2077423f83550a660fbc64d841c80e3001c0f240698f0201a2036c04700421f0c0688781009a01a610a805e809b0344a2680cb0f0254cc34f80ab009a103c75e805584520cb40f7404780421f0ca998781008e010c0ea805f042a3b9a023c8a100421f0ca99804717e6103c0344047a75a1a7c35f8f8301de03042158a33008e04342c7805502320a4a026c0fb020250eca7681bb03c900863c0804d00c21a7c01086bf0f8654cc53794b52aa607e423d87d9083203bc1a98069019603ec53c80ab0e260fbc3b1827880d311ec35f94b503f20d4c07795330652554c34f8a6f0fb201dc01093ad088e29a4238800706b6218c02383bd0a9e0b72033cef51dee0f7477e406180c201343c08215044202c409981f901de019c047853b091e082c04d865f0531019e03384512a66106403384512a66088405881330f8607540fc80ef00ee01840268781042a009c03484bf14d2415407d81a31de501a6228953303aa0dfa033c061009a1e0410a953300ee019402e86c5004e0c1c3dc886315550196352942309210186026805faa66009c3c080a500b2017608e805b8286023202cc4b50ace0fb41918615061e018c0ab802105ea3f8407186a503d22144365404d9142010e22a955b127a177c11080d102d619f40588679144254840fe8221016211cc5f98719002a011c02a8731021a20a4330807b046500d61fc83f707b63aec88389e921fd00c63ad802d80621e12000c001005a1d6c413803180061df2016c001104e1e12000c0310b6603fc0028035005a0134000902307ba4062000c5b30086016c0e180710202000419e80591f5a4b0451c91a880b30f749938fa31dae462a021c433247d000607f81c300b216cc02d807102020bdc0218fad258249c401e80a70eae09cc24181a51492382c040907103d6043c8d4812528664bcc30b88810001010e2d983dd0086497202dd1f507ba479202cc7c30b1a162c1f583d304420aac19a87d0809b00140e1803500e2040407f921720263e648ed92a1264e253c9c283af23020cf4929804390365762016c0310b6600140e1803500e2040407f8767052e013420d802d00b2485c7cc918124a60ebc165804280b30a5c3b3804d083616cc08083dd244a3e8c8c5825b24ba0ebc021c483128a25d41b58340805b0ba491f92a11f5a408c01691a90912010c8bd9438809b0a6c26740438596124c20d8c331a0e039404040318b66040407f803100e61d9ca588035009a010c81190cf00b20634050803304c6509c4b982ef0722057202cc0ff204604047d6923f052e00b48d4805d03420664838849524e1010e1ee8042809b01cc07f94b10202485c8098f99217207b4026829723020ba40d082cb20c62e3c24a819924a5013690b818d014200cc1319427009a494a021d019244a42fc0f68043031a02840198263284e4974026c2ef0722120c0ae40439f46489414b82e92316096c1418b8f1846066414d925c806b448c89d83dd225900c608080ff006a0014026804300b20f7480c9225225a3e8c8f290bf014e1d340184059839248fc89d8fad20464b0473191f5014e1d5c524827304d209ac93894c923520dec09b8564809b01341ee80672045013680c806523c9010e01a8043247e3eb481191f5219e41c401e80a705ee086408888cf28de44ec73180e680870f7480c92251f4641a48f290bf264e00f4053821902221e7a01ad21720263e6489192852172476c95080a70eae00c60f68277149100be48986fd29aa01d4024806b0482028c369865b038204c2016d1a9247e00bc07f8101005a408c7d682e904421e04165871f05ee0bf48fa92f122be124c4b982fe805f0c147a2913b0b1a1f0c26f81a30b8a292c83892c1137e0f94950402da35248fc89d80ff02023eb417482cb0e4215f410382af0ace01c4ae2844b0bde11a49b44005800a10f425083f72509)))) (q (q (ReplayFast.packedGroup 6 0x275c4c980fd16ad019602987f508f2163c005878100d2009c2c6807b085e55340068073030a09540324073885e4bfc005405380f61fd42c7800b085e014c3528b5503c9014e3fa847900e651443fa8053105901fe0e7890103e101ce02987f508f220b4aa695491181014e3fa84790b1e002c03480270b1a423484b954d118a2304341867d00f62e0439d873d0bda01cc029938e80f711e43fa82d50b1e002c2f0890f162501ce2c7800b00e610bc5b185e080e7163423c87f5118a19f434180690b1e009caa688c1001601cc5b1831a80e742343fa847900e60efc9ce407380160b0433385d280df08741f640698b1e0186aad800a80bf33c42d680ea80bb0534347402982f600a202dc57f064a1c32014c00b05c90036a33919b2b5209f2005c06d00c2017402d865f0102003403780290202002c28c8068801707ec1fe845103c2079c3fb837b092a19f4005882714c100a6036858d001a1f0c02d806f0102197c030805d00520d2c0fd83fd084e1fdc043807f1e3500a6006839500d10036040805b00da197c2c6806100be017402a83ff08161024014820d00e601ec14c82150fea020c23c823310520032041cfe70972398437e8741182e55ec9ce407b8102018420483ff00b6271403d408180b60184040806d0cbe267c080959a81030184036858d2b122ae402d865f00ba08d4037924f00ff233420f400d915256a4460938f04f61d743c180a1094e22ac0064069846a01a2039c1d90d961abc08286d70c8a21ac0ac804e80db01b429f806100fe2ae402e805500b601cc10688cd0d961abc08286d70bc60fb203fc07f00e601ec036853e80e701b4030805f00ba22a402d805503f61144066807305da1fd4417886708a20d2c23a94e30fea0b541fe80cd03f61fec0408a0d21f502063ea90e10e7209c2039c05b00c207ec066806f0cc608d4228834b08ea017c02e88a900aa481403980810fea0b5452383b10ff6557a040c21503ed01ce03081fb019a08d402d806f0cc6498c228834b00da017c02e80552812051c0fb81c524d648148e9924f0a3a0cda036c06100be01b4040834b00e610bc3cb80cd010650240a382568107015402d805d010201840fd805f019a01cc217834b08ea01b445493c5119a52540fb80d30d521fd416a8a470365020602d865f010201b4030805f00ba22a4637949507110206036805b00aa1ef40c2866300de42b4639823480db018403f806d068610c421a834b079e015402d805d041a01ec3fa8319063a233412280dd0d5e1a3436b407f8a320182036c3cf0f42018402f805d115201b404080690816114403f406980b60154034408180be017403c805b00aa233434786cb0d5e159c08281d90c261a542ca884b024e22b432280d3027d01b602f805d00f20f3c030805b00aa01b403d80cd07fa01cc228866300de20840fb935b042a3ffc1c1831f01ca083203fcc6f292a01fa03dc3cf00c2017402d805500f6102c034c66300de01a2036c05d00c222a402d80550f2e01cc036840b04c901fe4cf813905c501ee454826480db01b420b407388a20a12036c05b00de198c1e7806100aa0ff4034c7bd030a01a483e406180c2017445487b900da0e5402f805b00aa1a3c36586af0ace04140ec86130d2a1654093864501b2214c27f810917620162038c715240101b602e839500b6015445487b910c6198c0378821119a1a3c36586af0c2a053c09190cb0a4e41ba014c0a1005101a602e88a900b601543de81850cc601bc10690ad08264b5c3e182070dae1b2c35785570cd5017e2c3805b00d201bc331805500be06143de805d046a08348568413082e08c40368b350f8643c406882070472130420f90b480df10a430d8a0880db01a402d866300aa017c0c287bd00ba41f44668aa880d30174454805b01a21d1c50781b70206312c03f87b910c6197c006405f858a017402d805500c2017c2c3868f0d961abc082845501a203340ec86b70d2a165431881b703c218540b9822680bf017c03082c500ba016c02a839508aa0974636868f0d961abc33d810507da089c2ca840280bf016c331806100ba22a402a839504ba017c34786cb155208d408283ed01ca212c810860f20110186466805c80bf09742f3825d01f215c4068845508ea05241b991af04b208e49fc82bb23220af202ec0270ffa011422685fd00ba015402d806101a21a4436383510c62017c2c18747141e1ee4431810304ce197c15f92be80bf11841038b4b1f66047c4349453013d017602d8055004e19cc1a886c70d22018402f805d0b1a1c0c2268425057e088c32f9213163a4882030c027072a194202ec05b004e1a44363805506a219cc3fe804500ba017e23087fd008a0c94197870d093e02642c182070c663ecc5b985c280bb009c33982f30b0603343dc88630b860fa49068405093e118c112806e80b71ff402d89230089016e02d805d119a0184334805b00ba01a446686cb00c219ec325805e80d3017402d88cd0d96018433d864b109611443e886450d2e159c3d58ba314b629744f889d3083e17042dd811f0cea286c0f040618d96212c22887d10c8a1a5c0df899f0e8e18ac05c80790ace088c03087ab14b629744f889d30b7619d4294405f80b6034411c805d0d96212c02f81b700fe107c94e924f06fa126c49640618d96212c34a88ad1746) (q (ReplayFast.packedGroup 6 0x90c925406d802e48042c7810100da492c84789e911c2497492d916f088e0ba43f3406d88b61e1492d4069802e279c050803307ce0fdc1ed80690b1e0404036878524a101b64d68b3280d3005c050803311d2114c9264035802e279c0508033013601b401a910f00d2444a01ac01700da279c0508033006a44a403888e92262114c1ec911e80e3005c882858f020201c484789e911c244d47b095e122660ba440e406f809a1e2201ac01700da279c050806f0b1e040401a80712202423c4f488e1225a44ac12f82e910260a346514035802e040404d80a10b1e00cc01a83f700e22ccc84789e911c212f434c90e71ec20ba43a0809d04fe325c89f40718f0a0812037c01711d2114c037912707b64472037c3e70486446a036c9b7002e279c05080950dce005c2c780ff020216cca48891305d601340178a711ec20ba4137406987ee0f6c88689532229019e0e981d1014200ca030c07100bf0f742aa405d8ede019c1fd845d241d013628f87491365012600b858b017e488447083d704be040477b40438f2a0dda01dc0170b1616cc0b092170ffe4862015c02b002d003600b804d296a05fc6fd93ed07d618fc6f686b500ba380c45281f902ee227407780dd00ee04b40a5847b0d7e003415f8049007615ac2c580a90a1a1a5c14585631bea277434c88ed03e6017a01dc0430075012604b804919920d4c1c980d480bf005c15f86b501ba11ec35f80a90a1a11242b189db13ba2674476859303ea1a244348a93118d016e1cc8016809b016c02693d080bb2ce400b405ba7a20d3400b81f901de01dca5a86bf23b20eb40c3811b0d3e13fc3e68ac0809b005c0fc80ef0f024f5c076847b0d7e016c701804d0d324614300858b209101360268df480b71db400b404d802e52d40fc86bf1152212c42f94c51d9e271c26e86e701fe013202cc0170b1602a44508d0f00b203fc0809347018211ac3ec842b085e000418e4059802e007c00b88a11a1e37b42c580a90a1a15ac7018059020602e41288b47109608242a88df480b3005c450858b0fb2343c054846b01ea03f407883f5275a12fc6fa88630192139a02ad08b002d014e89d8f690a424482023c8a1002d01163b28029a6ee01d4063401986c200641a7920e804f11e436c401986c20d3c2368ef6802f0c14030805300b21fd40138017074a1ff40148045114a016c00c83950d1e1b5c13086150c8a011c41581d9109a0d1415a8aec80a7016c0148053072a1b5a029c00700da016402d80290ffa01143fa801700ba0e543508027074a229400c868f020a0f1430a867b082607640728047068a15cc02a805280bb001c966806c802f146402e80590fea1f7c3fe8029008a229402d80190d1e1b5c1f68261020a159c03c81d9056a039402f867b00aa1e3c4978933126223fc4b588ed06160e6c00b80590fea016c1f680290dae0064347810501ca098402e8567056a1f7c02f867b00aa1e3c499896b061609240ec87fd008a229403c892f11fe0d1c1a48677000e01b42d485f100d2203432240698f1e24bc52b82b50f56143405d8ba303b6166c42487c880bf001c93e806c80bb001c58f806c80b3001c41888330e6600a40368059004e4b34352805d25fe1f6c034842b29be230202cc00710660164014805b0cf6015411a806d10621ccc00c86a50aa2104c034818500bd01a630090670f2a299202cc46f00d23dcc02c4069800e20cc075875d10621ccc1ce878280b30164249405f870a199c8564059803233c401481850f7a001c4198415054e017c1c286670999014e3c786af05e2180484f8ff70a264672014c06100b6001c013806d072a02940148069019a04ec97f952d00b210b40618171080a01fa014c395046a001c03686a500c2016c01380a500f2159c2a88615109a01bc1f687f516aa02dc0f2952d0c8a10bc05c80cb0f562e8c4c98a5b14ba00a4187897f12c2014a037c01900b60e543478467004e0294003806d0aa21854426867b03b22294030856712461abc082814f0f1e24bc52b953517460d0c32280d309fe0b0c38b810d28660f1a034c00700da04bc97f813b01c210bc487405b80d2233400387fd004e011403680cd025e556c2e189ad25fe04ec33980e1018605c4216842f00fe0eec202805b093e5134186406988fa001c3fe8019004e08d40368069119a0d4402285830d4a248c2fe844d0d222d2c08f809f10561b24179870d065e1fd4297849f10e2094a034c8cd0032009c1a882070b0501760688a0f0219015600c805d0dad00a611d830f00c5006611080b100aa023c0fc80ef296a11ec00c82210162001c014817908fe025c065810c805352d40148077030e044c0fc847b0d8a08840588055298a4f44a6f938f04360a4454986a506a9010e025804280cb08dc7d44053858e0b62021c0510219000e0068785000611e43c38043117d00365be80030f09002e0c28617001222fc46182fb1ebd001e2c78069004e0e54415800d0b1a002c029806f119a19142a88615109a2e8c52d897f14aa4c1c2b581050a1a2d1c05c80792a5a26b408f81450f8608d400383690d1e0d143c786d7029e17fa006c58f004e1ff4022800d05921942006c0690b1e009c2bf87fd008a014c386802906a21134072858d00b6002c4918691001a0afc7fd82f301fa26b43e140538b1e002c3fa805300ca) (ReplayFast.packedGroup 6 0x2421b8047015a01c417f89bf0b3d01b64df80ac80ab002402a80b080d7060424482d28077020c15682b115064daa007c3df007601cc04484b909761c0437f80150b4e003a01fc00707be0024038803e8053002401440679ece148488d4065a89202c201fc3df007600ac1ca8009040a00fc002404f8132021c9c6403fa68e01f201bc0e9005500960038003812e000a007c09700f2004c147400b90160092004c08500ee0f7c00482fb01ae034c00481070e0e040401f8007001600b40c0400b8012035c08387070dfe1c3c1ef82fb0202010c01f8007006e0b4c244800b0f8601cc044805700ca206c0548395001a31a46f68df51bf6003c05281d90296220c0274065807e040416983df000e019c0329283072a018a033c03f020203f410982d3000e01ac1f292a100ce4a8a035c03f020203f410982d3000e3d147a38067902a157c1ca8dec80170f7c00482fb020e1c1c0058815072a1a1c0038489001a0c2403e400b872a040400480d707be010c01f82fb020e1c1c01b806b00da202c244818d00ce03f4003800d1aaa298417e800b079a0ea2036c05d247d01ae97892c907ba4a92033c10107be010c17d81070f3a02bc07e800709a605f421588b702b500de003802c804b019c25983db00d5002600480070005002601f810100fe00240c0860701a1002603f801f0d12009402d80b9001218245cd80bd001f03f4210803f02020f7c003800e804b01fc012802b003e1a2407e803700de22c41ca806d03f201f61ef800700f901b607e81f9020201fc00f8037004a00ac0c280b70cca0edc26a83ee806f01fc012802b003e1a240808037033e172c332403781fa10841ef8007072a011c5cd806c804b007c344807f000e009442080c5019203b2012c089011a00fc08080fd07be001c8a785a7084200749bc8181004a2e6c007c095006e1224007805d0b6d00de04d81ed098a0174047881b006d026e109800f011e206c031900c812b0ae4268408f80ba0f741fd848910363a3475781ed18d10096044800712e23b54012401f808e0f7c003801f0fb101d603f80ab03fe0dbc45a406f8b92294a01fc3df0aba0d6437f8087020e00fc028c09723c100fe2ad83df06b200fc039802b0aba021c51580510e820404263807500de01fc1ca83df000e020c458807d808e01b203ac10107be156c01f83590aba1bfc0838073005601d47628f3d086e069c75394410132038203ac0752266068c836807b810a510203ac3f9036244aa01fc03f06b101ce1ef808d0075008e01180c301b501c602384e080df117c1eb83fb225101b61898207024101ae1f28f4080cf4af4259846d1e5901963f0880910064b02017c099011200ba01fc05b163900ee01c8233007604ec730403b807208cc470803b055a0ac4202806700fa00fc3c0936b0dfa023c25c403f84662384156807d007e0126385818b0976045c06e403f8466035402880ac807700e411980b3018e04ec1ba80cd0d4d00e6042802e806f018c8594035806e200401f4033902a0012017c0a10066026c04a80cb006a039401c800701fe04049be93792922244c175802f02de1bf4026826d05d212f4024803b036a32641938ca6807716cc0038913009a1c24080802f05d200ec91f82db083900ee22d803a80930ba406f8cc9195a328c1268325292500e60508035007201ec24580cf00662bec3b48168807326dc01ac0c105b6028401980cb009201c40038b330072124c01a4039a4b2493c1ee87dc806b032c5998071000e012401a80a100d604d42418039252e0a340e34039806a032c599806b026a120c02480710202019405080ff0502001c0c680630e2201b40378cc30072317c146823e80df088c2908cc5000a546404e406380c637d2036c04900d6032c599813500e2001c37d80470fb101ae03a807080d301bc2418073044602a466183a106620c6c682895705d1018e11180a8809301240348035014200cc06084930142121c03682bf088a33146f883e11246368a024c0c1012a028404d806900e201d4065804900c6001c026908f01ce00d424180e500d5039e1468273013a478c39f89ba81cb0284127406b81421114662406380d200d4065807100ea012424181010142001c0198063000a0304023806b04be02742498c9880d700cc2cb806b0dfa1bfc3a18b23083a0a349418fa1258a0b3c2d78174813b09fc14681d680c70304599404982020284019809b026a488c599908f11c212f4024808705d2018c3a0809d050e325c91440178792005a017c02f002d038e1b1801681c3132c00b40dd83be005a00fc01f002d036e151801681b30e1c00b40d78382005a06ac167002d034e19f801681a30a2400b4025804a005a067c8e9002d033614a80168197279c00b40c987a2005a063c66f002d0316548801681830ee400b40bf9216005a05ed093002d02ee51680168173572400b40b7a5be005a059d037002d02c60608016815b4eb400b40aba876005a04fd3c3002d026635d8016812f1b6c00b40938cae005a046c65d002d022632d8016810f1a6400b40858d7a005a041c6bf002d0206372801680ff1b8c00b407b8dbe005a03cc6dd002d01de34f801680eb005c050813c80e733146fa8331065634246a783c326c101c6373801680db11146f34069802e279c050803300d201b4474925708a6))) (q (ReplayFast.packedGroup 6 0x2007c00b01fe00142d4800d00121e840078021102a48547c490010e52029c290803d0b5612c2007c03f0f42003401a800d004a003a005c00d002e00440048103003a002c01280128017002c00c40138012040c00e8011002608ca00ec00500120f7c01481190e0e2a2c02740138022005c0028087001a00241ef8097011a024c00a802b0232010c0c082d30d12202c40d85cb0aa5004600b800d00221cdc39e80148023005c0048103001a0f7c00384bd00260044545894b0e0e00b400ac033001e0072008c3df097a004400a85cf000a0034003804f163a008c0c481950062009c38883670091009e1ef85cf000a12f40088023002a013c0ca8087004d00c61ef8195000a021c0398027817e060a011c08700a1005e0048103000a0f7c00380451526008c3c2808b00e600ac00b88e10062173c01382e911c2021c04285dd0d1247fc2e38059095500c61ef8a93000a021c00384b727ae2d7404294b8802f001c02280230f0a00241ef8071002d008e0038031008a002408183df00460c5415688e1002e1cfc0134023808a002408183df000e4f5c013801711c212f4ae18011007615c200bc00d05a6008402a4005800e005c0188005000e0f7c026802d002d001600b83df000a12e400380230072011c9229217244a0f9477f80ff2102400c24989730081011e01c800d00460f7c00284b9002e0024003880124323e2c913910b0a420f9478090810926482c243815f057e377c8b8802c8073003440a800d101600e2020c55f02bd00e601183df000a12e400b8009000e4b249528faf22820f947a580ff2102409c249927700d20a7c15291f9147246c201ac035102a202c0204023802e00244db8c490205005e00680170072008c022803380a6003c91f402380720f7c00284b9001a008c0198134804700e400b83df000a12e4006802300a6011c02ac8151e8a4a841f292c080a7003c40592f0808f008c1ef8005097200e400688150001008e03c83df000a12e401c8017001a002491f8f89242a0b4c91191070a4203fc36690010046014c85281ed18f20afc63d85a300ae232463f4023802e03fc800800d007248fc00786cd00123e241ef8005097248542909107012e01e43449049008e42940f68c79057e31ec0448022808f070c0114039802e0f7c00284b9001a001c02680270072490490a802905a6488c09a910701fe01e404b90010abe011c02986890f2a288a029c1c30c16046c06c404785c210840f6821f044631e201cc00707be01340148005004e005c1ef84b9001a001c585880b09124b0c95183db07ca4b8c7a38079012e03fc01c874904221f4c3ca8689229e0b5c210821f0446027c62f4039801a202c00b8005004e4b0c1ef84b925460f947a380ff07b64b8c04b80791616122400387d70fb21c3c3ca868900ea453c16b821f0446317c61a8971064e30fa00bc3df000a12e4006800700421e840268017004f0f7c00383710e920242010c00d0042009c000804510360172013c80f00190086006800f001a007640d88052489005e40d8805248a2b0c90c845d07ba3c044899226801f200440a880f24810016004808500ca0f7c00b801b2092001c9eb80f5001e038c013801d00f20114002401d800e4f5c007801701ea0f7c00d904901c6009c00e8479010a1c040048039000a040ca3f8435085e008430485a680732f4c8cd4027803a11e40428701091647c405d8689085e0cd42d3947f292218241194017800e005c3a483df1599005e00393d7095a25c4007800d0062005c16981810912080200bc4ad000a002400b81c90159005e256800500f2002404286ff07be199453b80da800b003c00393d70f0200241ef8031046600e4102802b12e201f40388004801f0f7c063400d804e003402a800907be001c0228047001e00ac029804b16661b3425e8741010a02b40a889bf2882005c070405380120f7c013806d0012040c02383df004e238402a800700a60ab415882b7062a0ecc9eb85cf0329014e0238055008a007c25580090206001c013800f00560f7c47082e90116014c2648e6123fe01660cd841c80a7002408180550116011c022801f0956001c013800f00560f7c47082e9072a014c0c4819b0832216c20e40538012040c02a83df152601ec013c055000e00c402a801f000e00241ef80a9001a011402c8001004e014c2448061090e481a029c05300be019a013c055000e00241ef80a9001a007c013804500b21b3400080ff039a00ac031805300ce0f7487f8f651f9a01ac87a915f052e0bbc57290de80d74c9c17b827712a225d4877406380aa007c00383df001a011402c8001072a01f43a48acc80b300c4035404780aa00fe0038030804f009c02a8007007e1b340188232807f0154003803e804f011402a400d87be001c05483951bda14340068c690d72076402a87df0ad6011c02280271bf60afc2b089db13ba23b40378059011a00ac18b824703ea355443480c880b302a46fa80630d261654737899c804f001c1ca804700aa01bc013805927ad009e003808900560e54006805507be02a46f6850d0fbe15ac6348923004e0f341238d5480df001c1ca800d008e015401fc045006200fa022c0090089011e1ef804700de016c730406f801202b2023c05500120f7c08c80470f860e5c007404787be23841ca80071bf6) (q (ReplayFast.packedGroup 2 0x3400483df000e002c00089b7005204642d9802f009a024c01b87088003002c0028087001a0f7c003800113d2012c8478073097a1c0437e805b002a4f5c04280e300fe21e401183df009612f407f800508ee006c05a819d014500060068001003e00d4003800d00060052000c00f001600241ef800700e2) (ReplayFast.packedGroup 0 0x85000201dc0404001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40908 : (runProg 6 (evenMask 217) (s40908,get4 s40908 0) p40908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h60 h64 h72 h78 h80 h88 h100 h103 h124 h127
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s40908 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z2842 64),(R Z7112 u88 88),(R u1 Z3 1)⟩,⟨(R (R Z773 u77 77) u80 80),Z3724,(R Z7634 u88 88),(R (R Z773 u77 77) u80 80)⟩,⟨Z1444,Z5010,Z1444,Z1444⟩,⟨Z2212,Z5745,Z2212,Z2212⟩⟩,⟨⟨(R u65 Z130 65),(R u60 Z3056 60),Z7307,(R u65 Z130 65)⟩,⟨Z1001,Z4080,Z7734,Z1001⟩,⟨Z1620,(R Z5287 u103 103),Z1620,Z1620⟩,⟨(R u109 Z2315 109),Z6726,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u72 Z392 72),Z3363,(R (R Z7425 u80 80) u88 88),(R u72 Z392 72)⟩,⟨Z1165,Z4471,Z1165,Z1165⟩,⟨Z1836,Z5452,Z1836,Z1836⟩,⟨(R u113 Z2508 113),(R Z6825 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z559,Z3568,Z7526,Z559⟩,⟨Z1350,Z4696,Z1350,Z1350⟩,⟨(R Z2053 u8 8),Z5603,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2677 u100 100),(R Z6972 u88 88),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2863,Z7155,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3792,(R Z7653 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1473 29),Z5052,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,Z5800,Z2236,Z2236⟩⟩,⟨⟨(R u72 Z184 72),(R u60 Z3072 60),(R Z7335 u88 88),(R u72 Z184 72)⟩,⟨Z1029,Z4219,Z7754,Z1029⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5322,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2360 109),Z6755,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z469,Z3417,(R Z7447 u80 80),Z469⟩,⟨Z1200,Z4528,Z1200,Z1200⟩,⟨Z1943,Z5479,Z1943,Z1943⟩,⟨(R u49 Z2524 49),Z6844,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z575,Z3595,Z7547,Z575⟩,⟨Z1381,Z4937,Z1381,Z1381⟩,⟨(R u109 Z2116 109),(R Z5655 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2734,Z7003,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2933 113),(R Z7203 u88 88),(R u1 Z44 1)⟩,⟨Z933,Z3825,(R Z7674 u88 88),Z933⟩,⟨(R u29 Z1505 29),Z5230,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2253,Z5864,Z2253,Z2253⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7367,(R (R Z273 u8 8) u14 14)⟩,⟨(R u93 Z1083 93),Z4298,Z7782,(R u93 Z1083 93)⟩,⟨Z1763,(R Z5363 u100 100),Z1763,Z1763⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6784 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z501,Z3488,(R Z7479 u80 80),Z501⟩,⟨(R Z1227 u8 8),(R Z4572 u100 100),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1968,(R Z5522 u100 100),Z1968,Z1968⟩,⟨(R u113 Z2556 113),Z6865,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z599,Z3647,(R Z7572 u88 88),Z599⟩,⟨Z1406,Z4967,Z1406,Z1406⟩,⟨Z2160,Z5689,Z2160,Z2160⟩,⟨Z2771,Z7063,Z2771,Z2771⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2994 u124 124),Z7251,(R u1 Z92 1)⟩,⟨Z984,Z3881,Z7702,Z984⟩,⟨(R u29 Z1556 29),(R Z5260 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2290 u100 100),Z6369,(R Z2290 u100 100),(R Z2290 u100 100)⟩⟩,⟨⟨Z315,Z3319,(R Z7402 u80 80),Z315⟩,⟨Z1138,Z4378,Z7818,Z1138⟩,⟨Z1820,(R Z5393 u103 103),Z1820,Z1820⟩,⟨(R Z2483 u80 80),(R Z6806 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z537,Z3531,(R Z7505 u88 88),Z537⟩,⟨Z1323,(R Z4636 u103 103),Z1323,Z1323⟩,⟨Z1998,(R Z5561 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2605 113),(R Z6932 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z3686,Z7598,(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u60 Z1422 60),Z4986,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2181,Z5720,Z2181,Z2181⟩,⟨Z2797,Z7086,Z2797,Z2797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2847,Z7121,(R u1 Z7 1)⟩,⟨Z784,Z3735,(R Z7638 u88 88),Z784⟩,⟨Z1451,(R Z5016 u100 100),Z1451,Z1451⟩,⟨Z2218,(R (R Z5762 u100 100) u103 103),Z2218,Z2218⟩⟩,⟨⟨(R Z162 u8 8),(R u60 Z3060 60),Z7311,(R Z162 u8 8)⟩,⟨Z1005,Z4095,Z7738,Z1005⟩,⟨(R u64 Z1626 64),Z5294,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6735,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3372,(R (R Z7429 u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1172,Z4498,Z1172,Z1172⟩,⟨Z1840,Z5457,Z1840,Z1840⟩,⟨(R u113 Z2512 113),Z6830,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z563,Z3574,Z7533,Z563⟩,⟨Z1356,Z4714,Z1356,Z1356⟩,⟨Z2070,(R Z5612 u100 100),Z2070,Z2070⟩,⟨Z2681,(R Z6976 u88 88),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2878,Z7164,(R u65 Z31 65)⟩,⟨Z905,Z3799,(R Z7657 u88 88),Z905⟩,⟨(R u29 Z1483 29),(R Z5198 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2240,Z5812,Z2240,Z2240⟩⟩,⟨⟨Z218,Z3158,(R Z7340 u88 88),Z218⟩,⟨(R Z1036 u88 88),Z4232,Z7761,(R Z1036 u88 88)⟩,⟨Z1723,(R Z5330 u100 100),Z1723,Z1723⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6759,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z483,Z3434,(R Z7454 u80 80),Z483⟩,⟨Z1206,Z4534,Z1206,Z1206⟩,⟨Z1949,Z5492,Z1949,Z1949⟩,⟨(R u49 Z2528 49),Z6850,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z579,Z3615,Z7552,Z579⟩,⟨Z1385,Z4941,Z1385,Z1385⟩,⟨Z2136,Z5659,Z2136,Z2136⟩,⟨Z2750,Z7016,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z2957 60),Z7207,(R u65 Z64 65)⟩,⟨Z954,Z3854,(R Z7680 u88 88),Z954⟩,⟨(R u93 Z1528 93),(R Z5237 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2257,Z6255,Z2257,Z2257⟩⟩,⟨⟨(R u78 Z282 78),(R u64 (R u60 Z3275 60) 64),Z7379,(R u78 Z282 78)⟩,⟨Z1106,Z4327,Z7787,Z1106⟩,⟨Z1773,Z5369,Z1773,Z1773⟩,⟨(R u64 Z2445 64),(R Z6790 u80 80),(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z509,Z3495,Z7490,Z509⟩,⟨(R u29 Z1267 29),Z4602,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1973,(R Z5532 u100 100),Z1973,Z1973⟩,⟨(R u49 Z2576 49),Z6871,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z606,Z3653,Z7579,Z606⟩,⟨Z1410,(R Z4971 u103 103),Z1410,Z1410⟩,⟨Z2165,Z5700,Z2165,Z2165⟩,⟨Z2775,(R (R Z7070 u80 80) u88 88),Z2775,Z2775⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2999,Z7260,(R u1 Z102 1)⟩,⟨Z989,Z4057,Z7712,Z989⟩,⟨(R u93 Z1580 93),Z5264,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6483 u88 88),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩⟩,⟨⟨(R Z322 u8 8),Z3325,(R Z7406 u80 80),(R Z322 u8 8)⟩,⟨(R Z1144 u88 88),Z4403,Z7823,(R Z1144 u88 88)⟩,⟨Z1824,Z5408,Z1824,Z1824⟩,⟨(R (R Z2487 u80 80) u128 128),Z6810,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z542,Z3539,(R Z7509 u88 88),Z542⟩,⟨Z1330,Z4655,Z1330,Z1330⟩,⟨Z2003,Z5579,Z2003,Z2003⟩,⟨(R u113 Z2615 113),(R Z6940 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z3696,Z7605,(R u78 (R Z722 u77 77) 78)⟩,⟨(R u60 Z1426 60),Z4993,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2185,(R Z5726 u103 103),Z2185,Z2185⟩,⟨(R Z2811 u63 63),Z7090,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2852,Z7131,(R u65 Z19 65)⟩,⟨(R (R Z799 u8 8) u14 14),Z3741,(R Z7644 u88 88),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1461 u124 124),Z5024,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2222,(R Z5770 u100 100),Z2222,Z2222⟩⟩,⟨⟨(R Z166 u8 8),(R u64 (R u60 Z3064 60) 64),Z7315,(R Z166 u8 8)⟩,⟨Z1009,Z4104,Z7744,Z1009⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5305,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2332 45),Z6742,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3378,(R Z7436 u80 80),(R u1 Z408 1)⟩,⟨Z1190,(R Z4516 u100 100),Z1190,Z1190⟩,⟨(R u109 Z1905 109),Z5462,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2516 113),Z6834,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z567,Z3579,Z7537,Z567⟩,⟨Z1360,Z4923,Z1360,Z1360⟩,⟨(R (R Z2077 u100 100) u103 103),Z5636,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2705,Z6989,Z2705,Z2705⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z2890 u88 88) u128 128),Z7174,(R u1 Z36 1)⟩,⟨Z920,Z3810,(R Z7663 u88 88),Z920⟩,⟨(R u93 Z1489 93),Z5204,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2245 60),(R Z5833 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3205 u125 125) u128 128),Z7351,(R u65 Z232 65)⟩,⟨(R Z1041 u88 88),Z4239,Z7771,(R Z1041 u88 88)⟩,⟨Z1737,Z5341,Z1737,Z1737⟩,⟨(R u45 Z2384 45),Z6772,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u78 Z491 78),Z3463,(R Z7461 u80 80),(R u78 Z491 78)⟩,⟨Z1214,Z4539,Z1214,Z1214⟩,⟨Z1957,Z5499,Z1957,Z1957⟩,⟨(R u49 Z2532 49),Z6856,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z583,Z3633,Z7557,Z583⟩,⟨Z1393,Z4946,Z1393,Z1393⟩,⟨Z2151,(R Z5667 u100 100),Z2151,Z2151⟩,⟨Z2757,Z7028,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2965,(R Z7215 u88 88),(R u65 Z68 65)⟩,⟨Z962,Z3866,Z7691,Z962⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5247,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u60 Z2261 60),(R (R Z6301 u80 80) u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R u64 Z3279 64),Z7384,(R u78 (R u72 Z287 72) 78)⟩,⟨Z1114,Z4343,Z7794,Z1114⟩,⟨Z1789,(R Z5375 u100 100),Z1789,Z1789⟩,⟨(R u64 Z2452 64),Z6796,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z522,Z3501,Z7494,Z522⟩,⟨(R u93 Z1292 93),Z4607,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1978,Z5536,Z1978,Z1978⟩,⟨(R u49 Z2588 49),Z6878,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3674,Z7583,(R Z613 u80 80)⟩,⟨Z1414,Z4975,Z1414,Z1414⟩,⟨Z2173,(R Z5710 u100 100),Z2173,Z2173⟩,⟨Z2780,(R Z7075 u80 80),Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3038 127),Z7278,(R u65 Z116 65)⟩,⟨Z993,Z4066,Z7718,Z993⟩,⟨(R u93 Z1590 93),(R Z5271 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2302 45),Z6559,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u72 Z329 72),Z3339,(R (R Z7411 u80 80) u88 88),(R u72 Z329 72)⟩,⟨Z1149,Z4422,Z7833,Z1149⟩,⟨Z1828,Z5434,Z1828,Z1828⟩,⟨(R u49 Z2494 49),Z6815,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z546,Z3545,Z7514,Z546⟩,⟨Z1337,Z4668,Z1337,Z1337⟩,⟨Z2033,(R Z5590 u103 103),Z2033,Z2033⟩,⟨(R u60 Z2645 60),Z6950,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z746,Z3710,Z7614,Z746⟩,⟨Z1430,Z4998,Z1430,Z1430⟩,⟨Z2189,Z5732,Z2189,Z2189⟩,⟨(R u127 Z2818 127),(R Z7095 u88 88),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z2857 64),Z7140,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3763,(R Z7648 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1465 u124 124),Z5037,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2229,(R Z5784 u100 100),Z2229,Z2229⟩⟩,⟨⟨Z175,(R u60 Z3068 60),(R Z7320 u88 88),Z175⟩,⟨Z1019,Z4195,Z7749,Z1019⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5316,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2356 109),(R Z6749 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3386,(R Z7441 u80 80),(R u65 Z446 65)⟩,⟨(R Z1196 u88 88),(R Z4523 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1925,(R Z5469 u100 100),Z1925,Z1925⟩,⟨(R u113 Z2520 113),Z6840,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z571,Z3589,Z7542,Z571⟩,⟨Z1374,(R Z4927 u100 100),Z1374,Z1374⟩,⟨(R u45 Z2096 45),Z5645,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2719 113),Z6996,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u49 Z2895 49),(R Z7191 u80 80),(R u1 Z40 1)⟩,⟨Z927,Z3818,(R Z7668 u88 88),Z927⟩,⟨Z1500,Z5218,Z1500,Z1500⟩,⟨Z2249,Z5848,Z2249,Z2249⟩⟩,⟨⟨Z247,(R Z3209 u125 125),Z7357,Z247⟩,⟨(R u93 Z1070 93),(R Z4276 u100 100),Z7776,(R u93 Z1070 93)⟩,⟨(R Z1759 u100 100),Z5350,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u45 Z2397 45),(R Z6780 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u78 Z497 78),Z3469,(R Z7471 u80 80),(R u78 Z497 78)⟩,⟨Z1223,Z4548,Z1223,Z1223⟩,⟨Z1963,Z5516,Z1963,Z1963⟩,⟨(R u113 Z2552 113),Z6860,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z590,Z3641,(R Z7568 u88 88),Z590⟩,⟨Z1400,(R Z4956 u100 100),Z1400,Z1400⟩,⟨Z2156,Z5676,Z2156,Z2156⟩,⟨Z2763,Z7055,Z2763,Z2763⟩⟩⟩,⟨⟨⟨Z88,Z2990,(R Z7235 u88 88),Z88⟩,⟨Z970,Z3875,Z7698,Z970⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5253,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2272,(R Z6313 u80 80),Z2272,Z2272⟩⟩,⟨⟨(R u78 Z291 78),(R u64 (R u60 Z3283 60) 64),(R Z7398 u80 80),(R u78 Z291 78)⟩,⟨Z1120,Z4356,Z7800,Z1120⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5382 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2457,Z6800,Z2457,Z2457⟩⟩,⟨⟨Z531,Z3508,(R Z7501 u88 88),Z531⟩,⟨Z1309,(R Z4623 u103 103),Z1309,Z1309⟩,⟨Z1987,(R Z5546 u100 100),Z1987,Z1987⟩,⟨Z2600,Z6894,Z2600,Z2600⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3680,Z7591,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1418,(R Z4981 u100 100),Z1418,Z1418⟩,⟨Z2177,(R Z5715 u100 100),Z2177,Z2177⟩,⟨Z2784,Z7082,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3049 u124 124),(R (R Z7295 u80 80) u88 88),(R u65 Z126 65)⟩,⟨Z997,Z4074,Z7724,Z997⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5277 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2308 45),Z6681,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3355,(R Z7418 u80 80),(R Z352 u103 103)⟩,⟨Z1155,Z4451,Z7844,Z1155⟩,⟨Z1832,Z5439,Z1832,Z1832⟩,⟨(R u49 Z2499 49),(R Z6821 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z551,Z3550,Z7522,Z551⟩,⟨Z1345,Z4680,Z1345,Z1345⟩,⟨Z2041,Z5599,Z2041,Z2041⟩,⟨Z2661,Z6956,Z2661,Z2661⟩⟩,⟨⟨Z767,Z3718,Z7623,Z767⟩,⟨Z1434,Z5005,Z1434,Z1434⟩,⟨Z2204,Z5738,Z2204,Z2204⟩,⟨(R u127 Z2831 127),(R Z7108 u88 88),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2844,(R Z7113 u88 88),(R u1 Z4 1)⟩,⟨(R (R Z774 u77 77) u80 80),Z3725,(R Z7635 u88 88),(R (R Z774 u77 77) u80 80)⟩,⟨Z1445,(R (R Z5013 u100 100) u103 103),Z1445,Z1445⟩,⟨Z2213,Z5748,Z2213,Z2213⟩⟩,⟨⟨Z139,(R u64 (R u60 Z3057 60) 64),(R Z7308 u88 88),Z139⟩,⟨Z1002,(R Z4084 u100 100),Z7735,Z1002⟩,⟨Z1623,(R Z5288 u103 103),Z1623,Z1623⟩,⟨(R u109 Z2318 109),Z6728,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3366,(R (R Z7426 u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1167,Z4487,Z1167,Z1167⟩,⟨Z1837,(R Z5454 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2509 113),(R Z6826 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z560,Z3569,Z7528,Z560⟩,⟨Z1353,Z4702,Z1353,Z1353⟩,⟨(R Z2054 u8 8),Z5604,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6973 u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2867,Z7158,(R u65 Z28 65)⟩,⟨Z883,Z3793,(R Z7654 u88 88),Z883⟩,⟨(R u29 Z1476 29),Z5193,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2237,Z5803,Z2237,Z2237⟩⟩,⟨⟨(R Z191 u100 100),(R u60 Z3076 60),(R Z7336 u88 88),(R Z191 u100 100)⟩,⟨Z1030,(R Z4222 u103 103),Z7755,Z1030⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5323,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2361 109),Z6756,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z475,Z3422,(R Z7448 u80 80),Z475⟩,⟨Z1202,Z4531,Z1202,Z1202⟩,⟨Z1945,(R Z5483 u103 103),Z1945,Z1945⟩,⟨(R u49 Z2525 49),Z6845,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z576,Z3596,Z7548,Z576⟩,⟨Z1382,Z4938,Z1382,Z1382⟩,⟨(R u109 Z2121 109),Z5656,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2738,Z7004,Z2738,Z2738⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2934 113),Z7204,(R u1 Z45 1)⟩,⟨Z934,Z3827,(R Z7675 u88 88),Z934⟩,⟨(R u29 Z1507 29),Z5231,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2254 60),(R Z6043 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7370,(R u78 (R u72 Z275 72) 78)⟩,⟨Z1091,Z4306,Z7783,Z1091⟩,⟨Z1765,Z5364,Z1765,Z1765⟩,⟨(R u109 Z2421 109),(R Z6786 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u78 Z502 78),Z3489,(R Z7480 u80 80),(R u78 Z502 78)⟩,⟨Z1254,(R Z4583 u100 100),Z1254,Z1254⟩,⟨Z1969,Z5523,Z1969,Z1969⟩,⟨(R u113 Z2557 113),Z6866,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z600,Z3649,(R Z7573 u88 88),Z600⟩,⟨Z1407,Z4968,Z1407,Z1407⟩,⟨Z2161,Z5693,Z2161,Z2161⟩,⟨Z2772,Z7064,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z2995 u124 124),Z7252,(R u1 Z99 1)⟩,⟨Z985,Z3887,Z7705,Z985⟩,⟨(R u29 Z1564 29),Z5261,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2291 u124 124),Z6371,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z316,Z3320,(R Z7403 u80 80),Z316⟩,⟨Z1140,Z4379,Z7819,Z1140⟩,⟨Z1821,Z5398,Z1821,Z1821⟩,⟨(R (R Z2484 u80 80) u128 128),Z6807,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z538,Z3533,(R Z7506 u88 88),Z538⟩,⟨Z1325,(R Z4643 u103 103),Z1325,Z1325⟩,⟨Z1999,Z5567,Z1999,Z1999⟩,⟨(R u113 Z2612 113),(R (R Z6934 u80 80) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z3688,Z7599,(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u60 Z1423 60),Z4987,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2182,Z5721,Z2182,Z2182⟩,⟨Z2803,Z7087,Z2803,Z2803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z2849 64),Z7123,(R u1 Z8 1)⟩,⟨Z787,Z3737,(R Z7639 u88 88),Z787⟩,⟨Z1453,(R Z5017 u100 100),Z1453,Z1453⟩,⟨Z2219,(R (R Z5763 u100 100) u103 103),Z2219,Z2219⟩⟩,⟨⟨(R Z163 u8 8),(R u60 Z3061 60),Z7312,(R Z163 u8 8)⟩,⟨Z1006,Z4099,Z7741,Z1006⟩,⟨Z1627,Z5296,Z1627,Z1627⟩,⟨Z2329,(R Z6736 u88 88),Z2329,Z2329⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3373,(R (R Z7430 u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1174,Z4507,Z1174,Z1174⟩,⟨Z1871,Z5458,Z1871,Z1871⟩,⟨(R u113 Z2513 113),Z6831,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z564,Z3575,Z7534,Z564⟩,⟨Z1357,Z4715,Z1357,Z1357⟩,⟨(R u72 Z2071 72),Z5620,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u49 Z2682 49),(R Z6978 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2887 u128 128),Z7165,(R u65 Z32 65)⟩,⟨Z906,Z3800,(R Z7658 u88 88),Z906⟩,⟨(R u93 Z1484 93),(R Z5200 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,(R Z5823 u103 103),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z221 65),(R u64 Z3169 64),Z7344,(R u65 Z221 65)⟩,⟨(R Z1037 u88 88),Z4234,Z7763,(R Z1037 u88 88)⟩,⟨Z1725,Z5335,Z1725,Z1725⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6760,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u78 Z486 78),Z3439,(R Z7455 u80 80),(R u78 Z486 78)⟩,⟨Z1208,Z4535,Z1208,Z1208⟩,⟨Z1951,Z5494,Z1951,Z1951⟩,⟨(R u49 Z2529 49),Z6851,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z580,Z3619,Z7553,Z580⟩,⟨Z1388,(R Z4942 u100 100),Z1388,Z1388⟩,⟨Z2145,Z5661,Z2145,Z2145⟩,⟨Z2754,Z7017,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 Z2958 60),Z7208,(R u65 Z65 65)⟩,⟨Z957,Z3857,Z7688,Z957⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5239 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u60 Z2258 60),Z6265,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R u64 (R u60 Z3276 60) 64),Z7380,(R u78 (R u72 Z284 72) 78)⟩,⟨Z1107,Z4328,Z7788,Z1107⟩,⟨Z1782,Z5371,Z1782,Z1782⟩,⟨(R u64 Z2447 64),Z6793,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z512,Z3496,Z7491,Z512⟩,⟨(R u93 Z1281 93),Z4603,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5533,Z1974,Z1974⟩,⟨(R u49 Z2578 49),Z6874,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z607,Z3654,Z7580,Z607⟩,⟨Z1411,Z4972,Z1411,Z1411⟩,⟨Z2166,Z5703,Z2166,Z2166⟩,⟨Z2776,(R Z7071 u80 80),Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u60 Z3009 60),Z7262,(R u1 Z103 1)⟩,⟨Z990,Z4059,Z7713,Z990⟩,⟨(R u93 Z1581 93),Z5266,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2297 45),Z6501,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z323 u8 8),Z3328,(R Z7407 u80 80),(R Z323 u8 8)⟩,⟨(R Z1145 u88 88),Z4404,Z7824,(R Z1145 u88 88)⟩,⟨Z1825,Z5410,Z1825,Z1825⟩,⟨(R u49 Z2490 49),Z6811,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z543,Z3540,(R Z7510 u88 88),Z543⟩,⟨Z1332,Z4656,Z1332,Z1332⟩,⟨Z2030,Z5582,Z2030,Z2030⟩,⟨(R u113 Z2616 113),(R Z6941 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z724,Z3704,Z7607,Z724⟩,⟨Z1427,(R Z4994 u103 103),Z1427,Z1427⟩,⟨Z2186,(R Z5727 u103 103),Z2186,Z2186⟩,⟨(R Z2812 u63 63),Z7091,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2853,Z7132,(R u65 Z20 65)⟩,⟨(R Z802 u8 8),Z3756,(R Z7645 u88 88),(R Z802 u8 8)⟩,⟨(R Z1462 u124 124),(R Z5031 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2223,(R Z5774 u100 100),Z2223,Z2223⟩⟩,⟨⟨(R Z167 u8 8),(R u64 (R u60 Z3065 60) 64),Z7316,(R Z167 u8 8)⟩,⟨Z1014,Z4107,Z7745,Z1014⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5308,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2334 45),Z6743,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3382,(R Z7437 u80 80),(R u65 Z434 65)⟩,⟨Z1192,Z4518,Z1192,Z1192⟩,⟨(R u109 Z1906 109),(R Z5464 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2517 113),Z6835,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z568,Z3581,Z7539,Z568⟩,⟨Z1368,Z4924,Z1368,Z1368⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨(R u113 Z2708 113),Z6992,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z2891 u88 88) u128 128),Z7181,(R u1 Z37 1)⟩,⟨Z923,Z3811,(R Z7664 u88 88),Z923⟩,⟨(R u93 Z1490 93),Z5211,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2246,Z5838,Z2246,Z2246⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3206 u125 125) u128 128),Z7353,(R u65 Z233 65)⟩,⟨Z1042,Z4240,Z7772,Z1042⟩,⟨Z1755,(R Z5342 u100 100),Z1755,Z1755⟩,⟨(R u45 Z2386 45),Z6773,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u78 Z492 78),Z3464,(R Z7468 u80 80),(R u78 Z492 78)⟩,⟨Z1216,Z4540,Z1216,Z1216⟩,⟨Z1960,Z5501,Z1960,Z1960⟩,⟨(R u113 Z2549 113),Z6857,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z584,Z3635,Z7558,Z584⟩,⟨Z1394,Z4947,Z1394,Z1394⟩,⟨Z2152,(R Z5668 u100 100),Z2152,Z2152⟩,⟨Z2758,Z7029,Z2758,Z2758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2978,Z7222,(R u65 Z69 65)⟩,⟨Z967,Z3868,Z7692,Z967⟩,⟨(R u93 Z1533 93),(R Z5248 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2262 60),(R (R Z6303 u80 80) u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R u64 Z3280 64),Z7386,(R u78 (R u72 Z288 72) 78)⟩,⟨Z1116,Z4350,Z7797,Z1116⟩,⟨Z1791,(R Z5376 u100 100),Z1791,Z1791⟩,⟨Z2453,Z6797,Z2453,Z2453⟩⟩,⟨⟨Z524,Z3503,Z7495,Z524⟩,⟨(R u93 Z1293 93),Z4614,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1982,Z5537,Z1982,Z1982⟩,⟨(R u49 Z2589 49),(R Z6886 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z614 u80 80),Z3675,Z7588,(R Z614 u80 80)⟩,⟨Z1415,Z4977,Z1415,Z1415⟩,⟨Z2174,(R Z5711 u100 100),Z2174,Z2174⟩,⟨Z2781,(R Z7076 u80 80),Z2781,Z2781⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3042 127),Z7279,(R u65 Z117 65)⟩,⟨Z994,Z4068,Z7720,Z994⟩,⟨(R u93 Z1591 93),(R Z5272 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2304 45),Z6571,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u72 Z331 72),Z3351,(R Z7412 u80 80),(R u72 Z331 72)⟩,⟨Z1151,Z4426,Z7834,Z1151⟩,⟨Z1829,(R Z5435 u103 103),Z1829,Z1829⟩,⟨(R u49 Z2495 49),(R Z6818 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z547,Z3546,Z7515,Z547⟩,⟨Z1341,Z4675,Z1341,Z1341⟩,⟨Z2035,Z5593,Z2035,Z2035⟩,⟨(R u60 Z2646 60),Z6951,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z747,Z3712,Z7615,Z747⟩,⟨(R u60 Z1431 60),(R Z5002 u100 100),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2197,Z5733,Z2197,Z2197⟩,⟨Z2820,Z7100,Z2820,Z2820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z2858 64),Z7152,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3767,(R Z7649 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1469 29),Z5042,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2231,(R Z5791 u103 103),Z2231,Z2231⟩⟩,⟨⟨(R u72 Z178 72),(R u64 (R u60 Z3069 60) 64),Z7327,(R u72 Z178 72)⟩,⟨Z1023,Z4198,Z7750,Z1023⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5317 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2357 109),Z6750,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3388,(R Z7444 u80 80),(R u65 Z447 65)⟩,⟨(R Z1197 u88 88),(R Z4524 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1935,Z5474,Z1935,Z1935⟩,⟨(R u113 Z2521 113),Z6841,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z572,Z3591,Z7543,Z572⟩,⟨Z1375,(R Z4929 u103 103),Z1375,Z1375⟩,⟨Z2107,Z5648,Z2107,Z2107⟩,⟨(R u113 Z2720 113),Z6998,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u113 Z2921 113),(R Z7195 u80 80),(R u1 Z41 1)⟩,⟨Z930,Z3821,(R Z7669 u88 88),Z930⟩,⟨(R u29 Z1501 29),Z5220,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2250 60),Z5853,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R u127 Z3254 127),Z7363,(R (R Z268 u8 8) u14 14)⟩,⟨(R u93 Z1076 93),Z4294,Z7777,(R u93 Z1076 93)⟩,⟨(R Z1760 u100 100),Z5352,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u109 Z2409 109),(R (R Z6781 u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u78 Z498 78),Z3470,(R Z7474 u80 80),(R u78 Z498 78)⟩,⟨(R Z1224 u8 8),(R (R Z4560 u100 100) u103 103),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1964,Z5517,Z1964,Z1964⟩,⟨(R u113 Z2553 113),Z6861,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z593,Z3642,(R Z7569 u88 88),Z593⟩,⟨Z1401,Z4957,Z1401,Z1401⟩,⟨Z2157,(R Z5682 u103 103),Z2157,Z2157⟩,⟨Z2764,Z7058,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2991,Z7241,(R u1 Z89 1)⟩,⟨Z979,Z3876,Z7699,Z979⟩,⟨Z1553,Z5254,Z1553,Z1553⟩,⟨Z2275,(R Z6315 u80 80),Z2275,Z2275⟩⟩,⟨⟨(R u78 Z293 78),(R u64 Z3284 64),(R (R Z7399 u80 80) u88 88),(R u78 Z293 78)⟩,⟨Z1121,Z4362,Z7808,Z1121⟩,⟨(R Z1815 u100 100),Z5385,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2466,Z6801,Z2466,Z2466⟩⟩,⟨⟨Z533,Z3527,(R Z7502 u88 88),Z533⟩,⟨Z1315,(R Z4630 u103 103),Z1315,Z1315⟩,⟨Z1989,(R Z5547 u100 100),Z1989,Z1989⟩,⟨(R u113 Z2602 113),Z6895,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3682,Z7592,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1419,Z4982,Z1419,Z1419⟩,⟨Z2178,(R Z5717 u103 103),Z2178,Z2178⟩,⟨Z2785,(R Z7083 u88 88),Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 (R u60 Z3053 60) 64),(R Z7296 u80 80),(R u65 Z127 65)⟩,⟨Z998,Z4075,Z7725,Z998⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5279,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2312 45),Z6683,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u72 Z380 72),Z3357,(R Z7419 u80 80),(R u72 Z380 72)⟩,⟨Z1156,Z4455,Z7846,Z1156⟩,⟨Z1833,Z5441,Z1833,Z1833⟩,⟨(R u49 Z2505 49),(R Z6822 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z555,Z3563,Z7523,Z555⟩,⟨Z1347,Z4687,Z1347,Z1347⟩,⟨Z2042,(R Z5600 u103 103),Z2042,Z2042⟩,⟨Z2667,(R Z6959 u88 88),Z2667,Z2667⟩⟩,⟨⟨Z768,Z3719,Z7624,Z768⟩,⟨Z1440,Z5006,Z1440,Z1440⟩,⟨Z2209,Z5739,Z2209,Z2209⟩,⟨(R Z2836 u103 103),(R Z7109 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z2845 64),(R Z7115 u88 88),(R u1 Z5 1)⟩,⟨(R Z776 u77 77),Z3729,(R Z7636 u88 88),(R Z776 u77 77)⟩,⟨Z1447,(R Z5014 u100 100),Z1447,Z1447⟩,⟨Z2214,(R Z5756 u100 100),Z2214,Z2214⟩⟩,⟨⟨Z141,(R u64 (R u60 Z3058 60) 64),Z7309,Z141⟩,⟨Z1003,Z4087,Z7736,Z1003⟩,⟨(R u64 Z1624 64),Z5292,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2319 109),Z6732,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3368,(R (R Z7427 u80 80) u88 88),(R (R u72 Z401 72) u80 80)⟩,⟨Z1169,Z4495,Z1169,Z1169⟩,⟨Z1838,Z5455,Z1838,Z1838⟩,⟨(R u113 Z2510 113),(R Z6827 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z561,Z3570,Z7531,Z561⟩,⟨Z1354,Z4703,Z1354,Z1354⟩,⟨(R Z2055 u8 8),Z5606,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z2679 u100 100) u124 124),(R Z6974 u88 88),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2869,Z7159,(R u65 Z29 65)⟩,⟨Z894,Z3794,(R Z7655 u88 88),Z894⟩,⟨(R u29 Z1477 29),Z5195,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2238,Z5807,Z2238,Z2238⟩⟩,⟨⟨Z194,(R u45 (R u29 Z3115 29) 45),(R Z7337 u88 88),Z194⟩,⟨Z1031,(R Z4223 u103 103),Z7759,Z1031⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5325,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6757,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R Z480 u14 14),Z3424,(R Z7450 u80 80),(R Z480 u14 14)⟩,⟨Z1203,Z4532,Z1203,Z1203⟩,⟨Z1946,Z5489,Z1946,Z1946⟩,⟨(R u49 Z2526 49),Z6848,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z577,Z3613,Z7549,Z577⟩,⟨Z1383,Z4939,Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z5657,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2748,Z7006,Z2748,Z2748⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2942 u125 125),Z7205,(R u65 Z62 65)⟩,⟨Z936,Z3829,(R Z7678 u88 88),Z936⟩,⟨(R u29 Z1509 29),Z5233,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2255,Z6131,Z2255,Z2255⟩⟩,⟨⟨(R u72 Z276 72),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7377,(R u72 Z276 72)⟩,⟨Z1095,Z4314,Z7784,Z1095⟩,⟨Z1770,Z5366,Z1770,Z1770⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6787 u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u78 Z503 78),Z3491,(R Z7481 u80 80),(R u78 Z503 78)⟩,⟨(R u29 Z1255 29),(R Z4584 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z5527,Z1971,Z1971⟩,⟨(R u113 Z2558 113),Z6869,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z601,Z3651,(R Z7575 u88 88),Z601⟩,⟨Z1408,(R Z4969 u100 100),Z1408,Z1408⟩,⟨Z2162,Z5694,Z2162,Z2162⟩,⟨Z2773,(R Z7068 u80 80),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z2996 u124 124),Z7257,(R u1 Z100 1)⟩,⟨Z986,Z4054,Z7707,Z986⟩,⟨(R u29 Z1565 29),Z5262,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6451 u88 88),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨Z320,Z3321,(R Z7404 u80 80),Z320⟩,⟨(R Z1142 u88 88),(R Z4392 u103 103),Z7820,(R Z1142 u88 88)⟩,⟨Z1822,Z5401,Z1822,Z1822⟩,⟨(R (R Z2485 u80 80) u128 128),Z6808,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z539,Z3534,(R Z7507 u88 88),Z539⟩,⟨Z1327,Z4651,Z1327,Z1327⟩,⟨Z2001,Z5572,Z2001,Z2001⟩,⟨(R u113 Z2613 113),(R Z6936 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z3689,Z7600,(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1424,Z4991,Z1424,Z1424⟩,⟨Z2183,Z5723,Z2183,Z2183⟩,⟨(R Z2809 u63 63),Z7088,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2850,Z7128,(R u1 Z12 1)⟩,⟨Z796,Z3738,(R Z7640 u88 88),Z796⟩,⟨Z1456,(R Z5019 u100 100),Z1456,Z1456⟩,⟨Z2220,(R (R Z5764 u100 100) u103 103),Z2220,Z2220⟩⟩,⟨⟨(R Z164 u8 8),(R u60 Z3062 60),Z7313,(R Z164 u8 8)⟩,⟨Z1007,Z4102,Z7742,Z1007⟩,⟨(R (R Z1653 u80 80) u88 88),Z5298,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2330 45),Z6738,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3375,(R Z7434 u80 80),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1186,(R Z4514 u100 100),Z1186,Z1186⟩,⟨(R u45 Z1873 45),Z5459,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2514 113),Z6832,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z565,Z3577,Z7535,Z565⟩,⟨Z1358,Z4921,Z1358,Z1358⟩,⟨(R u72 Z2072 72),(R Z5627 u103 103),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u49 Z2687 49),(R Z6979 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z2888 u88 88) u128 128),Z7168,(R u65 Z34 65)⟩,⟨Z907,Z3803,(R Z7660 u88 88),Z907⟩,⟨(R u93 Z1485 93),Z5202,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,(R Z5828 u103 103),Z2243,Z2243⟩⟩,⟨⟨(R u65 Z226 65),Z3183,Z7346,(R u65 Z226 65)⟩,⟨(R Z1038 u88 88),Z4235,Z7769,(R Z1038 u88 88)⟩,⟨Z1735,Z5336,Z1735,Z1735⟩,⟨Z2382,(R Z6764 u80 80),Z2382,Z2382⟩⟩,⟨⟨Z488,Z3460,(R Z7456 u80 80),Z488⟩,⟨Z1210,Z4536,Z1210,Z1210⟩,⟨Z1954,Z5495,Z1954,Z1954⟩,⟨(R u49 Z2530 49),Z6852,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z581,Z3620,Z7554,Z581⟩,⟨Z1389,Z4943,Z1389,Z1389⟩,⟨Z2146,(R Z5663 u100 100),Z2146,Z2146⟩,⟨Z2755,Z7022,Z2755,Z2755⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u60 Z2959 60),Z7209,(R u65 Z66 65)⟩,⟨Z959,Z3859,Z7689,Z959⟩,⟨(R u93 Z1530 93),Z5242,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u60 Z2259 60),Z6267,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u72 Z285 72),(R u64 (R u60 Z3277 60) 64),Z7381,(R u72 Z285 72)⟩,⟨Z1108,(R Z4330 u100 100),Z7789,Z1108⟩,⟨Z1787,(R Z5373 u100 100),Z1787,Z1787⟩,⟨Z2450,(R Z6794 u88 88),Z2450,Z2450⟩⟩,⟨⟨Z518,Z3498,Z7492,Z518⟩,⟨(R u93 Z1286 93),Z4604,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,(R Z5534 u103 103),Z1975,Z1975⟩,⟨(R u49 Z2579 49),Z6875,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z611,Z3671,Z7581,Z611⟩,⟨Z1412,Z4973,Z1412,Z1412⟩,⟨Z2170,(R Z5708 u100 100),Z2170,Z2170⟩,⟨Z2777,(R Z7072 u80 80),Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3025 u63 63),Z7272,(R u1 Z104 1)⟩,⟨Z991,Z4064,Z7715,Z991⟩,⟨(R u93 Z1582 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2298 45),Z6503,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z325 u8 8),Z3333,(R Z7408 u80 80),(R Z325 u8 8)⟩,⟨(R Z1147 u88 88),Z4406,Z7825,(R Z1147 u88 88)⟩,⟨Z1826,Z5413,Z1826,Z1826⟩,⟨(R u49 Z2491 49),Z6812,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z544,Z3542,Z7512,Z544⟩,⟨Z1333,Z4659,Z1333,Z1333⟩,⟨Z2031,Z5587,Z2031,Z2031⟩,⟨(R u113 Z2617 113),(R Z6947 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z729,Z3707,Z7612,Z729⟩,⟨(R u60 Z1428 60),Z4995,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2187,(R Z5728 u103 103),Z2187,Z2187⟩,⟨(R u127 Z2815 127),Z7092,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z2855 64),Z7138,(R u65 Z21 65)⟩,⟨(R (R Z803 u8 8) u14 14),Z3758,(R Z7646 u88 88),(R (R Z803 u8 8) u14 14)⟩,⟨(R Z1463 u124 124),(R Z5032 u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2224,(R Z5775 u100 100),Z2224,Z2224⟩⟩,⟨⟨(R u72 Z172 72),(R u60 Z3066 60),Z7317,(R u72 Z172 72)⟩,⟨Z1017,Z4108,Z7746,Z1017⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5313,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2335 45),Z6745,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3384,(R Z7438 u80 80),(R u65 Z440 65)⟩,⟨Z1193,Z4519,Z1193,Z1193⟩,⟨(R Z1920 u103 103),(R Z5467 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2518 113),Z6836,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z569,Z3585,Z7540,Z569⟩,⟨Z1369,Z4925,Z1369,Z1369⟩,⟨(R u45 Z2084 45),Z5639,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2713 113),Z6994,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2892 u88 88) u128 128),Z7183,(R u1 Z38 1)⟩,⟨Z924,Z3813,(R Z7665 u88 88),Z924⟩,⟨(R u93 Z1493 93),Z5213,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,Z5843,Z2247,Z2247⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3207 u125 125) u128 128),Z7355,(R u65 Z239 65)⟩,⟨(R u29 Z1044 29),Z4247,Z7773,(R u29 Z1044 29)⟩,⟨Z1756,Z5345,Z1756,Z1756⟩,⟨(R u45 Z2393 45),Z6774,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z495,Z3465,(R Z7469 u80 80),Z495⟩,⟨Z1219,Z4546,Z1219,Z1219⟩,⟨Z1961,Z5504,Z1961,Z1961⟩,⟨(R u113 Z2550 113),Z6858,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z585,Z3637,Z7559,Z585⟩,⟨Z1395,Z4948,Z1395,Z1395⟩,⟨Z2154,(R Z5670 u100 100),Z2154,Z2154⟩,⟨Z2760,Z7039,Z2760,Z2760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2979,(R Z7227 u88 88),(R u65 Z70 65)⟩,⟨Z968,Z3873,Z7694,Z968⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5249,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2264,(R Z6307 u80 80),Z2264,Z2264⟩⟩,⟨⟨(R u72 Z289 72),(R u64 (R u60 Z3281 60) 64),Z7389,(R u72 Z289 72)⟩,⟨Z1117,Z4351,Z7798,Z1117⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5377 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u64 Z2454 64),Z6798,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z525,Z3505,Z7496,Z525⟩,⟨Z1304,Z4615,Z1304,Z1304⟩,⟨Z1983,Z5538,Z1983,Z1983⟩,⟨(R u49 Z2590 49),(R Z6889 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z616 u80 80),Z3677,Z7589,(R Z616 u80 80)⟩,⟨Z1416,Z4979,Z1416,Z1416⟩,⟨Z2175,(R Z5712 u100 100),Z2175,Z2175⟩,⟨Z2782,(R Z7077 u80 80),Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3043 127),Z7285,(R u65 Z118 65)⟩,⟨Z995,Z4070,Z7721,Z995⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5273 u100 100),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2306 45),Z6589,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u72 Z332 72),Z3352,(R Z7413 u80 80),(R u72 Z332 72)⟩,⟨Z1153,Z4427,Z7835,Z1153⟩,⟨Z1830,Z5436,Z1830,Z1830⟩,⟨(R u49 Z2497 49),(R Z6819 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z548,Z3547,Z7516,Z548⟩,⟨Z1343,Z4676,Z1343,Z1343⟩,⟨Z2036,Z5594,Z2036,Z2036⟩,⟨(R u60 Z2648 60),Z6952,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z748,Z3715,Z7618,Z748⟩,⟨(R u60 Z1432 60),Z5003,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2198,Z5734,Z2198,Z2198⟩,⟨(R u127 Z2822 127),Z7102,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2859,Z7153,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3773,(R Z7650 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1470 29),Z5047,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2232,(R Z5794 u103 103),Z2232,Z2232⟩⟩,⟨⟨(R u72 Z179 72),(R u64 (R u60 Z3070 60) 64),Z7329,(R u72 Z179 72)⟩,⟨Z1024,Z4210,Z7751,Z1024⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5318,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2358 109),Z6751,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z455 u77 77),Z3390,(R Z7445 u80 80),(R Z455 u77 77)⟩,⟨(R Z1198 u88 88),Z4526,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1936,Z5475,Z1936,Z1936⟩,⟨Z2522,Z6842,Z2522,Z2522⟩⟩,⟨⟨Z573,Z3593,Z7544,Z573⟩,⟨Z1377,Z4932,Z1377,Z1377⟩,⟨(R u109 Z2110 109),(R Z5653 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2726 113),Z7001,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u113 Z2927 113),(R Z7197 u80 80),(R u1 Z42 1)⟩,⟨Z931,Z3823,(R Z7670 u88 88),Z931⟩,⟨(R u29 Z1502 29),Z5224,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2251,Z5855,Z2251,Z2251⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R u127 Z3255 127),Z7364,(R (R Z269 u8 8) u14 14)⟩,⟨(R u93 Z1077 93),Z4295,Z7778,(R u93 Z1077 93)⟩,⟨(R Z1761 u100 100),(R Z5353 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6782 u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z499,Z3471,(R Z7475 u80 80),Z499⟩,⟨(R Z1225 u8 8),(R Z4570 u100 100),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z1966,Z5519,Z1966,Z1966⟩,⟨(R u113 Z2554 113),Z6863,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z594,Z3644,(R Z7570 u88 88),Z594⟩,⟨Z1402,Z4960,Z1402,Z1402⟩,⟨Z2158,(R Z5683 u103 103),Z2158,Z2158⟩,⟨Z2768,Z7059,Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2992,Z7243,(R u1 Z90 1)⟩,⟨Z980,Z3877,Z7700,Z980⟩,⟨(R u29 Z1554 29),(R Z5258 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2281,(R Z6323 u80 80),Z2281,Z2281⟩⟩,⟨⟨Z300,(R u64 (R Z3288 u63 63) 64),(R Z7400 u80 80),Z300⟩,⟨Z1127,Z4363,Z7809,Z1127⟩,⟨(R Z1817 u103 103),Z5388,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2472,Z6802,Z2472,Z2472⟩⟩,⟨⟨Z534,Z3528,(R Z7503 u88 88),Z534⟩,⟨Z1321,(R Z4631 u103 103),Z1321,Z1321⟩,⟨Z1994,Z5554,Z1994,Z1994⟩,⟨(R u113 Z2603 113),Z6898,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z714 78),Z3683,Z7594,(R u78 Z714 78)⟩,⟨(R u60 Z1420 60),(R Z4983 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2179,Z5718,Z2179,Z2179⟩,⟨Z2786,Z7084,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u60 Z3054 60),(R Z7300 u80 80),(R u65 Z128 65)⟩,⟨Z999,Z4078,Z7730,Z999⟩,⟨Z1606,Z5281,Z1606,Z1606⟩,⟨(R u109 Z2313 109),(R Z6719 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u72 Z383 72),Z3359,(R (R Z7423 u80 80) u88 88),(R u72 Z383 72)⟩,⟨Z1158,Z4463,Z1158,Z1158⟩,⟨Z1834,Z5445,Z1834,Z1834⟩,⟨(R u113 Z2506 113),(R Z6823 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z556,Z3564,Z7524,Z556⟩,⟨Z1348,Z4694,Z1348,Z1348⟩,⟨Z2044,Z5601,Z2044,Z2044⟩,⟨(R (R Z2675 u100 100) u124 124),Z6968,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z3721,Z7625,(R (R Z771 u77 77) u80 80)⟩,⟨Z1441,Z5007,Z1441,Z1441⟩,⟨Z2210,Z5741,Z2210,Z2210⟩,⟨Z2840,(R Z7110 u88 88),Z2840,Z2840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2846,(R Z7116 u88 88),(R u1 Z6 1)⟩,⟨Z783,Z3733,(R Z7637 u88 88),Z783⟩,⟨Z1450,(R Z5015 u100 100),Z1450,Z1450⟩,⟨Z2217,(R Z5757 u100 100),Z2217,Z2217⟩⟩,⟨⟨Z161,(R u64 (R u60 Z3059 60) 64),Z7310,Z161⟩,⟨Z1004,(R Z4091 u103 103),Z7737,Z1004⟩,⟨(R u64 Z1625 64),Z5293,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2322 109),Z6734,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3370,(R (R Z7428 u80 80) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1170,Z4496,Z1170,Z1170⟩,⟨Z1839,(R Z5456 u103 103),Z1839,Z1839⟩,⟨(R u113 Z2511 113),Z6829,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z562,Z3572,Z7532,Z562⟩,⟨Z1355,Z4704,Z1355,Z1355⟩,⟨(R Z2056 u8 8),(R (R Z5609 u100 100) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2680 u100 100) u124 124),(R Z6975 u88 88),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2872,Z7163,(R u65 Z30 65)⟩,⟨Z904,Z3795,(R Z7656 u88 88),Z904⟩,⟨(R u29 Z1479 29),Z5197,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2239,Z5809,Z2239,Z2239⟩⟩,⟨⟨(R u1 Z195 1),(R u45 (R u29 Z3125 29) 45),(R Z7339 u88 88),(R u1 Z195 1)⟩,⟨Z1035,Z4227,Z7760,Z1035⟩,⟨Z1712,Z5329,Z1712,Z1712⟩,⟨(R u109 Z2363 109),Z6758,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z481 u14 14),Z3427,(R Z7453 u80 80),(R Z481 u14 14)⟩,⟨Z1205,Z4533,Z1205,Z1205⟩,⟨Z1948,Z5490,Z1948,Z1948⟩,⟨(R u49 Z2527 49),Z6849,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z578,Z3614,Z7550,Z578⟩,⟨Z1384,Z4940,Z1384,Z1384⟩,⟨Z2133,Z5658,Z2133,Z2133⟩,⟨Z2749,Z7013,Z2749,Z2749⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2946,Z7206,(R u65 Z63 65)⟩,⟨Z941,Z3830,(R Z7679 u88 88),Z941⟩,⟨(R u93 Z1527 93),Z5236,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2256 60),Z6251,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u72 Z277 72),(R u127 (R Z3263 u125 125) 127),Z7378,(R u72 Z277 72)⟩,⟨Z1096,Z4326,Z7785,Z1096⟩,⟨Z1772,Z5368,Z1772,Z1772⟩,⟨Z2435,(R Z6788 u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u78 Z504 78),Z3493,(R Z7489 u88 88),(R u78 Z504 78)⟩,⟨(R u29 Z1266 29),Z4595,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1972,Z5528,Z1972,Z1972⟩,⟨Z2575,Z6870,Z2575,Z2575⟩⟩,⟨⟨Z605,Z3652,(R Z7576 u88 88),Z605⟩,⟨Z1409,Z4970,Z1409,Z1409⟩,⟨Z2164,Z5698,Z2164,Z2164⟩,⟨Z2774,(R Z7069 u80 80),Z2774,Z2774⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z2998 u124 124),Z7259,(R u1 Z101 1)⟩,⟨Z988,Z4055,Z7708,Z988⟩,⟨(R u29 Z1567 29),Z5263,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6481 u88 88),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩⟩,⟨⟨(R Z321 u8 8),Z3323,(R Z7405 u80 80),(R Z321 u8 8)⟩,⟨(R Z1143 u88 88),Z4402,Z7821,(R Z1143 u88 88)⟩,⟨Z1823,Z5403,Z1823,Z1823⟩,⟨(R (R Z2486 u80 80) u128 128),Z6809,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z541,Z3536,(R Z7508 u88 88),Z541⟩,⟨Z1329,Z4652,Z1329,Z1329⟩,⟨Z2002,Z5577,Z2002,Z2002⟩,⟨(R u113 Z2614 113),(R Z6937 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z3691,Z7602,(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1425,(R Z4992 u100 100),Z1425,Z1425⟩,⟨Z2184,(R Z5725 u103 103),Z2184,Z2184⟩,⟨Z2810,Z7089,Z2810,Z2810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z2851 64),Z7130,(R u1 Z18 1)⟩,⟨(R (R Z798 u8 8) u14 14),Z3739,(R Z7643 u88 88),(R (R Z798 u8 8) u14 14)⟩,⟨Z1460,Z5022,Z1460,Z1460⟩,⟨Z2221,(R Z5769 u100 100),Z2221,Z2221⟩⟩,⟨⟨Z165,(R u64 (R u60 Z3063 60) 64),Z7314,Z165⟩,⟨Z1008,Z4103,Z7743,Z1008⟩,⟨(R (R Z1655 u80 80) u128 128),Z5303,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2331 45),Z6741,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z406,Z3376,(R Z7435 u80 80),Z406⟩,⟨Z1187,(R Z4515 u100 100),Z1187,Z1187⟩,⟨(R u45 Z1886 45),Z5460,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2515 113),Z6833,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z566,Z3578,Z7536,Z566⟩,⟨Z1359,Z4922,Z1359,Z1359⟩,⟨(R u72 Z2076 72),Z5633,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u49 Z2688 49),Z6987,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨Z35,(R Z2889 u88 88),(R Z7173 u80 80),Z35⟩,⟨Z908,Z3809,(R Z7662 u88 88),Z908⟩,⟨(R u93 Z1486 93),Z5203,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2244,(R Z5830 u103 103),Z2244,Z2244⟩⟩,⟨⟨(R u65 Z227 65),Z3202,Z7350,(R u65 Z227 65)⟩,⟨(R Z1040 u88 88),Z4236,Z7770,(R Z1040 u88 88)⟩,⟨Z1736,Z5340,Z1736,Z1736⟩,⟨(R u45 Z2383 45),Z6769,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z489,Z3462,(R Z7458 u80 80),Z489⟩,⟨Z1212,Z4538,Z1212,Z1212⟩,⟨Z1956,Z5497,Z1956,Z1956⟩,⟨(R u49 Z2531 49),Z6853,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z582,Z3632,Z7555,Z582⟩,⟨Z1391,(R Z4944 u103 103),Z1391,Z1391⟩,⟨Z2150,(R (R Z5664 u100 100) u103 103),Z2150,Z2150⟩,⟨Z2756,Z7027,Z2756,Z2756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u60 Z2962 60),Z7210,(R u65 Z67 65)⟩,⟨Z960,Z3861,Z7690,Z960⟩,⟨(R u93 Z1531 93),Z5243,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2260,(R Z6295 u80 80),Z2260,Z2260⟩⟩,⟨⟨(R u72 Z286 72),(R u64 Z3278 64),Z7383,(R u72 Z286 72)⟩,⟨Z1111,Z4334,Z7791,Z1111⟩,⟨Z1788,(R (R Z5374 u100 100) u103 103),Z1788,Z1788⟩,⟨(R u64 Z2451 64),Z6795,(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z519,Z3500,Z7493,Z519⟩,⟨(R u93 Z1287 93),Z4606,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z5535,Z1976,Z1976⟩,⟨(R u49 Z2587 49),Z6876,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z612 u80 80),Z3672,Z7582,(R Z612 u80 80)⟩,⟨Z1413,Z4974,Z1413,Z1413⟩,⟨Z2171,(R (R Z5709 u100 100) u103 103),Z2171,Z2171⟩,⟨Z2778,(R Z7073 u80 80),Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3037 127),Z7275,(R u65 Z115 65)⟩,⟨Z992,Z4065,Z7716,Z992⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5270 u100 100),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2301 45),Z6535,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u72 Z328 72),Z3335,(R Z7409 u80 80),(R u72 Z328 72)⟩,⟨Z1148,Z4408,Z7830,Z1148⟩,⟨Z1827,Z5426,Z1827,Z1827⟩,⟨(R u49 Z2493 49),Z6813,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z545,Z3543,Z7513,Z545⟩,⟨Z1335,Z4667,Z1335,Z1335⟩,⟨Z2032,(R Z5588 u100 100),Z2032,Z2032⟩,⟨Z2628,Z6948,Z2628,Z2628⟩⟩,⟨⟨Z745,Z3708,Z7613,Z745⟩,⟨(R u60 Z1429 60),Z4997,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2188,(R Z5730 u103 103),Z2188,Z2188⟩,⟨Z2817,Z7093,Z2817,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2856,Z7139,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3759,(R Z7647 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1464 u124 124),Z5036,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2225,(R Z5781 u100 100),Z2225,Z2225⟩⟩,⟨⟨(R u72 Z173 72),(R u60 Z3067 60),Z7318,(R u72 Z173 72)⟩,⟨Z1018,Z4115,Z7748,Z1018⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5314,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2337 45),Z6748,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3385,(R Z7439 u80 80),(R u65 Z441 65)⟩,⟨(R Z1195 u88 88),Z4520,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1924,(R Z5468 u100 100),Z1924,Z1924⟩,⟨(R u113 Z2519 113),Z6839,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z570,Z3586,Z7541,Z570⟩,⟨Z1370,Z4926,Z1370,Z1370⟩,⟨(R u45 Z2090 45),Z5643,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2714 113),Z6995,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2893,(R Z7188 u80 80),(R u1 Z39 1)⟩,⟨Z926,Z3816,(R Z7667 u88 88),Z926⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5217,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u60 Z2248 60),Z5845,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z3208 u125 125) u128 128),Z7356,(R Z244 u77 77)⟩,⟨(R u29 Z1056 29),Z4270,Z7774,(R u29 Z1056 29)⟩,⟨Z1758,Z5347,Z1758,Z1758⟩,⟨(R u45 Z2395 45),(R Z6779 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u78 Z496 78),Z3467,(R Z7470 u80 80),(R u78 Z496 78)⟩,⟨(R Z1222 u8 8),Z4547,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1962,Z5510,Z1962,Z1962⟩,⟨(R u113 Z2551 113),Z6859,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z588,Z3639,(R Z7567 u88 88),Z588⟩,⟨Z1396,Z4955,Z1396,Z1396⟩,⟨Z2155,Z5675,Z2155,Z2155⟩,⟨Z2762,Z7054,Z2762,Z2762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2989,(R Z7230 u88 88),(R u65 Z71 65)⟩,⟨Z969,Z3874,Z7697,Z969⟩,⟨(R u93 Z1535 93),(R Z5250 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2269,(R Z6311 u80 80),Z2269,Z2269⟩⟩,⟨⟨(R u78 Z290 78),(R u64 (R u60 Z3282 60) 64),Z7390,(R u78 Z290 78)⟩,⟨Z1119,Z4354,Z7799,Z1119⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5378 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u64 Z2455 64),Z6799,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z528,Z3506,Z7498,Z528⟩,⟨Z1307,Z4616,Z1307,Z1307⟩,⟨Z1984,Z5540,Z1984,Z1984⟩,⟨(R u49 Z2591 49),Z6891,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z617 u80 80),Z3679,Z7590,(R Z617 u80 80)⟩,⟨(R u60 Z1417 60),Z4980,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2176,(R Z5713 u100 100),Z2176,Z2176⟩,⟨Z2783,(R Z7078 u80 80),Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 Z3044 127),(R Z7293 u80 80),(R u65 Z125 65)⟩,⟨Z996,Z4071,Z7723,Z996⟩,⟨(R u93 Z1593 93),(R Z5275 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2307 45),Z6591,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u72 Z334 72),Z3353,(R Z7417 u80 80),(R u72 Z334 72)⟩,⟨Z1154,(R Z4431 u100 100),Z7840,Z1154⟩,⟨Z1831,Z5438,Z1831,Z1831⟩,⟨(R u49 Z2498 49),(R Z6820 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z550,Z3548,Z7517,Z550⟩,⟨Z1344,Z4679,Z1344,Z1344⟩,⟨Z2038,(R Z5598 u100 100),Z2038,Z2038⟩,⟨Z2651,Z6953,Z2651,Z2651⟩⟩,⟨⟨Z750,Z3716,Z7620,Z750⟩,⟨(R u60 Z1433 60),(R Z5004 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2199,Z5736,Z2199,Z2199⟩,⟨(R u127 Z2828 127),(R Z7107 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z2860 64),Z7154,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3774,(R Z7652 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1472 29),Z5049,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2235,Z5798,Z2235,Z2235⟩⟩,⟨⟨Z181,(R u64 (R u60 Z3071 60) 64),(R Z7332 u88 88),Z181⟩,⟨Z1025,Z4211,Z7752,Z1025⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5319 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6753,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z459,Z3413,(R Z7446 u80 80),Z459⟩,⟨(R Z1199 u88 88),Z4527,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1937,Z5476,Z1937,Z1937⟩,⟨(R u49 Z2523 49),Z6843,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z574,Z3594,Z7546,Z574⟩,⟨Z1380,Z4933,Z1380,Z1380⟩,⟨(R u109 Z2115 109),Z5654,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2731 u125 125),Z7002,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2928 113),Z7202,(R u1 Z43 1)⟩,⟨Z932,Z3824,(R Z7673 u88 88),Z932⟩,⟨(R u29 Z1504 29),Z5226,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2252 60),Z5858,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R Z270 u8 8),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7365,(R Z270 u8 8)⟩,⟨(R u93 Z1082 93),Z4296,Z7779,(R u93 Z1082 93)⟩,⟨(R Z1762 u100 100),Z5358,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u109 Z2412 109),(R Z6783 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z500,Z3472,(R Z7476 u80 80),Z500⟩,⟨(R Z1226 u8 8),(R Z4571 u100 100),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1967,Z5521,Z1967,Z1967⟩,⟨(R u113 Z2555 113),Z6864,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z595,Z3645,(R Z7571 u88 88),Z595⟩,⟨Z1404,Z4961,Z1404,Z1404⟩,⟨Z2159,Z5688,Z2159,Z2159⟩,⟨Z2769,Z7061,Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2993 u124 124),Z7250,(R u1 Z91 1)⟩,⟨Z983,Z3878,Z7701,Z983⟩,⟨(R u29 Z1555 29),Z5259,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6331 u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩⟩,⟨⟨Z314,Z3317,(R Z7401 u80 80),Z314⟩,⟨Z1131,Z4374,Z7810,Z1131⟩,⟨Z1819,(R Z5392 u103 103),Z1819,Z1819⟩,⟨(R Z2482 u128 128),Z6803,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z536,Z3530,(R Z7504 u88 88),Z536⟩,⟨Z1322,(R Z4632 u103 103),Z1322,Z1322⟩,⟨Z1996,Z5555,Z1996,Z1996⟩,⟨(R u113 Z2604 113),Z6918,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z715 78),Z3684,Z7597,(R u78 Z715 78)⟩,⟨Z1421,Z4984,Z1421,Z1421⟩,⟨Z2180,Z5719,Z2180,Z2180⟩,⟨Z2787,Z7085,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u60 Z3055 60),(R Z7302 u80 80),(R u65 Z129 65)⟩,⟨Z1000,Z4079,Z7733,Z1000⟩,⟨(R u64 Z1616 64),Z5283,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u109 Z2314 109),Z6723,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u72 Z386 72),Z3361,(R (R Z7424 u80 80) u88 88),(R u72 Z386 72)⟩,⟨Z1160,Z4470,Z1160,Z1160⟩,⟨Z1835,Z5449,Z1835,Z1835⟩,⟨(R u113 Z2507 113),(R Z6824 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z557,Z3566,Z7525,Z557⟩,⟨Z1349,Z4695,Z1349,Z1349⟩,⟨(R Z2052 u8 8),Z5602,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2676 u124 124),(R Z6971 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z3722,(R Z7633 u88 88),(R (R Z772 u77 77) u80 80)⟩,⟨Z1442,Z5008,Z1442,Z1442⟩,⟨Z2211,Z5743,Z2211,Z2211⟩,⟨Z2841,(R Z7111 u88 88),Z2841,Z2841⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40908 ok40908)
