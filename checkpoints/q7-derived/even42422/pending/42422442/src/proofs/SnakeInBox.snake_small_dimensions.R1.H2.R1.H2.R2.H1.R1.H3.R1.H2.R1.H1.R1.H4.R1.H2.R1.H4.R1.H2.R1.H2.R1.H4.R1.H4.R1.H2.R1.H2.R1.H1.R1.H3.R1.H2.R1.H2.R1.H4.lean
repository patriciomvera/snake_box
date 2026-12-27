import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s40929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 882795697320525860) (lf 57349)) (node (lf 6715326495144419672198) (lf 918841536971112478) (lf 738672808166719510) (lf 6715326495144419672198)) (node (lf 1499191) (lf 7822194189957278826520) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 100067638165556) (lf 1761367) (lf 1761367))) (node (node (lf 11208417415) (lf 3359035) (lf 1130511270958104632) (lf 11208417415)) (node (lf 4362330141) (lf 112161125400640) (lf 8707908128071660404772) (lf 4362330141)) (node (lf 2056383) (lf 6715326497336932417564) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 116556688949312) (lf 6241820701) (lf 6241820701))) (node (node (lf 25840603766799) (lf 3260777) (lf 1071984265065775208) (lf 25840603766799)) (node (lf 7046897703) (lf 10939777120) (lf 9076861041537218084932) (lf 7046897703)) (node (lf 8412670172895966150788) (lf 85770363699228) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 891797947497889800) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161207443) (lf 10939924496) (lf 6051198665889813790732) (lf 14161207443)) (node (lf 131403519221927) (lf 7527091316375616405520) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 819749694476828716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941681) (lf 1044920335231418382) (lf 1941681) (lf 1941681)))) (node (node (node (lf 1138823) (lf 3195149) (lf 1071946881670430756) (lf 1138823)) (node (lf 48932092846103) (lf 94568939257900) (lf 6789149506826970382372) (lf 48932092846103)) (node (lf 105015777091751) (lf 810731500105793560) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108003719927611542) (lf 116560312827956) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 684626317392527492) (lf 3293509) (lf 891820488761327684) (lf 684626317392527492)) (node (lf 6510092313) (lf 918844280247222307) (lf 8560118003799113007142) (lf 6510092313)) (node (lf 4094009373) (lf 774704906270769180) (lf 4094009373) (lf 4094009373)) (node (lf 14967029918) (lf 109959619280968) (lf 14967029918) (lf 14967029918))) (node (node (lf 783705509597364358) (lf 3162487) (lf 7674476113383164837896) (lf 783705509597364358)) (node (lf 3020251147) (lf 6346382602065745772560) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453701) (lf 810734800788160542) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 698136016963354636) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626131) (lf 774708756306296856) (lf 9076861010750892507148) (lf 99516339626131)) (node (lf 4362477615) (lf 112159850332176) (lf 4362477615) (lf 4362477615)) (node (lf 8707800064226900869260) (lf 112161729380396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329169461) (lf 882790749048438804) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630683653) (lf 3277079) (lf 137999850078246) (lf 4630683653)) (node (lf 101165338640532) (lf 819750800632234030) (lf 8781442902787499622436) (lf 101165338640532)) (node (lf 3825655861) (lf 900803493190172696) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210438467608) (lf 100064014368822) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1155085) (lf 3342673) (lf 1130517868967493702) (lf 1155085)) (node (lf 3557138469) (lf 13691805772) (lf 8707691961886615994416) (lf 3557138469)) (node (lf 8523341855) (lf 7896026204447548293148) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 14362083414) (lf 1876163) (lf 1876163))) (node (node (lf 26939175837705) (lf 3359103) (lf 7231871349203642138632) (lf 26939175837705)) (node (lf 90673421238059478307651596) (lf 7526983229984559317008) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333810761) (lf 7896107270340352737310) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234301610) (lf 891797947766325260) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230220957683957892) (lf 107212585041944) (lf 6789194530728616263694) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 79173293932560) (lf 12148170899) (lf 12148170899)) (node (lf 14027399313) (lf 819750793988456494) (lf 14027399313) (lf 14027399313)) (node (lf 16577781975) (lf 747682760361295894) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 1130512369932877872) (lf 1543577607)) (node (lf 103914386137229) (lf 12080930868) (lf 891802892078989348) (lf 103914386137229)) (node (lf 499739) (lf 7896125281440327368728) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 100064014630966) (lf 1827019) (lf 1827019))) (node (node (lf 86321394720901) (lf 3391835) (lf 1062963871671484496) (lf 86321394720901)) (node (lf 88859811120685952352403462) (lf 1015843) (lf 9076843016143592292400) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 7822338307344378200092) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1130480481410842632) (lf 7315693637) (lf 7315693637))) (node (node (lf 97316510998665) (lf 878288798419763216) (lf 828737104132898824) (lf 97316510998665)) (node (lf 6936768500368374268044) (lf 774698309201002512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 963857189998084126) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943791) (lf 1130485979371716622) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301523) (lf 107212853477404) (lf 7231862348601457147924) (lf 87421443301523)) (node (lf 101716973740197) (lf 6641539518842936737816) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 7896125293534955274286) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1024123) (lf 1130533258909286422) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 90119) (lf 3326211) (lf 936838887815544859) (lf 90119)) (node (lf 7896026205551489900678) (lf 954849988058832926) (lf 9002749780780306956310) (lf 7896026205551489900678)) (node (lf 65424767508503) (lf 774702707247513624) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 12080119860) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1122313) (lf 3506491) (lf 1130517868027969592) (lf 1122313)) (node (lf 6509813785) (lf 548928) (lf 9076861023945032040484) (lf 6509813785)) (node (lf 1400987) (lf 7895918118056491204636) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 8322285632) (lf 14832804045) (lf 14832804045))) (node (node (lf 9961448974183116652550) (lf 3195245) (lf 1130538761970434152) (lf 9961448974183116652550)) (node (lf 7046832165) (lf 5829855753602429288464) (lf 9076861042636729712710) (lf 7046832165)) (node (lf 12027736542807803314182) (lf 94568603549726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 85221278679048) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190509587) (lf 963849490866135056) (lf 6789140486433576091660) (lf 46731190509587)) (node (lf 131404458746023) (lf 819734305340571664) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114897932) (lf 918828887084367916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638077617) (lf 1071941932995690510) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 1204363) (lf 3326221) (lf 792724797103849499) (lf 1204363)) (node (lf 48929945329673) (lf 918828892922937388) (lf 747687704002871332) (lf 48929945329673)) (node (lf 135802102669463) (lf 7896017195049270280216) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 12080627764) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 900803498022609030) (lf 3227975) (lf 107758045659163) (lf 900803498022609030)) (node (lf 10625756967207314849808) (lf 13423108168) (lf 7674737338654227218470) (lf 10625756967207314849808)) (node (lf 12685058205) (lf 7895990175650529263644) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 13691240524) (lf 843877) (lf 843877))) (node (node (lf 1187857) (lf 3309943) (lf 666607517547266056) (lf 1187857)) (node (lf 15772000427) (lf 702640711002193936) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 100066161770526) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 738667307118845964) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516339658901) (lf 83567380529176) (lf 6493992582353198022670) (lf 99516339658901)) (node (lf 3288702993) (lf 918813497142902800) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 116559775957036) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 936833944576983060) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 1130533259983028262) (lf 10000343173)) (node (lf 237595) (lf 918829992434565166) (lf 7305739405685070168100) (lf 237595)) (node (lf 3825655833) (lf 963853888912883736) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 112162400469046) (lf 761883) (lf 761883))) (node (node (lf 42334217707533) (lf 3539285) (lf 1130531063107223622) (lf 42334217707533)) (node (lf 125906229502117) (lf 112161125564492) (lf 7305793455477668479024) (lf 125906229502117)) (node (lf 105015575691422) (lf 900805692213428252) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892547) (lf 1032288) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398541) (lf 3473791) (lf 8707610875103090622472) (lf 44533509398541)) (node (lf 95119232770189) (lf 711647912404434960) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 7896125284738862252062) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792429613) (lf 85221547114508) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 47830836387863) (lf 878296495806578716) (lf 8560181040999756775438) (lf 47830836387863)) (node (lf 16308920467) (lf 6715317487938654404632) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 819750796135940142) (lf 14430150867) (lf 14430150867)) (node (lf 1112522164304265398) (lf 828747553654112278) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 138000521166896) (lf 2617368583)) (node (lf 990895282651873420) (lf 98962489499700) (lf 9076689887159191650340) (lf 990895282651873420)) (node (lf 417835) (lf 117657945423896) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 954875276826345536) (lf 2056403) (lf 2056403))) (node (node (lf 112710479126669) (lf 3318163) (lf 1098992668690514000) (lf 112710479126669)) (node (lf 1035927981531652258) (lf 1597566) (lf 8560172056890246201400) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 116558702215196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 698140414741495816) (lf 16443580645) (lf 16443580645))) (node (node (lf 792713258540826760) (lf 810737552788455440) (lf 882780299661443080) (lf 792713258540826760)) (node (lf 8707709974640019669132) (lf 7822203192758487072784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 86869875327006) (lf 15772262603) (lf 15772262603)) (node (lf 1958125) (lf 792718756098211854) (lf 1958125) (lf 1958125))) (node (node (lf 100615985504407) (lf 878296495940796446) (lf 8560027921910960783380) (lf 100615985504407)) (node (lf 103916265447573) (lf 86871619387416) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400518164) (lf 117659421818926) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14020088513050675347548) (lf 1107970730551590934) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 90170356072484) (lf 286739)) (node (lf 13745439023113) (lf 107212987695134) (lf 7674737329858134196246) (lf 13745439023113)) (node (lf 65424633159703) (lf 7527055291976643887128) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 98964368523316) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 1044936279022436408) (lf 79791760533807327459983364)) (node (lf 1946361873) (lf 117658683621440) (lf 7674638259462424887334) (lf 1946361873)) (node (lf 1548349) (lf 6641602571436743295004) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 7822338331533634011208) (lf 1826911) (lf 1826911))) (node (node (lf 96216999387275) (lf 3162479) (lf 1130537662727225452) (lf 96216999387275)) (node (lf 3825606665) (lf 7526956208386795044880) (lf 1108015258624950360) (lf 3825606665)) (node (lf 118210990497927) (lf 783713200876404766) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 1062934733338279944) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801122309) (lf 89619862355984) (lf 738667310608580620) (lf 46732801122309)) (node (lf 8781442908838841073806) (lf 9664200720) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871693) (lf 94564442964012) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913395) (lf 1130485979774369812) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1089541) (lf 3260687) (lf 1130504672680280102) (lf 1089541)) (node (lf 5973155865) (lf 13087637548) (lf 9076545771971115532324) (lf 5973155865)) (node (lf 7010591510958326464662) (lf 819738699360550936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 98964368785460) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 2885804043) (lf 3375437) (lf 1130531062973005892) (lf 2885804043)) (node (lf 319523) (lf 954873085252239432) (lf 1071947978161979430) (lf 319523)) (node (lf 4362592311) (lf 810733699129049116) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 954875279644983372) (lf 876647) (lf 876647))) (node (node (lf 44531361898509) (lf 3219847) (lf 6789140484234552836104) (lf 44531361898509)) (node (lf 1417261) (lf 702640713149677584) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 819742001921966110) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908965) (lf 747682759690207244) (lf 1908965) (lf 1908965))) (node (node (lf 117110136316053) (lf 10939990040) (lf 7674584203072756809742) (lf 117110136316053)) (node (lf 11879702701) (lf 9664462864) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632368042000) (lf 7896161321232462676012) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1103514964915290292) (lf 1044920335634071572) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074117765) (lf 3490079) (lf 1130537658029604902) (lf 11074117765)) (node (lf 1302683) (lf 95663954616366) (lf 8707691955289546227748) (lf 1302683)) (node (lf 4362543129) (lf 7527172385566955733016) (lf 4362543129) (lf 4362543129)) (node (lf 614427) (lf 117659958689846) (lf 614427) (lf 614427))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 1130534361642156102) (lf 81000833945388945089052676)) (node (lf 1026915284114751620) (lf 14227767363) (lf 891809489148756016) (lf 1026915284114751620)) (node (lf 581699) (lf 85768349941788) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 963886876946251860) (lf 1990819) (lf 1990819))) (node (node (lf 5436219409) (lf 684626310546522128) (lf 7305703361494888349704) (lf 5436219409)) (node (lf 97318390243469) (lf 6641602564839673528336) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 117658348077086) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726093) (lf 1062934733606715404) (lf 15906726093) (lf 15906726093))) (node (node (lf 47832447049751) (lf 107212853215260) (lf 1044913185855569934) (lf 47832447049751)) (node (lf 31339638464533) (lf 85772107743256) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 963865983540789294) (lf 14430134419) (lf 14430134419)) (node (lf 2023657) (lf 1130512368188047382) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 1130533260654116912) (lf 4765048839)) (node (lf 86441664369572064459407374) (lf 900819991971561526) (lf 8781587017975575740452) (lf 86441664369572064459407374)) (node (lf 1564861) (lf 954846690329395224) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 14227767360) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112711552966797) (lf 3490145) (lf 138004279394392) (lf 112711552966797)) (node (lf 3288653861) (lf 116554675683395) (lf 1044936275599753272) (lf 3288653861)) (node (lf 112713432342661) (lf 10470015004) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 747682759421771784) (lf 15906676901) (lf 15906676901))) (node (node (lf 936845489248256136) (lf 79169334018064) (lf 8560181037701221892104) (lf 936845489248256136)) (node (lf 61026184060967) (lf 810727102059282448) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 810742495222071340) (lf 1679437) (lf 1679437)) (node (lf 16040927409) (lf 882790748645785614) (lf 16040927409) (lf 16040927409))) (node (node (lf 118209782161559) (lf 819741998096760862) (lf 828743701202665492) (lf 118209782161559)) (node (lf 103915996881045) (lf 711652312464211992) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 7896161322331974303790) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852565098911132447113276) (lf 747687706351681572) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 1044925281758674980) (lf 1138821)) (node (lf 3825410071) (lf 783720904101576748) (lf 8560226081394077073430) (lf 3825410071)) (node (lf 93696104703966975552176150) (lf 783709904489005080) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 7822320306140008218676) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 84122371432581) (lf 3178821) (lf 1071957876786708536) (lf 84122371432581)) (node (lf 6509797393) (lf 10939760704) (lf 9076590809066900946982) (lf 6509797393)) (node (lf 8389140541) (lf 94568469331996) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 13422805064) (lf 8523604055) (lf 8523604055))) (node (node (lf 96217938911371) (lf 3482023) (lf 1108016360619688046) (lf 96217938911371)) (node (lf 10920724719606016802824) (lf 684626314640162832) (lf 9076897092324469669996) (lf 10920724719606016802824)) (node (lf 1035937878814244998) (lf 783713205037154334) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 1098963530357309448) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840616371656237060) (lf 878287699444989976) (lf 6789194529629104635916) (lf 83418980840616371656237060)) (node (lf 1450033) (lf 79173159223312) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 109962706092076) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 1130494775867523092) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 1130512369261789222) (lf 4630585349)) (node (lf 101715094462601) (lf 94564442988588) (lf 7674638258362913259556) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 7896026202248525037592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 954863182198341686) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 13624254603) (lf 3178833) (lf 1098986071620747332) (lf 13624254603)) (node (lf 1368227) (lf 109959619084355) (lf 7305739412282139934768) (lf 1368227)) (node (lf 4228309039) (lf 810733701276532764) (lf 4228309039) (lf 4228309039)) (node (lf 942115) (lf 112158642536524) (lf 942115) (lf 942115))) (node (node (lf 3288473615) (lf 3441021) (lf 8707601867903835865096) (lf 3288473615)) (node (lf 59926403915789) (lf 6420178585559972954128) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 963857187447767070) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 828747552983023628) (lf 16040960235) (lf 16040960235))) (node (node (lf 6641530511650192507012) (lf 954846689523949592) (lf 8781388847497343172622) (lf 6641530511650192507012)) (node (lf 1466419) (lf 954842294296150032) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 94566322274348) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826975031351) (lf 1130534358286712852) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221798021) (lf 3277089) (lf 1130504673351368752) (lf 13221798021)) (node (lf 1946329101) (lf 98960543318068) (lf 882795692824231972) (lf 1946329101)) (node (lf 12416639129) (lf 900803494800850968) (lf 12416639129) (lf 12416639129)) (node (lf 1810635) (lf 954863183003811894) (lf 1810635) (lf 1810635))) (node (node (lf 95117487743115) (lf 3277145) (lf 114359611883600) (lf 95117487743115)) (node (lf 3691372583) (lf 14362894422) (lf 1044931877553242160) (lf 3691372583)) (node (lf 1630403) (lf 109961632350236) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 117656066457686) (lf 7852597349) (lf 7852597349))) (node (node (lf 114908697059469) (lf 878287698908119056) (lf 9002803816279254106120) (lf 114908697059469)) (node (lf 103915460010125) (lf 7527046280379342618640) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 7896161313535881281566) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 1130537656284774412) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279848181778) (lf 13087506460) (lf 6051207677487115059220) (lf 84023517546408279848181778)) (node (lf 93089501971846011145191444) (lf 702645113075236888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 109962840309806) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007225) (lf 137998776336406) (lf 2007225) (lf 2007225)))) (node (node (node (lf 13355786375) (lf 3522869) (lf 1130537658700693552) (lf 13355786375)) (node (lf 999903581552459918) (lf 100066497658934) (lf 1062939679261392932) (lf 999903581552459918)) (node (lf 2056381) (lf 83571340214296) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 1032256) (lf 8389402717) (lf 8389402717))) (node (node (lf 7527046286980976582794) (lf 3228003) (lf 138005084799064) (lf 7527046286980976582794)) (node (lf 3825606695) (lf 117658683932758) (lf 8560181070686570725444) (lf 3825606695)) (node (lf 8412670172896167502018) (lf 963856090486456348) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 828747552714588168) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10134659219) (lf 900827137522073616) (lf 8707908112678497615880) (lf 10134659219)) (node (lf 91277957943850287122169894) (lf 810727104206766096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162629) (lf 7822230229749414133804) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941737) (lf 936833944174329870) (lf 1941737) (lf 1941737))) (node (node (lf 100615985488007) (lf 900809546275553310) (lf 6789140491931134230550) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 774702703086764056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 963865986225324078) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162371) (lf 792723702625468452) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90117) (lf 3260675) (lf 1130511269615927332) (lf 90117)) (node (lf 7895918115861830975622) (lf 10940039198) (lf 8560027923010472411158) (lf 7895918115861830975622)) (node (lf 65424767508531) (lf 7895981166252251250712) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106587159) (lf 7896026217641687826484) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 13355901063) (lf 3391803) (lf 891813891691561016) (lf 13355901063)) (node (lf 6509813789) (lf 112155286855744) (lf 9003056033251550101540) (lf 6509813789)) (node (lf 1466539) (lf 711654507326717980) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 117654187327552) (lf 8389369933) (lf 8389369933))) (node (node (lf 25840603750411) (lf 3309929) (lf 1130534363923857512) (lf 25840603750411)) (node (lf 7046750217) (lf 10939777148) (lf 936857580050448454) (lf 7046750217)) (node (lf 1630279) (lf 6420241643651337650206) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1130512367248523272) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 9664225296) (lf 6051207673089068548108) (lf 7748434236364146507923)) (node (lf 131403519221903) (lf 100065222246416) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 100067101294636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906513073) (lf 1130531059349127182) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 1204359) (lf 3244301) (lf 1130537657895387172) (lf 1204359)) (node (lf 1677893641) (lf 94562496806956) (lf 7231871364596804927524) (lf 1677893641)) (node (lf 105015777091735) (lf 7527082313574408159256) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553853078) (lf 117659824472116) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 1130512371275055172) (lf 7379382255801213173892)) (node (lf 6510092305) (lf 918844286085726280) (lf 8707691956389057855526) (lf 6510092305)) (node (lf 8389107757) (lf 783712101364776988) (lf 8389107757) (lf 8389107757)) (node (lf 6510338137) (lf 117661435084876) (lf 6510338137) (lf 6510338137))) (node (node (lf 783713206245908618) (lf 3211639) (lf 8559919828922833928200) (lf 783713206245908618)) (node (lf 7181033515) (lf 6420169578360718196752) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964805) (lf 810734802667208734) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 1130481581190922252) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670547) (lf 810737553325326360) (lf 6051198666989325418510) (lf 117108525670547)) (node (lf 3288719377) (lf 7822338300747308433424) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132620) (lf 7822338316140471222316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13724936101522781798484) (lf 1130511268542185492) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 4630814725) (lf 3326231) (lf 1044926383417786406) (lf 4630814725)) (node (lf 828746454143238280) (lf 95668450885678) (lf 9002803831672416895012) (lf 828746454143238280)) (node (lf 31339772813337) (lf 918817891968090136) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210304249880) (lf 109963377180726) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 24740957888523) (lf 3375445) (lf 108862053744710) (lf 24740957888523)) (node (lf 29140078338053) (lf 954875276826345539) (lf 8781478938181588418608) (lf 29140078338053)) (node (lf 12819292335) (lf 819740900531290140) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 14362312790) (lf 1876131) (lf 1876131))) (node (node (lf 44531361882121) (lf 3383707) (lf 7674593206973476683784) (lf 44531361882121)) (node (lf 90673421238057828838834188) (lf 86871082516496) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933703852041) (lf 900806793335734302) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 1130512367516958732) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309060) (lf 83571339976728) (lf 792711605648752654) (lf 7822230220957885309060)) (node (lf 16308936883) (lf 5829873772398985314328) (lf 16308936883) (lf 16308936883)) (node (lf 114912656949392) (lf 100067235512366) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577781943) (lf 1130494776001740822) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 936845489918836784) (lf 2617319431)) (node (lf 846763051944411276) (lf 12080144436) (lf 8560181053094384680996) (lf 846763051944411276)) (node (lf 516147) (lf 918817895189413912) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 13422362688) (lf 2056415) (lf 2056415))) (node (node (lf 95117487743109) (lf 3440987) (lf 1130533262801600592) (lf 95117487743109)) (node (lf 100617059360903) (lf 1335420) (lf 9076861030542101807152) (lf 100617059360903)) (node (lf 46734412128261) (lf 918820092333621276) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 698136016694919176) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697043081) (lf 774708755769425936) (lf 8560117987306438590472) (lf 114908697043081)) (node (lf 8707709976289488486564) (lf 783705504295010320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044945627757707400) (lf 963857190132301854) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911023) (lf 738675560569667598) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834835) (lf 85770363232284) (lf 7305649324896429572116) (lf 100615582834835)) (node (lf 101716973740181) (lf 711652308303462424) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 918829987938271278) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1040507) (lf 1071941933532561430) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 936838892849070116) (lf 155655)) (node (lf 7896026205551422750854) (lf 963857187447791646) (lf 9076536757075279380502) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 6715398552731947221016) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 954862082686713908) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 1677860873) (lf 3522875) (lf 101160975794203) (lf 1677860873)) (node (lf 4362330129) (lf 1597504) (lf 6789194543922755797030) (lf 4362330129)) (node (lf 2056363) (lf 711654509474201628) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 8456503360) (lf 14832803997) (lf 14832803997))) (node (node (lf 9961448981879765196806) (lf 3244397) (lf 1071986464089030764) (lf 9961448981879765196806)) (node (lf 3825508361) (lf 6346364587667236257808) (lf 1044949469739286608) (lf 3825508361)) (node (lf 98531217821732469624815622) (lf 7895981169550786134046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 137997836812296) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004497941) (lf 963859940119330832) (lf 7231862344203410636812) (lf 29139004497941)) (node (lf 131403384938639) (lf 819734305474789392) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 11543248940) (lf 114912724082885) (lf 114912724082885)) (node (lf 1712305) (lf 1130534357884059662) (lf 1712305) (lf 1712305)))) (node (node (node (lf 1335435) (lf 3162383) (lf 792724804284579878) (lf 1335435)) (node (lf 48932092846101) (lf 918841537910636588) (lf 8560036937906308562980) (lf 48932092846101)) (node (lf 100617327796375) (lf 810731502253277208) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 7896161325630509187124) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 900803498022609028) (lf 3260743) (lf 107762542116932) (lf 900803498022609028)) (node (lf 10625756967207180632080) (lf 13423370312) (lf 8560226090190170095654) (lf 10625756967207180632080)) (node (lf 12684992669) (lf 783712103512260636) (lf 12684992669) (lf 12684992669)) (node (lf 876645) (lf 7896161338824648720460) (lf 876645) (lf 876645))) (node (node (lf 9346855575561) (lf 3342711) (lf 9076473698983914684424) (lf 9346855575561)) (node (lf 11745452171) (lf 7379400270195359711248) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 7822239229252087496734) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908967) (lf 738675560435449868) (lf 1908967) (lf 1908967))) (node (node (lf 117108525703317) (lf 107212584779800) (lf 6789140487533087719438) (lf 117108525703317)) (node (lf 35737416605713) (lf 918813497277120528) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 117659287601196) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443547861) (lf 1130517865612050452) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 1071947981182058534) (lf 11074084997)) (node (lf 253979) (lf 11678277678) (lf 7674674287159932289060) (lf 253979)) (node (lf 4362543157) (lf 83569326686232) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 7896125297933001785398) (lf 778323) (lf 778323))) (node (node (lf 42334217674757) (lf 3359063) (lf 1062958374113345606) (lf 42334217674757)) (node (lf 125906229436549) (lf 112156629106755) (lf 7674728336952530599984) (lf 125906229436549)) (node (lf 4362543153) (lf 918820090991345692) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 1032316) (lf 1892515) (lf 1892515))) (node (node (lf 3288473609) (lf 3506559) (lf 9002758780282980319240) (lf 3288473609)) (node (lf 130303739125925) (lf 711647914283483152) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 918821191845249054) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 137998105247756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447000599) (lf 783715955829489692) (lf 936826793724870670) (lf 47832447000599)) (node (lf 1482805) (lf 702645109048705048) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 819750798149206062) (lf 16309199059) (lf 16309199059)) (node (lf 2023669) (lf 1130504671606538262) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4764852231) (lf 3506477) (lf 1044931880975925296) (lf 4764852231)) (node (lf 8117414155484147122316) (lf 98964502765620) (lf 936838888352776228) (lf 8117414155484147122316)) (node (lf 417819) (lf 10201333784) (lf 417819) (lf 417819)) (node (lf 1728667) (lf 963882476215304256) (lf 1728667) (lf 1728667))) (node (node (lf 112711552868493) (lf 3375457) (lf 1130537660848177232) (lf 112711552868493)) (node (lf 1035923583015338118) (lf 963886874261880867) (lf 8560181064089500958776) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 117658213859356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1130485978969063432) (lf 15638241477) (lf 15638241477))) (node (node (lf 936828446616682632) (lf 810727102260609040) (lf 8560172030501967134728) (lf 936828446616682632)) (node (lf 8707709976289488437388) (lf 783705506442493968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 783720897457799212) (lf 13758980235) (lf 13758980235)) (node (lf 16040960209) (lf 1130500273023090702) (lf 16040960209) (lf 16040960209))) (node (node (lf 118208171548823) (lf 783715955963707422) (lf 9076536755975767752724) (lf 118208171548823)) (node (lf 101716973625493) (lf 7895918115857467949080) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 11677728814) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020088513050675347516) (lf 1130538756467507222) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 137999715860516) (lf 548883)) (node (lf 31337759301653) (lf 89620801880094) (lf 891795195497594902) (lf 31337759301653)) (node (lf 93694038668630720082395158) (lf 95667712540696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 98964502741044) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 84122371432583) (lf 3473729) (lf 1130531062167699512) (lf 84122371432583)) (node (lf 4362313753) (lf 117653516083264) (lf 792724799788285990) (lf 4362313753)) (node (lf 4362575925) (lf 6715389547731715719196) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 117661166649416) (lf 6510338135) (lf 6510338135))) (node (node (lf 87420906365063) (lf 3244399) (lf 1108015261108060268) (lf 87420906365063)) (node (lf 7046897713) (lf 83572547584016) (lf 8781713156148537688168) (lf 7046897713)) (node (lf 127008023044231) (lf 95668115193886) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 1130533257969762312) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980732527781374738436) (lf 89619862372368) (lf 8560027917512914272268) (lf 83418980732527781374738436)) (node (lf 8781505959783715651726) (lf 954842291477413904) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 94566322012204) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662547) (lf 738675560972320788) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 872488965) (lf 3326223) (lf 882796796832153638) (lf 872488965)) (node (lf 48932092846089) (lf 954857684640227372) (lf 6789194542823244169252) (lf 48932092846089)) (node (lf 9076653869361651925158) (lf 7379517368183718068248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 98964503003188) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 5033287691) (lf 3391821) (lf 1062957274601717828) (lf 5033287691)) (node (lf 352291) (lf 963880282359513160) (lf 8707908129171172032550) (lf 352291)) (node (lf 4362592303) (lf 7527082315773431414812) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 963882476886474828) (lf 942183) (lf 942183))) (node (node (lf 1140973577) (lf 3375485) (lf 7674584199774221926408) (lf 1140973577)) (node (lf 26941055082509) (lf 702640715028725776) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 918821190502973470) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 1130494775330652172) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626117) (lf 10201096216) (lf 738668410120208398) (lf 99516339626117)) (node (lf 11879702673) (lf 9664692240) (lf 11879702673) (lf 11879702673)) (node (lf 1513254010118275088) (lf 954857685445673004) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023543) (lf 1130531059751780372) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3178785) (lf 1107976778201088038) (lf 13221601413)) (node (lf 1269907) (lf 95668451393582) (lf 9076626836764408348708) (lf 1269907)) (node (lf 11511056563710617616408) (lf 109961363914776) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 104576584825608356753915930) (lf 12214599734) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000834017446539126980612) (lf 3178841) (lf 1130537660177088582) (lf 81000834017446539126980612)) (node (lf 1026919682161262724) (lf 14228676692) (lf 8560181059691454447664) (lf 1026919682161262724)) (node (lf 614467) (lf 85770228989980) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 116556554829908) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 82209907429028706310520840) (lf 734170311808974864) (lf 7674638242969750470664) (lf 82209907429028706310520840)) (node (lf 130304007577765) (lf 6715389541134645952528) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 10603986974) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 1130533258238197772) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832446984199) (lf 918841536836894748) (lf 1071934784022446094) (lf 47832446984199)) (node (lf 64325255864357) (lf 7822122132363240767512) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309182611) (lf 95663954591790) (lf 16309182611) (lf 16309182611)) (node (lf 2023609) (lf 936833944711200790) (lf 2023609) (lf 2023609)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 1071953478740197424) (lf 9597689991)) (node (lf 855771350710796430) (lf 13087719478) (lf 9002947946860493013028) (lf 855771350710796430)) (node (lf 1548467) (lf 963853889584152600) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 14362001472) (lf 1810525) (lf 1810525))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 129752774836312) (lf 6346382602072256233604)) (node (lf 3825524773) (lf 116556554731587) (lf 8707908139066776682552) (lf 3825524773)) (node (lf 125908377215173) (lf 954848889352650780) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1130494775062216712) (lf 16443547845) (lf 16443547845))) (node (node (lf 936845489248239752) (lf 107212047908880) (lf 936823495189987336) (lf 936845489248239752)) (node (lf 61026184060943) (lf 7527082309176361648144) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388921925) (lf 7379508371979579588652) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958097) (lf 1130511268139532302) (lf 1958097) (lf 1958097))) (node (node (lf 100615985488019) (lf 89620801388574) (lf 9076861015148939018260) (lf 100615985488019)) (node (lf 134702322458773) (lf 6420241640352802766872) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 954858784957300782) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902398014) (lf 1130494776941264932) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 1130531060825522212) (lf 1204357)) (node (lf 5972893719) (lf 878297596391964716) (lf 1044917583902081046) (lf 5972893719)) (node (lf 93696104730989123407757334) (lf 783709906368053272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 900818887963639860) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 110510650499205) (lf 3195205) (lf 1130534360702631992) (lf 110510650499205)) (node (lf 6510092317) (lf 8322048064) (lf 7231952430489609371686) (lf 6510092317)) (node (lf 4094074925) (lf 7895981168451274506268) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 7896161336625625464904) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938911367) (lf 3195253) (lf 1130538762373087342) (lf 96217938911367)) (node (lf 10920940896786848202788) (lf 684626316519211024) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 8486466154191170060422) (lf 810734798640676894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1130537656016338952) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657363) (lf 734173610880778264) (lf 7674638245168773726220) (lf 86321931657363)) (node (lf 3288719405) (lf 79173293441040) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 7822320301741961707564) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329415253) (lf 792718756500865044) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1409392645) (lf 3326229) (lf 936839992360697894) (lf 1409392645)) (node (lf 101715094446217) (lf 107213927219244) (lf 792723700276658212) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 819738701508034584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565960) (lf 963870381587300406) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 11476787339) (lf 3211601) (lf 1130537660042870852) (lf 11476787339)) (node (lf 1400995) (lf 13690830883) (lf 7674674293757002055728) (lf 1400995)) (node (lf 4228309023) (lf 819740898383806492) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 117661971955796) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5435957263) (lf 3473789) (lf 9002749773083725561864) (lf 5435957263)) (node (lf 90671650296583557193433100) (lf 6641539514444890226704) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745221) (lf 86867861569566) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 1130504670935449612) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822122132367603810436) (lf 954870333587488792) (lf 9076536752677232869390) (lf 7822122132367603810436)) (node (lf 3691421747) (lf 963849491537641488) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 94566456492076) (lf 14027432137) (lf 14027432137)) (node (lf 13798700558169410289718) (lf 1130537656821645332) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 882802294390292528) (lf 7231862348606289805445)) (node (lf 4093878293) (lf 900818892459933748) (lf 8560172045895129923620) (lf 4093878293)) (node (lf 12416622745) (lf 900803496814116888) (lf 12416622745) (lf 12416622745)) (node (lf 2056413) (lf 963870382258569270) (lf 2056413) (lf 2056413))) (node (node (lf 112709673787531) (lf 3293529) (lf 138002668650576) (lf 112709673787531)) (node (lf 3154436103) (lf 1335392) (lf 1071953475720118320) (lf 3154436103)) (node (lf 1663171) (lf 7896107269240841109532) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 117656200675414) (lf 7047258181) (lf 7047258181))) (node (node (lf 97316511015049) (lf 711647908310794256) (lf 7231952413996934955016) (lf 97316511015049)) (node (lf 130304812884133) (lf 94567664025616) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 954849988864278558) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 1130538755796418572) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546404981246148614) (lf 954870333855924252) (lf 6125057704176870785044) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 702645113209454616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 7822320302841473335342) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443580601) (lf 1044920335768289302) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 1107982275759226928) (lf 10134610055)) (node (lf 8191210140077751713934) (lf 100066497888310) (lf 1071946878650351652) (lf 8191210140077751713934)) (node (lf 1564851) (lf 83571340443672) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 963886874261880896) (lf 6510321693) (lf 6510321693))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 138005219033176) (lf 7527046286980775231620)) (node (lf 3288653833) (lf 117656200593475) (lf 936856480538820676) (lf 3288653833)) (node (lf 7822338331541218279556) (lf 963856090620674076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1130504670667014152) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 918813493921341456) (lf 9076861008551869251592) (lf 12013707411)) (node (lf 97318524510375) (lf 810727106085814288) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 7896017206044386557996) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709713) (lf 1130517865209397262) (lf 15906709713) (lf 15906709713))) (node (node (lf 118208171532423) (lf 900806791725080606) (lf 7231862349700968775702) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 7379472332187444281368) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 95665833902126) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 1130500274499485732) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 891802896575283236) (lf 155653)) (node (lf 7896026205551489900690) (lf 10603749406) (lf 8707601875600417259542) (lf 7896026205551489900690)) (node (lf 31339772698647) (lf 774702705234247704) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 819754094670823476) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 13356032135) (lf 3440955) (lf 1130512370469748792) (lf 13356032135)) (node (lf 2080579601) (lf 112163272884288) (lf 9076843009546522525732) (lf 2080579601)) (node (lf 1466523) (lf 7526983236581629083676) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 117656066375744) (lf 6241755165) (lf 6241755165))) (node (node (lf 81604190059559036492267526) (lf 3342697) (lf 1130537662458789992) (lf 81604190059559036492267526)) (node (lf 3825606693) (lf 8456732739) (lf 8560226107782356140102) (lf 3825606693)) (node (lf 12027736550504451858498) (lf 774706001621647390) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986864231) (lf 936833943771676680) (lf 7986864231) (lf 7986864231))) (node (node (lf 1220629) (lf 13087408144) (lf 6125057699778824273932) (lf 1220629)) (node (lf 96218744414351) (lf 7896026197850478526480) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 7896026213243641315372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908945) (lf 1062934733740933134) (lf 1908945) (lf 1908945)))) (node (node (node (lf 1335431) (lf 3260685) (lf 1107975678689460260) (lf 1335431)) (node (lf 3825410069) (lf 900814494413422636) (lf 7305658340891777351716) (lf 3825410069)) (node (lf 101717107859607) (lf 98966247473176) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 12080382004) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 900799099506311300) (lf 3162439) (lf 936856485035114564) (lf 900799099506311300)) (node (lf 10625612833327407104016) (lf 918844288233209928) (lf 9002839861568947552294) (lf 10625612833327407104016)) (node (lf 8389107741) (lf 7527055294175667142684) (lf 8389107741) (lf 8389107741)) (node (lf 6510288977) (lf 13690994764) (lf 6510288977) (lf 6510288977))) (node (node (lf 783713206245908614) (lf 3252619) (lf 639585919782993928) (lf 783713206245908614)) (node (lf 11745468587) (lf 6641530507245635469328) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 819741997895434270) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 698139315498287116) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283283) (lf 819744752580083736) (lf 6051207674188580175886) (lf 117110136283283)) (node (lf 35737416622097) (lf 7896125277042280857616) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854107422429315212) (lf 7896125292435443646508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724904574675183108148) (lf 891797948303196180) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 78582687194285503361908741) (lf 3375389) (lf 1130531060959739942) (lf 78582687194285503361908741)) (node (lf 101165338640520) (lf 95662008434734) (lf 9076590807967389319204) (lf 101165338640520)) (node (lf 4362543159) (lf 10201071640) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 7896107283534492270646) (lf 778333) (lf 778333))) (node (node (lf 24740957921293) (lf 3391829) (lf 138001997561926) (lf 24740957921293)) (node (lf 88255274414894044026257412) (lf 954875284275494988) (lf 9002839867066505691184) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 819740902410338332) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 14362329174) (lf 1925351) (lf 1925351))) (node (node (lf 3288473613) (lf 3408255) (lf 747672310840082440) (lf 3288473613)) (node (lf 90673421238059478307602444) (lf 7822131135164449013776) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874249) (lf 112160789856286) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478797) (lf 936833944040112140) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1237015) (lf 734173611149213724) (lf 7674737325460087685134) (lf 1237015)) (node (lf 12282388627) (lf 6346382606463792283672) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7822239238048180518958) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 792718756635082774) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 1130517867491098672) (lf 4764803079)) (node (lf 990878240020267148) (lf 954862087988478004) (lf 8707755005684329529380) (lf 990878240020267148)) (node (lf 516139) (lf 918817895323631640) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 109957605818432) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787525) (lf 3490139) (lf 1071971070926241872) (lf 112709673787525)) (node (lf 127005875364007) (lf 1015875) (lf 7305793459875714990136) (lf 127005875364007)) (node (lf 97926681115943860034904130) (lf 918820094212669468) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 698139315229851656) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559501) (lf 774698305241579536) (lf 7305793433487435923464) (lf 114910844559501)) (node (lf 8707655931444491223180) (lf 7527055287578597376016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249747592) (lf 86869740879902) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407344877742) (lf 747682759824424974) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879251) (lf 774708756708950046) (lf 7674584206371291693076) (lf 118207768879251)) (node (lf 99517816152213) (lf 7379409281792660979736) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 918829989951537198) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056435) (lf 1130534358420930582) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 548871) (lf 3449251) (lf 936838890701586468) (lf 548871)) (node (lf 1253401) (lf 89620801650718) (lf 6494001593950499291158) (lf 1253401)) (node (lf 65424633258007) (lf 783709902341521432) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 963869282075672628) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 4899086345) (lf 3350935) (lf 101165472350264) (lf 4899086345)) (node (lf 6509813777) (lf 116559171977280) (lf 7231916401692590342182) (lf 6509813777)) (node (lf 2056347) (lf 711654511353249820) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 8456732736) (lf 14832738461) (lf 14832738461))) (node (node (lf 9961448981879698046982) (lf 3260781) (lf 1130534364192292972) (lf 9961448981879698046982)) (node (lf 7046897701) (lf 6715299469142098378768) (lf 8781713142954398154832) (lf 7046897701)) (node (lf 12027736550504384708614) (lf 774706003769131038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 1044920334828765192) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801155093) (lf 963849490866397200) (lf 7305649320498383061004) (lf 46732801155093)) (node (lf 7010555477762724118670) (lf 900799095143661584) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 954857684640202796) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469257216176) (lf 1107970730014720014) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 1335443) (lf 3211535) (lf 1130500274633703462) (lf 1335443)) (node (lf 3825410057) (lf 11544059948) (lf 8707610890496253411364) (lf 3825410057)) (node (lf 105015642742935) (lf 810731504132325400) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 954862083492184116) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1138699) (lf 3293511) (lf 138001863344196) (lf 1138699)) (node (lf 1335331) (lf 954873083104755784) (lf 8707800042780114944038) (lf 1335331)) (node (lf 103915929829532) (lf 783712105391308828) (lf 103915929829532) (lf 103915929829532)) (node (lf 942181) (lf 954875277631717452) (lf 942181) (lf 942181))) (node (node (lf 1140973581) (lf 3449251) (lf 6125057697579801018376) (lf 1140973581)) (node (lf 15772016811) (lf 85771570872336) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 7896026205547059920926) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 738667312957390860) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190661) (lf 900803493190197272) (lf 7231862345302922264590) (lf 99516071190661)) (node (lf 4362477585) (lf 116557896908816) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395921) (lf 11543511084) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443547829) (lf 85222083985428) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 1130534359494672422) (lf 13221568645)) (node (lf 221195) (lf 13087653934) (lf 828752497295687716) (lf 221195)) (node (lf 35737953542169) (lf 83571205734424) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 918834385984782390) (lf 778315) (lf 778315))) (node (node (lf 42334217805837) (lf 3408215) (lf 1130533262130511942) (lf 42334217805837)) (node (lf 810742502000967812) (lf 112158508154947) (lf 882802289893998640) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 10469507100) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 963886874932985940) (lf 1990891) (lf 1990891))) (node (node (lf 5435957257) (lf 3539327) (lf 6789194527430081380360) (lf 5435957257)) (node (lf 130303739125901) (lf 711647914417700880) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 918821193858514974) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788191944845590604) (lf 1044920335097200652) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 47830836371475) (lf 810737553593761820) (lf 8560226076996030562318) (lf 47830836371475)) (node (lf 29140480991253) (lf 7379400274593406222360) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 918829986595995694) (lf 14295916691) (lf 14295916691)) (node (lf 16577896681) (lf 1130511268676403222) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2617434119) (lf 3359023) (lf 1130531061630828592) (lf 2617434119)) (node (lf 1302559) (lf 100066497396790) (lf 8560226089090658467876) (lf 1302559)) (node (lf 352283) (lf 10201563160) (lf 352283) (lf 352283)) (node (lf 2056395) (lf 112156629106752) (lf 2056395) (lf 2056395))) (node (node (lf 95118293049477) (lf 3408225) (lf 1130538760359821392) (lf 95118293049477)) (node (lf 1035927981061849222) (lf 963886879429279828) (lf 8560226100085774745656) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 10469769244) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 738675560167014408) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638247921714299016) (lf 819744752043212816) (lf 7674737322161552801800) (lf 7674638247921714299016)) (node (lf 1433647) (lf 783705508455759888) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 95669054717996) (lf 15772246155) (lf 15772246155)) (node (lf 1958121) (lf 828747553117241358) (lf 1958121) (lf 1958121))) (node (node (lf 100615582834823) (lf 810734798842003486) (lf 6494001592850987663380) (lf 100615582834823)) (node (lf 134702591025317) (lf 711652310450946072) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 11677958190) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050675216444) (lf 747687700647411739) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 1044925280483049499) (lf 77978150488493595035746308)) (node (lf 48929945346069) (lf 86869740642334) (lf 8560181045397803286550) (lf 48929945346069)) (node (lf 93696104730989123407855654) (lf 7822203197156533583896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 7527172400960118521908) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 110510650499207) (lf 3522881) (lf 1062950677531951160) (lf 110510650499207)) (node (lf 6509797401) (lf 10939531328) (lf 8560081975002093977638) (lf 6509797401)) (node (lf 4362575917) (lf 774704902110019612) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 13422559304) (lf 8523620447) (lf 8523620447))) (node (node (lf 96216999387271) (lf 3285391) (lf 1130538762238869612) (lf 96216999387271)) (node (lf 7046832137) (lf 7822104113566684741648) (lf 9076861061328427384936) (lf 7046832137)) (node (lf 1035945575462789314) (lf 7895990176750040891422) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 1071941932593037320) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840616371656237074) (lf 79173293465616) (lf 6494001588452941152268) (lf 83418980840616371656237074)) (node (lf 8781505959783715618958) (lf 963849490866372624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 94566456229932) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 1130493676355878932) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 1130511269750145062) (lf 1409359877)) (node (lf 84122774184073) (lf 963864889196724268) (lf 7231916400593078714404) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 7527091320773662916632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 918834384642506806) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 9597722763) (lf 3457357) (lf 1130533261996294212) (lf 9597722763)) (node (lf 417827) (lf 963880284506996808) (lf 9076861025044543668262) (lf 417827)) (node (lf 4362592287) (lf 98966515908636) (lf 4362592287) (lf 4362592287)) (node (lf 843811) (lf 963882478899740748) (lf 843811) (lf 843811))) (node (node (lf 26939175854089) (lf 3391869) (lf 738665111585325064) (lf 26939175854089)) (node (lf 59926672416805) (lf 702640715162943504) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852101) (lf 10603724830) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908937) (lf 792718755963994124) (lf 1908937) (lf 1908937))) (node (node (lf 117108525670533) (lf 13087473688) (lf 8560027918612425900046) (lf 117108525670533)) (node (lf 11879686289) (lf 9664708624) (lf 11879686289) (lf 11879686289)) (node (lf 1513262256791060496) (lf 963864884700430380) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 69826975260727) (lf 1062934734143586324) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074183301) (lf 3211553) (lf 1130538757541249062) (lf 11074183301)) (node (lf 1269899) (lf 819754099167117364) (lf 7305793448880598712356) (lf 1269899)) (node (lf 101717107974297) (lf 7822320290746845429784) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 12214829110) (lf 1827037) (lf 1827037))) (node (node (lf 81000834017453136398098436) (lf 3211609) (lf 1107994370387132486) (lf 81000834017453136398098436)) (node (lf 8412526040113556504708) (lf 14362001443) (lf 936845485422542896) (lf 8412526040113556504708)) (node (lf 680003) (lf 85770363207708) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 116556689047636) (lf 1876069) (lf 1876069))) (node (node (lf 79724190736521) (lf 684626312694005776) (lf 792708307113869320) (lf 79724190736521)) (node (lf 103915728511117) (lf 774698305040252944) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035269) (lf 10604216350) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676941) (lf 1130534357749841932) (lf 15906676941) (lf 15906676941))) (node (node (lf 84022336846697872777953286) (lf 10940022812) (lf 8707908115977032499214) (lf 84022336846697872777953286)) (node (lf 64325255864341) (lf 7895909108658213191704) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 95665967857710) (lf 1744981) (lf 1744981)) (node (lf 16577798329) (lf 1130517865746268182) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 1130534360165761072) (lf 10134560903)) (node (lf 999886538786652302) (lf 954863187500105782) (lf 9076734923155465437220) (lf 999886538786652302)) (node (lf 1548459) (lf 963853891463200792) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 786496) (lf 6510321749) (lf 6510321749))) (node (node (lf 7526974222789667537028) (lf 3162467) (lf 138004547862616) (lf 7526974222789667537028)) (node (lf 2617548809) (lf 116556688949315) (lf 9076861034940148318264) (lf 2617548809)) (node (lf 117111478853765) (lf 954848891231698972) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 792718755695558664) (lf 16443547813) (lf 16443547813))) (node (node (lf 1204243) (lf 900809545336029200) (lf 8560226073697495678984) (lf 1204243)) (node (lf 61026049777679) (lf 98965710602256) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162635) (lf 7527082324569524437036) (lf 59928820162635) (lf 59928820162635)) (node (lf 1958065) (lf 891797947900542990) (lf 1958065) (lf 1958065))) (node (node (lf 118208171532435) (lf 86865915412510) (lf 6125057705276382412822) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 6641602569237720039448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364932) (lf 954858786970566702) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14093884496544365527102) (lf 792723697592205339) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 1062939682415673380) (lf 1335429)) (node (lf 31337759301641) (lf 810742501865848876) (lf 9076861016248450646038) (lf 31337759301641)) (node (lf 93696104730988573316399126) (lf 783709906502271000) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 112162266251316) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 110511187370117) (lf 3227973) (lf 1130537659237564472) (lf 110511187370117)) (node (lf 4362280977) (lf 10939777088) (lf 7674674288259443916838) (lf 4362280977)) (node (lf 4094074909) (lf 774704904257503260) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 963880277863219272) (lf 8523603999) (lf 8523603999))) (node (node (lf 6420178585566483398790) (lf 3277173) (lf 6493884492663606050824) (lf 6420178585566483398790)) (node (lf 1400875) (lf 684626316653428752) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 7527082316872943042590) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 1107970729612066824) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190675) (lf 711652308504789016) (lf 8707691942095406694412) (lf 99516071190675)) (node (lf 35737416622125) (lf 109960827043856) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 7896107278036934131756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329415221) (lf 1130500273425743892) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 2483134469) (lf 3162391) (lf 1130517866820010022) (lf 2483134469)) (node (lf 828746454143238280) (lf 94568939749420) (lf 8560081973902582349860) (lf 828746454143238280)) (node (lf 1515577) (lf 819738703387082776) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565912) (lf 100062001102902) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 13624270987) (lf 3244369) (lf 1130538759554515012) (lf 13624270987)) (node (lf 1466531) (lf 13691543628) (lf 828759094365454384) (lf 1466531)) (node (lf 8523341879) (lf 7527091322972686172188) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 14227865684) (lf 1892581) (lf 1892581))) (node (node (lf 44533509398543) (lf 3506557) (lf 6494001586253917896712) (lf 44533509398543)) (node (lf 90673421238059478307651620) (lf 6715326490739862650896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166948361) (lf 86869874835486) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 882790748511567884) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957885309074) (lf 89620398997528) (lf 747675609374965774) (lf 7822230220957885309074)) (node (lf 7717953587) (lf 79173159485456) (lf 7717953587) (lf 7717953587)) (node (lf 114912724066449) (lf 98967723868206) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880279) (lf 738675561106538518) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1105927) (lf 3162407) (lf 1130511270421233712) (lf 1105927)) (node (lf 6241361941) (lf 918833290969448500) (lf 9076680879959936892964) (lf 6241361941)) (node (lf 101717040857240) (lf 112160387203096) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810587) (lf 963870384271835190) (lf 1810587) (lf 1810587))) (node (node (lf 95118293049483) (lf 3342681) (lf 1044949473161969744) (lf 95118293049483)) (node (lf 6912598055) (lf 786499) (lf 8707908134668730171440) (lf 6912598055)) (node (lf 1728707) (lf 900805693824106524) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 8456732768) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697059465) (lf 734173610343907344) (lf 7305739390291907379208) (lf 114908697059465)) (node (lf 130303739076749) (lf 774698307187736592) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 954849990743326750) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 698139315632504846) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279848181766) (lf 963877533110681628) (lf 6493992585651732906004) (lf 84023517546408279848181766)) (node (lf 93091568025198314593337364) (lf 6346391613663047041048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 112161863598126) (lf 64327403610133) (lf 64327403610133)) (node (lf 1908921) (lf 1130531059885998102) (lf 1908921) (lf 1908921)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 1130538758212337712) (lf 11208351879)) (node (lf 2080612377) (lf 100063880175670) (lf 1098968476817227812) (lf 2080612377)) (node (lf 1564843) (lf 6346391615862070296604) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 116554675683392) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046286980976582788) (lf 3211625) (lf 1062977065811017832) (lf 7527046286980976582788)) (node (lf 7046832167) (lf 10939760736) (lf 8560226106682844512324) (lf 7046832167)) (node (lf 8412634141899923931268) (lf 85770229252124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 882790748243132424) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161191059) (lf 918813493921603600) (lf 6051171644292049518604) (lf 14161191059)) (node (lf 105015240155303) (lf 810727106220032016) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162573) (lf 810742497369554988) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906709681) (lf 85221681332238) (lf 15906709681) (lf 15906709681))) (node (node (lf 118209782210711) (lf 918823944785068062) (lf 7305649325995941199894) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 7527046284777389129752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 95665968119854) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 828752501791981604) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 1130512369127571492) (lf 286725)) (node (lf 7896026202252887867526) (lf 13087522846) (lf 8781388851895389683734) (lf 7896026202252887867526)) (node (lf 65424767508519) (lf 774702707113295896) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 819754096684089396) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 7305658333200028598407) (lf 3473723) (lf 936849887965347896) (lf 7305658333200028598407)) (node (lf 4362330137) (lf 1335360) (lf 8781713118765142343716) (lf 4362330137)) (node (lf 2056371) (lf 86871887822876) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 117656200593472) (lf 8389369885) (lf 8389369885))) (node (node (lf 9961376916589078724614) (lf 3178861) (lf 1108013062084804712) (lf 9961376916589078724614)) (node (lf 3288637449) (lf 5756068777307456864272) (lf 1044943972181147718) (lf 3288637449)) (node (lf 12027664485213765386246) (lf 7527046288075924013086) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 1130517864806744072) (lf 7449927751) (lf 7449927751))) (node (node (lf 29138736029715) (lf 954842291477438480) (lf 6493992581253686394892) (lf 29138736029715)) (node (lf 131403384971431) (lf 819734303461523472) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939107644646129676) (lf 819749696624312364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908913) (lf 1130533258372415502) (lf 1908913) (lf 1908913)))) (node (node (node (lf 1597575) (lf 3293453) (lf 1130538757407031332) (lf 1597575)) (node (lf 5972893717) (lf 918828887084204067) (lf 7674593222366639472676) (lf 5972893717)) (node (lf 135802102669479) (lf 7822230218754297856024) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 12080611380) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 900803497552822404) (lf 3211591) (lf 1130517868833275972) (lf 900803497552822404)) (node (lf 10625756948515482959888) (lf 13422362659) (lf 8560172046994641551398) (lf 10625756948515482959888)) (node (lf 12685058221) (lf 95667980976156) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 13691224140) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 783713206178758790) (lf 3277175) (lf 6789068426640514777096) (lf 783713206178758790)) (node (lf 11611234443) (lf 6715317483540607893520) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 7527091324072197799966) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1130484879725854732) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657349) (lf 89620398735384) (lf 6125057700878335901710) (lf 86321931657349)) (node (lf 4362477613) (lf 918813495263854608) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 918828888426643500) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662549) (lf 1130512368053829652) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 1062940781927301158) (lf 9463472261)) (node (lf 101165338624136) (lf 900815593925050414) (lf 7231952429390097743908) (lf 101165338624136)) (node (lf 35737953558553) (lf 954846689523925016) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 900819987475267638) (lf 761931) (lf 761931))) (node (node (lf 42333143965709) (lf 3424597) (lf 1044943975603830854) (lf 42333143965709)) (node (lf 99517413499013) (lf 963882481382768716) (lf 9076626843361478115376) (lf 99517413499013)) (node (lf 12819226783) (lf 819740902544556060) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 1015904) (lf 1990887) (lf 1990887))) (node (node (lf 5435957261) (lf 3441023) (lf 8560036922513145774088) (lf 5435957261)) (node (lf 97318390292645) (lf 7895918111459421437968) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745161) (lf 7822338308443889827870) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792478765) (lf 1130517865075179532) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 17044108140563) (lf 878288799225069596) (lf 891790797451083790) (lf 17044108140563)) (node (lf 16308953267) (lf 6641530511643681980440) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 7896026214343152943150) (lf 5839167571) (lf 5839167571)) (node (lf 135805995245751) (lf 1130500273559961622) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1543626759) (lf 3391789) (lf 96767425839152) (lf 1543626759)) (node (lf 990895282651873428) (lf 98966986031156) (lf 8781541981979301953572) (lf 990895282651873428)) (node (lf 516123) (lf 116558433779736) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 13690830912) (lf 1728715) (lf 1728715))) (node (node (lf 95118293082253) (lf 3539291) (lf 1130534362313244752) (lf 95118293082253)) (node (lf 819750800901554310) (lf 1032259) (lf 7674728341350577111096) (lf 819750800901554310)) (node (lf 97926090784102505085681668) (lf 918820094346887196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 1130484879457419272) (lf 15906709733) (lf 15906709733))) (node (node (lf 114910844559497) (lf 783715955024183312) (lf 7674728314962298044424) (lf 114910844559497)) (node (lf 8707709976289488486540) (lf 95667175669776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249731208) (lf 86869875097630) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960233) (lf 1130494775464869902) (lf 16040960233) (lf 16040960233))) (node (node (lf 87421443301511) (lf 774706001822973982) (lf 738671708655091732) (lf 87421443301511)) (node (lf 103916265447589) (lf 7526983234382605828120) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 116559910174766) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 1130537656955863062) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 155659) (lf 3457285) (lf 1130517866685792292) (lf 155659)) (node (lf 1677910037) (lf 86867861594142) (lf 8560081966206000955414) (lf 1677910037)) (node (lf 34638307581975) (lf 7379481339386699038744) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 98962489475124) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 4899151881) (lf 3375425) (lf 138001058037816) (lf 4899151881)) (node (lf 6510092319) (lf 116553870237760) (lf 7305703377987562766374) (lf 6510092319)) (node (lf 9224227824150015983770) (lf 6420241642551826022428) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 121510263619740) (lf 112163608428616) (lf 121510263619740) (lf 121510263619740))) (node (node (lf 87420906365067) (lf 3309933) (lf 1099008061853302892) (lf 87420906365067)) (node (lf 7046733833) (lf 684626312492679184) (lf 9076861048134287851600) (lf 7046733833)) (node (lf 127008023060679) (lf 6715398556030482104350) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1130531058946473992) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801187861) (lf 89619862126608) (lf 7674584201973245181964) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 918813493921579024) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871749) (lf 963864884029161516) (lf 130305886871749) (lf 130305886871749)) (node (lf 1990771) (lf 1130538755930636302) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 828753601303609382) (lf 7158066364012550996100)) (node (lf 5972893705) (lf 11543273516) (lf 9002758795676143108132) (lf 5972893705)) (node (lf 135801968320663) (lf 810731504266543128) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 963869282746941492) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 1006739467) (lf 3342663) (lf 1044942876092203076) (lf 1006739467)) (node (lf 303139) (lf 954873077803057219) (lf 1044926379995103270) (lf 303139)) (node (lf 1564735) (lf 783712105525526556) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 954875279510765644) (lf 827459) (lf 827459))) (node (node (lf 26939175854093) (lf 3187075) (lf 6493992579054663139336) (lf 26939175854093)) (node (lf 8633859947400709554314) (lf 7822122127965194256400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 819742000042917918) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 1130493675819008012) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235077) (lf 918841536568459288) (lf 7305649321597894688782) (lf 117108257235077)) (node (lf 97318524526737) (lf 117657408552976) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513262256791060552) (lf 11543756844) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443416757) (lf 137998642118676) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 1098969578946330662) (lf 10000375941)) (node (lf 1286299) (lf 95668451147822) (lf 8560118002699601379364) (lf 1286299)) (node (lf 3825639449) (lf 83571339952152) (lf 3825639449) (lf 3825639449)) (node (lf 680011) (lf 116560447045686) (lf 680011) (lf 680011))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 1071965573368102982) (lf 80999653353768227677749252)) (node (lf 1026919682631049378) (lf 112158642372675) (lf 8560172052492199690288) (lf 1026919682631049378)) (node (lf 565315) (lf 963856087936139292) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 963886876812034132) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398537) (lf 94568939282476) (lf 7231916385199915925512) (lf 44533509398537)) (node (lf 103915728511141) (lf 6420241635954756255760) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035271) (lf 116558836432926) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429720636300764741676) (lf 1130531059214909452) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 47832446984211) (lf 89620667170844) (lf 8707800029585975410702) (lf 47832446984211)) (node (lf 64324987412517) (lf 7526974227183351070744) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 11677466670) (lf 16309215443) (lf 16309215443)) (node (lf 16577896633) (lf 891797948437413910) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4764917767) (lf 3408175) (lf 1062946279485440048) (lf 4764917767)) (node (lf 2080563215) (lf 100060054945846) (lf 8707800041680603316260) (lf 2080563215)) (node (lf 94905178124558540946620442) (lf 10201579544) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 112158642372672) (lf 1663131) (lf 1663131))) (node (node (lf 112710479093893) (lf 3473761) (lf 127553751547992) (lf 112710479093893)) (node (lf 8486322024707295297670) (lf 963886881576763476) (lf 8707800052675719594040) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 10469998620) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 1130493675550572552) (lf 15906676933) (lf 15906676933))) (node (node (lf 936845489248256140) (lf 89619861864464) (lf 891787498916200456) (lf 936845489248256140)) (node (lf 26941189316623) (lf 6715425569931664982032) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 783720899605282860) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040927441) (lf 1130504671069667342) (lf 16040927441) (lf 16040927441))) (node (node (lf 118207768879239) (lf 819744752982736926) (lf 8560081965106489327636) (lf 118207768879239)) (node (lf 134702591025301) (lf 711652312329994264) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 11677974574) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088513050138345532) (lf 747687708499165220) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1044925283906158628) (lf 1106053)) (node (lf 1677910025) (lf 86869874860062) (lf 936831191771381782) (lf 1677910025)) (node (lf 93696104730989123407855638) (lf 7895990173451506008088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 109963242962996) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 110511187370119) (lf 3547567) (lf 1130533261190987832) (lf 110511187370119)) (node (lf 4362313745) (lf 6442999872) (lf 9002803832771928522790) (lf 4362313745)) (node (lf 4362575901) (lf 7527046286976412385308) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 13422788680) (lf 6510338079) (lf 6510338079))) (node (node (lf 96217938927759) (lf 3309935) (lf 1130537662861443182) (lf 96217938927759)) (node (lf 7046897673) (lf 7895891089861657165840) (lf 9076870070726705397868) (lf 7046897673)) (node (lf 963880284776317062) (lf 783713203023888414) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 1130534357481406472) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840614172431630340) (lf 734172511369134104) (lf 7674593209172499939340) (lf 83418980840614172431630340)) (node (lf 8781505959233624260750) (lf 79171280175120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 7527172396562072010796) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056519836713138) (lf 747682760227078164) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 891803996086911014) (lf 2483101701)) (node (lf 101715094462613) (lf 94568939520044) (lf 7305703376888051138596) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 100065759117336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 12214337590) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 11476770955) (lf 3490125) (lf 1130534361507938372) (lf 11476770955)) (node (lf 1351843) (lf 109962102554696) (lf 7231952435987167510576) (lf 1351843)) (node (lf 8523358271) (lf 7822230220953321111580) (lf 8523358271) (lf 8523358271)) (node (lf 942147) (lf 112158508318796) (lf 942147) (lf 942147))) (node (node (lf 44531361898505) (lf 3416479) (lf 8560027915313891016712) (lf 44531361898505)) (node (lf 59926672416781) (lf 6346391609265000529936) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 954849988058808350) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 1130500272888872972) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136348821) (lf 954852741401444376) (lf 8707601871202370748430) (lf 117110136348821)) (node (lf 97318457409680) (lf 954842292282884112) (lf 97318457409680) (lf 97318457409680)) (node (lf 1513262256791027728) (lf 963864886713696300) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 69826975162423) (lf 1130533258775068692) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 13221666949) (lf 3244321) (lf 828759098861748272) (lf 13221666949)) (node (lf 1286173) (lf 98966985769012) (lf 7674728330355460833316) (lf 1286173)) (node (lf 12416639157) (lf 7896107267041817853976) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 7896161326730020814902) (lf 1810643) (lf 1810643))) (node (node (lf 86321394720907) (lf 3227993) (lf 1130538759688732742) (lf 86321394720907)) (node (lf 1368103) (lf 14362001475) (lf 8560226095687728234544) (lf 1368103)) (node (lf 1614019) (lf 7527172387765978988572) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 116556689277012) (lf 7315726437) (lf 7315726437))) (node (node (lf 97316511015053) (lf 734172510832263184) (lf 8560081958509419560968) (lf 97316511015053)) (node (lf 130304007577741) (lf 7379472327789397770256) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 10604232734) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676909) (lf 1098963530625744908) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517438318590189256710) (lf 10469531676) (lf 9076861011850404134926) (lf 84023517438318590189256710)) (node (lf 64324987297813) (lf 702645111196188696) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369477) (lf 7527172397661583638574) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007273) (lf 85222218203158) (lf 2007273) (lf 2007273)))) (node (node (node (lf 11208302727) (lf 3506485) (lf 1098975076504469552) (lf 11208302727)) (node (lf 999903581552459926) (lf 954863182198366262) (lf 1044925280483475492) (lf 999903581552459926)) (node (lf 1548443) (lf 83571205996568) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 1015872) (lf 6510321741) (lf 6510321741))) (node (node (lf 7527046280383705464964) (lf 3195235) (lf 138004682096728) (lf 7527046280383705464964)) (node (lf 7046750245) (lf 117658683703382) (lf 891820484265033796) (lf 7046750245)) (node (lf 117111747289221) (lf 963856088607408156) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 1130500272620437512) (lf 15369543845) (lf 15369543845))) (node (node (lf 1543675923) (lf 900799095143686160) (lf 1044909887320686600) (lf 1543675923)) (node (lf 91276186993368266130636814) (lf 7822230214356251344912) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551710789) (lf 98967589650476) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040730801) (lf 1130512367651176462) (lf 16040730801) (lf 16040730801))) (node (node (lf 118209782145171) (lf 107212987432990) (lf 6493992586751244533782) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 6715389545532692463640) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990909030104334484) (lf 963865984212058158) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 115457101795695841518534718) (lf 792723704772952100) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1130533259848810532) (lf 1597573)) (node (lf 48929945346057) (lf 810742495423397932) (lf 6494001601647080685604) (lf 48929945346057)) (node (lf 101717107957927) (lf 6715425574329711493144) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 918833286473154612) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 110511187435657) (lf 3260741) (lf 1130538758749208632) (lf 110511187435657)) (node (lf 6509764625) (lf 8456265792) (lf 828753596807315494) (lf 6509764625)) (node (lf 8389107765) (lf 774704906136551452) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 109959485063240) (lf 14967038111) (lf 14967038111))) (node (node (lf 711647915559436422) (lf 3309941) (lf 6789032397843495747592) (lf 711647915559436422)) (node (lf 3154485291) (lf 5829873768000938803216) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 98966650126366) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1130538755527983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108257235091) (lf 878288798956634136) (lf 8781587004781436207116) (lf 117108257235091)) (node (lf 26941189365777) (lf 7896107262643771342864) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117504253868195217548) (lf 900814491796176940) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329300533) (lf 1130504671472320532) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 4630618117) (lf 3211543) (lf 91269867700262) (lf 4630618117)) (node (lf 84122707067016) (lf 94566456254508) (lf 8707655926492527198244) (lf 84122707067016)) (node (lf 35737953558581) (lf 819738703521300504) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691760790363645214744) (lf 100063880151094) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 7453250302387237781643) (lf 3260753) (lf 936857584546742342) (lf 7453250302387237781643)) (node (lf 1351717) (lf 13690830915) (lf 8560118009296671146032) (lf 1351717)) (node (lf 8523341871) (lf 100066027552796) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 14228111444) (lf 1925349) (lf 1925349))) (node (node (lf 1140957193) (lf 3539325) (lf 6789149491433807593480) (lf 1140957193)) (node (lf 90673421184014633310388236) (lf 711647910256951312) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259970569) (lf 109961766567966) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 1130511268005314572) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230218758660702340) (lf 83569326710808) (lf 9002758783581515202574) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 79173293703184) (lf 12282405043) (lf 12282405043)) (node (lf 14027432081) (lf 810743596881182766) (lf 14027432081) (lf 14027432081)) (node (lf 16577880247) (lf 1130493676490096662) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 891809493645049904) (lf 1006706695)) (node (lf 85837127663780156267462668) (lf 918833285130903604) (lf 7674737337554715590692) (lf 85837127663780156267462668)) (node (lf 499755) (lf 7822338305145354944536) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 100063880413238) (lf 1827027) (lf 1827027))) (node (node (lf 112710479093899) (lf 3359067) (lf 1130531063778312272) (lf 112710479093899)) (node (lf 56628540203047) (lf 1597536) (lf 9003056039848619868208) (lf 56628540203047)) (node (lf 1613893) (lf 112160655638556) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 698134917183275016) (lf 7852630117) (lf 7852630117))) (node (node (lf 114910844559503) (lf 711647910458277904) (lf 7674674271766769500168) (lf 114910844559503)) (node (lf 130304812884109) (lf 774698309066784784) (lf 130304812884109) (lf 130304812884109)) (node (lf 936859236700815496) (lf 963857188119035934) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1648378493627318318) (lf 698140415144149006) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 84023517546408279781031942) (lf 89620667432988) (lf 6789140490831622602772) (lf 84023517546408279781031942)) (node (lf 93091568025198314593222676) (lf 6420178589958019465240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 7822338317239982850094) (lf 64327135043605) (lf 64327135043605)) (node (lf 135256306679992) (lf 1062934734277804054) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13355835527) (lf 3277113) (lf 882806692436803640) (lf 13355835527)) (node (lf 2080612369) (lf 109955995164736) (lf 1107975676206186532) (lf 2080612369)) (node (lf 1564827) (lf 6420178592157042720796) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 116556554731584) (lf 8389369941) (lf 8389369941))) (node (node (lf 1171471) (lf 3228009) (lf 1130533264412213352) (lf 1171471)) (node (lf 3825524745) (lf 8322285635) (lf 1044942872669519940) (lf 3825524745)) (node (lf 8412670170696942895236) (lf 85770363469852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 1130511267736879112) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013723795) (lf 918841536031588368) (lf 7674485122781442850828) (lf 12013723795)) (node (lf 97318524477583) (lf 819734301314039824) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 810742499248603180) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941713) (lf 137998239465486) (lf 1941713) (lf 1941713))) (node (node (lf 118209782145159) (lf 918821190502998046) (lf 7674584207470803320854) (lf 118209782145159)) (node (lf 9002857885867424645268) (lf 94568200896536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 95665968349230) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3219847) (lf 1130504672546062372) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p40929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24bc48a8815108251daa3cc0b502ae0482a3bc091000a076aa3ac3710ebd51ce21382eca8e3133c01c84eaa73308dc9cc546f88020bb2a36c32d091d51ae92b854b0a314f469e8889aa8d300e4a21546784de46c2a32c7170bdd518e913871728c30ae4176545f89a21c2c303850aa8b70e049d052a9a552516c899807924be14bc935545b826614cc8d8807f24bd4aa602e945b226601e403a807724be47fc95484d124d61824a2ed44f0a15516e09991b100fa0c0c91354598822515e3e99274a8ab4d74453545387de06faa28c8e910c1513e4569449a8921ca2a26c6610b39512e00b80210dae51321abc3572895513693786db06ae495ca25c59b01ed1b363668764a89323a44815447a76e23eaa22c42924e9510e26786e30bb213aa9e1c5d924e5188e26c854d27851886310865f0c4551060429378a87f172430f543d8bb613aaa1cd4332872076a994c4d7265150ee268850b03ae50e6a1188aaa86f087ca1ac60918ad50ce385860d0a1550c603a80a688731c7c03c851a886f10dc23d8438a85f011c0aa93fea85b019c13781d6a857019c0578014a853249441754278036005c1005425802e080a28ac4d90a29508e48a884087ff01fc28c43fb87fe11cc1fd535b810a4d6aa10c1eb0d3e187a708c1ab0d1617e26b8cd7f1c22128c6b84d7f8932124c24a8d7e8413011c050802101ed081610480230409507e15b8051059950760bc81b8a83700a406f932ea8331f8434180c90b121d2ca0bc341282b24ec434c91910d1504e3e59272a8231bdc16a45ed8bda19c2a07c0b501e550363ad940b8eca1e32177c4c5098e0bbaa04c4c30861501e0bc8202a80b0a8c62252a98e021c0c954540382f206faa00c0b50241047605a811ca7ff02d407b53fba7fa4fec63553fd85460a7c62253fb853a39d29dfc46f277e24ca9f8c1a327e14fe614f89a6a7ef11bc44b888aa7eb105c9f9c94710fb24b443e53f18d164c729f7d3ef27e20a8c1468be2a7e34fbc5f6828b18954fbe142829f053a34ea134c24f04d1070e0e182a3053e0a645e5429185220a74145829717850a461488bcb04fe2f8a148c2850522320a9f6c0b501e94fae12a824f01e9172e2e58796a7d3229c48dc93112354f9e05a811ea7cb0aec193802ea7c70dbc5b153e1804a1b4a9efc70f27bb1344284491d922a24729edc3bf091d4f6602b81baa7af0ae438e86d2a7ab1c7403b82eaa7a70dbc5b353d19262205a9e7d3b711714f36452892f10294f2e2a2852b1e054f2684e83d11f754f1e2f093c59272231e49688c6a787013427f47958da61f943ca8670a78324bc3fc53bf928622029dec4b309991fae24c87eaa777133c27453b989a214129dbc92f11494ed632e866f0b3d1fae3f087eaa33704fc0a6814b23351fa63f087e88f271f943c953b3899e1b6c29b84e897a709645e947938f2619c207ec179037503e607c801901f94cae262932aa7631a24276859e8b13128c3a587ee84ef094413b45858b0a191c2c453af8cea18cc35341c383862f5c14b8c4a83870a4414e8cd0837b06f400d81c2a75b0adc02586f507da0b4a055c0ab002e02a23ffc07501511ff600a87ff0ff94e0e4a088ea801b00340009382a7571c7c28e53a98dd613e29d3c2b905d517be15c85eea74b0dfc9d1c2b90e460baa2f7c42505d917ae2f585ef0ce14e8615c871705d54e7e34485a2a73b1ebc3ef539b89b2153c38a851a91b30efc2194805900a236431f537f849e4dfa9ccc179040d21fe48a887ea72f0ae4173539585724d6a9c9c4d7056e016401753918a964e1a9c7c6ef0b32140248fc32506c121e6005800110f120de4988836922324bc4884807900e247a7c4cf8b1f1219c29c6c6f700b213f29c5c8e9114121e60cb88790c7d4e262a793878e2a4df29c2c5db18a920ee0bd848e901723740c9880b107502fe12a80be86f70df41bd848ea70718fc9aa84eaa703245446c537f8ce211e4135451789b2145a9bec4d90a314dee38d8723071d4de626c87230a314dde39082eca6eb05e410053738956099a9b8c56b017d4dbe0da81a3005d06be0cf81af005d4db6192839284cf1a2c133536b8d1217da9b4c71f26cf136428e536589b21c8c28e536385721c8c1775361913a208e4928822a6bf227c9a9c9151071242e492890a90f34d4c41b4813902621e29aec93111354d6e39182eca6b3242c492889c9197250c4654867926e219a468c8cb128624ca467c8f311a1203640688cea6af18fc9aac89b26a724c446a531f8d1a4c7a9a8c89b126223f29a7c25104aa047a9a6c875125a24e29a5c325071d4d264a08932a68f10ec2418396a68b03bc134534385760af42475341864a0d9a423c937108d4cfe99984cc9b3f126424a8d9ea67b046c13c4979912221ce49b887292eb25e44ba802ea677171c30953398106146299bc3bf266b0c94253848ea66724d44485331895206a498e532f84d2099425481bea65b06c4123532b84a207a413b53298de613fa42ec92f10b9048e0918021024923d64a684cd112b204c44a47fb8ff623d435d4871923221c2436c94310d94c9e0bc802ea64b094413c53238b9217e249ac9371269213e4a1884e90a323cc428494192862502990c9411286223a98fc24f01e212ac13448119022212a133c24f0356099a98ec24f04cd4c6e3a084890ce1) (ReplayFast.packedGroup 6 0x533626c80830c32146a382d26d26e21c5426c80a90a3e1c1491354778d1217e2a28c7151247136428c48f7a6e249b438a80a90a3e136447b851980f2146247bc8f728ee489a47bd26d26e21c5426c80a90a3e1c16042851880231c1439b87bb124624ac498888d11ee210c35d801103b54dc6936925f09a2533402e94cf226601d403b91ff244e1c3c9b8924b0faa1f6c935927524e6182420894d0a6e35334a67913300ee489c03a91ff080a497c38782b100e646c402e84d124da49ac304937124721dc4938837528a153463c887bb124e2454455850ca99f497c054853124d54dc6a66807726e124264988908a99b49b43ee925f24da1e1ca66545185c2514428654cda4da492c91c94cd0e2e4dc2a66d239015249ac291925724da147c29891332496402c27f937185f2489a27fc4d70dd6013427f84fd0d120ae417580a7014a4dc43eb85f90ef2199c2e685a301b600baa65c6e30bbe1e92a64c26d040552ee0688375103e52e6084882b925e20aa489c9251225520e19b86e10afe524a440c00f03a909864a1888108dd02a693680a900ba0984042808300f201fc91391ff226646c415894830faa1f6c935927524e6087c208870d0c161e443dd892712562454446885f1036210c17081db03ba00140808090a9070214913807928ef44cc17f924aa01f086ca554c0f97ca403c607546382ee08542ed8041032d098693680a90fba0982a1cc13301214f0ea508508a01f131c1394261a4be134402e924b04c201d403b807323fe489c8d884050e1e49ac11086090a1622ac48a884104de0772130d24b2266403c9259133010201f48ff91b10266497c935913304c252ea2ffc40103a9141e26885068a0b1834204943884c31024a3b40a9a4da098489994c7015105ee9af94ac81530984899926d02f61f7492f812924964f0ca3191ff015202842ac804924d6495c8f2822b0a0a17fc9135463825201bc05480a128c61564024926b24ae47941108609296d4f0e925925f041a53242ac926b24ae4f0c11a91e52972141626882b90e2e0bb4200842f24ea1c2c3038504a787497ca64855924ae49ac106924b23fe01bc304946327861c2ca5d53c389a2142c4529483125e49d446987cd278618faa31c401080a518aa64d24b025249ac0528047231e051409692392362522ca5c417b84c244cc936817b298f136438a85530a31531615c935aa9871f1421b54c1846a029a0bdc261226649b43ee817aa97f012405045ffa4ae49ac92591e50bb652fc93a87cd24e60fec1ea8c270bf717ec32b85fea97f1c3c2688607080e14162ed80410c7e235446d893111d2226c49484eb0d5a1eea0bdd25f0a0a05eaa5ec031009a012492b91e50dc60f542ef84eb100e1e92282d24b24d61414a5cd227297252ee3e89274a9731c3c0388607080e520ca2f4505a4d6134415c871705da100421792750e16181c2829483915a23a449487bb0f22520a0bdc73502f552de0bb85db03b618fc421888d11b905ee8ff924b02f6083410991e5286b0124053417ba3fe497c0bd922724961014387806f09a249ac304850b1156245442081db03ba0be40bb923923ca0124052815b28cd05ee8ff925f05721c5c176817b24d652d4a1a417b8e2e0ae417691ff24be49ac30494b5173e47fc9358609156a1c5c15c82ed05d6130c04c82411a820444017817b0fa210d26a0d1ff201646c4139826f1a8152d63e28620a6e3135c37584fd09fe067c017832b01b604449b854b3844e4792a58c22724d552be10d926aa95352a445454458c02181ca228206a95b00fc0bb85db04b2064aa55c06b09a21824137850b287622a400794a9924a20bc08254a789ae13faa52c23124d5528e9ee94a18212527ea1488a8a93b1a2c132549b8cce198430d549989060e32a43c0410bb605dc27581db11325216497883c84c349b4a438260a01f0bfc91346af89ae014ca4243e98d5e1ab4354860d28661024456900f0f750f8e1f483e3091d521e3ee924b05fe0c4491394872471525e8d8812b231d525644d85db1262235432154938e6e1d3aa48c3ef037904761b6826d0239523e0bb81daa91b1734338548b86fe4e82a44c6c90d9600baa28d4511159521e9d0837f026646c2a42c59b09f9185630a8670a8b749c4284c70727b9098693682610a12516c93745098dbe49cc3ed926b24960bfc9138717290a142492f547f83e20912a3ec06528bd0986936826128b751f4a2d5477843e1c2ca3b547d86221df491c451d8c021472a35c93111ee1aea807c8e912510986130947e900f201c4504921925e2482130d47d201e49d438a84d924de0ae417682eb0802130c9359485249617bc20f91ff0c160984a3554858e2a0ae41758311046648e41bf91b100be52149c89256a90b00e404888171262226ca2194838fae49ca807c71509b21f5492582ff244e0ae417684e98f8a1472130c21f00c2403c80584cf0072024440b8815126224bc44d883d288613a427581db24e615fc2ea85db02ea463c8f2804f07de00bc0e080b704c2123aa40d3d1012151f692f947d0e2e51fe91382ff28b551f6935850928b71f74925450980ca134417f83110466489c91c82b905d6516c1b6837f24e246c43838509114a22a44978925102a20bc0488003021151ee456875f11d2245aa3bc06509a2182428588a51156)) (q (ReplayFast.packedGroup 6 0xc04925944528b950e6935821b05d94cde17e92388d5f1bbc357488989864cda425c84b08de218e479888884f3489c176886323ca09e4a1c53d5a9d2004a13cc00300ee534400987270aba135c10680490142402ca57827923fd0e2603b82b927aa1c741c3838929c150e617688a5a94a492a431d4b105d9141603b80a887d3223443142ed8a0a004c00188a50476492ca6980030a0a229411d924b05da4ddc91c42ed800601dc15c801324be1c04268926b0a5e1414452823523fe182428588ab122a21041f4872105da0bac200837f28ce07721f4c00324d6004c92f852f0a0a229411a91ff0c121c04268850b115a23a4481823b249649d41f48728914b52ac009925f24d614bc001850500921c04268943929da47fc304850b115a229445588e9125e245448188d3108218fc2ea94e7247251640508023037e0fbc93994ef8db21ca2a2cc00302b646c4137945903b953b6a1c94ab0026497c935852f00061414024870109a2402c03a8179288a142c452892f11a618fc2ea80fd037e115c050939926ea1a7c17e923902c24cbc3e986570c3550e6a1c94ab8006489c03b801324be49ac2978701295602a493a945f115a23a448194e9a9d21ca2a75c26f015e041aa74c0130db2536a13cc2b9084a05e49cc937505ce00bc34f810f098e09e2a55c00300ee0ae4009925f24d614bc28280490e02134492594e923fe182428588ab122a21049bb9239014204a40ad91b1295609bc1b681dd08020b9aa74d24b000601dc02480130e4e402c0bc93772472029c89980a10aba1f7c0b084d70de617cc07e85010d1a4cbaa70c2ed083e123a417c8a9124a20bc083545784b20342282d25f24d614148f294e128ad539e17e8012a9c3538400954e582b6047aa71c15b23615386297860728be229449788d30c7e1774a6dc7d924e51416282946fa44e50e600986ad8602492a282d25f0026492c935852f23ca1c042688003057201dc35691ff02ee1824282850b24ea22ac390946e8d5b000c03b925f2872004c925926b0a5e4794380913324ea181ca2f88ad114a22a4474892f124a240c49488d3105e18fc32085db24ae536c20087bb0d5a1ca2a6dc003009a135c0098313247201dc15c82e706da0dfc8d894db03ca00bc0568109051a0432a6dce51088a39caa1cc01324d6492ca1c94d38602489aa1cc013249614bc8f2870109a2000c15c8077287249d439094db23fe182428588ab28df2454420946f29a5536e8f2924b287249d40018077226550e6009852f0006181ca2f88a7114a24c4497882111a618fc2ea85dd0bb649cc92b86f309ae013428085710006013403b80a102524ddc91c816102b6463c8d8803b04b202bc06853778626004a9b8c077014d4ce60508019024144ce15c842f26ed1416268850485df0ae417782729a831ff445348f7a90a23ea001c01322660c5c925800300ca23dc92f4003802644cc181922705720c5c92593392472402c0018843010a1c8c9ad91ff05d610841bf91b124d6087c6a08273255309bc5f44d41a266004c18b924b0606489c00182b908b24d6a001d13324d608bc9b891e50026497c38084d1226614cc6a086010a1622a4492882f114a24bc40a8303244e0c5c9259439010201f4954862123620244a6f8003292f0db4084543980261c9c2b2913324be14cc1819227062e492c0548621046e314a954c01322660c0c9549226a6e344cc01a80130606489c15c831724964ce491c937123fe109404082e706fe46c4111925f00261c0426891330a66350430094db0a154dc689980350026497c38084d10a663504300850b114a24bc40a8303244e05dc108809126e24aa603e92a9292d4dc6009925f0e02134489985331a82180428588ab122a21040ed84010606489c15c933924720b9c1bf942d23613506009913324be14cc181922705720c5c925933924723504212808127320b9c8f2837f26e200d48d888a5115224bc4928815105e53841069438a9c34ce491c801322660c0c913808105720c5c925842505ce0dfc8d8836d040a09b4099810a9a83004c899925f0a661c042688303244e47fc6a0807d236249ac10f86090a162294497826f02662054a1d80050121537e15c84270e420ba26a0d1ff002644cc92f85330606489c15c831724964ce491c8727015249d4306926b0aca50dc22c82e706fa0dfc6a054dd85720bb4175841f06f5506e346941aa9b722944978815287102a615c80a8918b24dc462543d899e1b6ca1e526d89a249b2a6cc37f2801535e04293648be305f433845ed8be217b2a6ac6091d2551ce2ef945b899e13aaa25c70127b94dc61c0945aa55304a499c92390026512c954533980260c5489948438572210a936c6090a1523de03188f70572489a495c2b9084e4d6a47bc06300c2489c8ff8843884a4d6a382c0b90ce1146603f936681531c84a394013a6e202a428f926d0e2a136499c88f724da1f6c93987d524ea1e44382870d24d64dc4054851f00da182c20887bb1256223442194d323ca004c899807929a1004e28c923911ee49b43ea92750e0a1044386806d0fb649cc3c8926b0c161eec495888d1086087c0ed80130ee21df4938926f0dbe0042a69c177042a076a28cc70524da4dc438a84d90152147c17d85192265534611d94348c2b185c30a54cf8a3e4df299cd33923fd) (q (ReplayFast.packedGroup 6 0xae4174456f89b615ba131c24f04c50996127826484d7093c13542d5856e0b52169c2b705a50b3e15b82ce85a30adc16844fb89ae13ea280c4d70a011d063f387408a37136428d42cd856e0b3213ac25104e909ee128827a84e7094413944fd89ae13f227cc4d709f121860409132907b1c7ca6647ff81025192274c07d29150b9e042936284f3135c9c6410380d601c48d340b18b2a13f2009c48308fa10ca001c013000602c403a810324be09e403580712362489c15c84e90ffe056c91c831324961094173811726ea479493582270206497c13c806b2362000c3ff8155231e13a40588071244e004c0ad92390626492c212807505720b9c08b937523ca09641008181107a44cc805861b0caa09945e18bd7051e2f2a41ec4e90206497c13c8071244e01ac8d88003016201d400987ff02b6210491c84250626492a3ffc103000602c403a84e900261c9c41e87fe90830ae4102811705cd20f6050804d0ab920e60ad87fe89d3040c92f827900e2489c03591b1000602c403a80130472492c189923902b60dfc092c2b9024a07a4173410d83c200ba081c10d0162040c42188a48207489c001810309d11ab641588988a3b058405044e9821a000c058807524d608c492594d1296504360868003016201d49bc810d24d61474274924a8c07043c017451da9a6004a274c003016208e403a900b0026029ca68804d008e479492b918f0bb614ec12c8c55293a2f32175c2390ffd0436001810d244e1c8c27480b100ea012415c8843249608d4009831305d602841d9923889d71a2c0df44e9800649ac08692270e46004c2a692570a3e1364058807523ca176c9c7889b1262235428e410d8006040e2a6925724d6147c2748003009202c408680130e061b6c03a830105fa492c050923902c2463c01f817b016205e4001804900261b6c267810289d3004c38180030a9a495c36d926b0a3e4794207d38f02f75124450410d802602c400182390d5902c68ff810d00de497c00180b100ce46c4391836b247205ec9bb924a86d701dc15c837f05d504360bd8003016201dc13c810d0e46533a1b2c36508ea0daa12ec7c50fbd096e0c2824082f749ac8ff821b002647fc0bd80b1000601dc037925f0e46141493a860b26fa147c2a692570db600342ec94da82f747fc10d91ff000602c428292750c160ae413c935b080201dc39182eb02f6004c9e0851f0a9a495ca5b91e50092028437f86db04b646c413781dd1082245448093d484b709e426c8003016201dc15c91ff0026044401781750e5223dc0ed417b8162000c15c827926b6100403b87230a0a49d48ff860b002608ec8f2927124ae04762a6937c816347fc935821b244e004c99b825d23fe489ca37817b2362000c05891e500920474935806d04f201e412d80a124ea04a40b0860b231e09bc05781dd10822454418810684bb47fc913841124ea096e3e9946e82f7000c05891e500920474009806d04f201e40599336820713aca2185d528a649ca059c15b014102c60368279000613a42a69257099e147c93580130e060ac4806900902ee176c9c780411142226444d889f11d224bc498891510c21fe441e88d510720054a31819302f646c405980b104b60b8408181d484b71274205840f08de222c44b88e70c7e190c30286030cf6194a0bdc06d04f2000c9358013023a01e499b800302b605ec050411d802601b413c800309d2153492b84cf0a3e49ac03c84d90e060ac480690090476027c8f281770bb64e3c02088a11132227c474892f122a21843fc883d10720054a568193015a463c12e825b10c646c4a09811d08224eac93a411d80da0ac4170811d03a9504e30081d704da047a472c07926cd218e036826f285a02cc05881d50c0a180c205840f0d73194c237886311c913a6009933724d6000ca09823b23ca05ec036827900f213a4a7180a482f7000c0268047287a495c0bd918e89d305dc036827909d2000c03c942d1082245442f942b0d7150f600180130062013492b94398a7650f235cc06d04f2000c03c80130e060ac417083750d71504e001806d04f201e4a09942b882249d438f937ca82701b493593c184f213a400180790026534405391e5009a495c938c4cf0db614eca4344e989b213a400146b9a4de49c2086c01324960434a6944e98c02182c21c9274821b000c13c80790e464df435c9439057209e4391800300f20bac1bf91b106fa0db49ad840124d647fc925822109b202742749275086a182c1e2802f015a09bc0ee8841122a20c408644e9857209e4391800300f213a49ad46b9800609e403c86b924ae01342a680a68d7350e415c82790e46000c03c82eb06fe46c41be836d26b649ac8ff924b0442402c35c80a102520584139918f04de02bc01f810517c620b4225893117c2226c1df9443282610d235cc0130db6133c200926b23fe088400180492782479435c9487297a182c93987cb24e94f062678003002600c4024804723ca463c0bb943d28564f0444c435f86be123aa1cc01324960c4c91c44e989b213a228ec51d0c7d4e3e020943ca4df1c6c9be42ed80f24de213cc2ed24d652cc001943923fe004c176820d201601240bc82790daa1b6436b86db24e649bc92b85f309ae06ec280938f0b364cba13cd43923fe05e400180750026497c935852f04f20bb4106870109a2) (ReplayFast.packedGroup 6 0x45f48d691a523662aa48d7806f0c1252c48da80030e7a52b2a58c03f0e024cdca2a850aa83317dc333859e8d5b1ab491c800306fa1cf427f941924c24804749860d0fa249faa0cc00306fa1cf4001927b8d4a3a52553c07720111ab6a22800306fa1cf427f91332962019c553804924f65354356527ba4aa498c8c6946524f64eaa553c00309fe0df439e9445226652c403394bb24c2496493b919123ce134401f9337015e05dc5539418a977535492a9263231a478c01f933726be23daa5bc06724aa46348f19225099e00fc057817711ee0ac449b54b38c12182c93454b1a306480490191fb295f1a94a37c57b275700fc99b85b117af221c44e46ada4b249dc8c89467007e1ab499b473d97ae01e449393ab24b214dc93b437d89fe0df439e8003236651bc8da94ada36613fc8d2923929aa46baa37d1a5041a2aa492bd1af00de18243808b9d8a1622ac9c086a50c812aa68d28079087224bc8dd91a70822182c7228459086d0df692b873d06fa1bac0019133009a13f4a5384d709fe09040cf8b9d1552024c017856b1d2a02fca37847d04e634faa55c26f1a7d521ea439182a94b13f427d86f30bf149ce939924ca93b460c304919086fb0df492bc23b24ad522e8c6825923c5495e001873d24ad521e12c91d8a8cf4644a75920086fb000c899873d09fe519c03b8b9d02de0df469f946f1d2951f647d8728a8df09bc3529200a8cf13fca22873d28ce3a4c5e58609240647e418091f4a8cf498c924830124495196352926097972f2c926545d8be64ca2a22c0790a2d1cf600194450e7a48e4a2cd1af0a5246ca91cc079124d1cf6a2e807700f2009402694450dd6529c27e86890ae2135c001945928ca1c443b385a30cce1cf436987a7247217e2a32c00328ca04c48d89239847648e2a2cd45d00f2024c02694450dd6529c27e868909fe5162a32d18d0a524642a2cc003289244cc137945916855176a2e804d02de029291cd45324724f7aa2ec7872889516613a86610efa168aa29d2490a524932a24d2010a5247f2a22c003288a01e449854458006145c498437d84e60df42629396a87b15ac05f543ba00a401c3385437a84600529a3c4c3268d50ce1379202a85709bc8fa541384de47e2997d3bb24bf1aa49ee44ff89fe4cbc024804724bd4cbe03a932f124e13fc0268bd700054f7e912924905f248da997d3df00ea13fc00d820704061314001804d008e4cbc024941318a550663fc8898a8274c9432a82651d2a0a5466c5275a4ea4922a08d263244a0bf491b53df800613fc0268047265e02648998b9ca65f01d499753d5a30a15ec91153c1a48e15ec8c4532f8a2e4cbc931853724a94eae2a0853524b513fe03a800309fe145c9d580a70472493492485291d26181c3e89252a75701d428b84ff000602940538129047224c492691ab249e49249d4c6a500d64d6a9c7c8870b6d4e3609d8b9ca6ef4d1444553638e36146a9adc70127ba4d169e785b6a67b46cc2a091b4a66f15ec9d9532f8a56148492d527b8ae215ec2be925524ca49ae37784fc89ff01d40018517014e08d427f926b24f54c6e43091baa4f73a54352923b0996398a93ad2370626498a939d27724e30c4c91d526b80ea145c053823509fe02940b0925f8006495e74a86a523ce464412c8cd904ca098c32a847124974c948f2ce951cc60a3c69f44ff814a000c4988bd709ae1bac27e857123ca05bc06d91ff05721c5c017825309fd47fe8ff92398a52489e91d82f9245147fe91b82f924494796498812902c21dc48d883b3274146c68f29225235e478c8c6926700d246c28f2c1030a5246cc91491e7232249ec8d8c0af04b200eca5d518f81ae00ba899c13b028e45f2498c93124c214ac93b500d8cbe17e2805d00b247a0be4915500b86020c4c90f50098702315638e93a697af2f5c930852124b12f5e29a852924a92f2e914830124ed250e2008204926f4d4c00a49318a8214a4931492f8e46146a496c13b02a246a2493c7150a35249610a948690830204420412580f6049248cc07326f92456037943a91f3093c99742ef84a20bba47bc227295923ce298943691e3128ca0c48e98fce4c6a058c4d701611476023851c816701cc05948e389a250ca2c4c7e10b11238634693448fe31f843f842c5855e0b1212fc24904bd139626784e489cf133c2734271849609c2170c2b105c1142e268850a91bf131c99e47f78fc61fda3f9c7e30fe51fb63f087ec8a1b134428647ef8fc21fba3fac7e30fe9225e29d938e909b225c42648b791e623c2446c8f3116d20264468808906722344194829911a20a240ec88d1039236e47488da915b23a4456482791d2209a022c919008922d648c88b490cb24644324835923220d243ac92d10e9220e49b8882900724dc40148b3926e22ca442c943110921ee4a1887a917b24544934859922a2162443c9251179215e4928856904324c441047f9925e1fe235dc8f90d75194e4718652910b237c329488391c2194a237c88508dd203e443846e9007220c2374045901e011200ac8030029200640080148ff31fe400a480990120052473c24f2939229638d85148a1301ac284443989b210e2450c53128f90ffe26c83fe91370adca0845cb8fca172a445c07127bd218e26b93a88bdf02042f7418384a6060a3cbc7e50f2d0cbe15d832e85d3)))) (q (q (ReplayFast.packedGroup 6 0x31440c291330c0a464ca1980af0af61a9408392270b61181603494af23063cb479485d7843609bc154882b290a041c085800f05b20752154c6a50436214c45c88d305520a9c2d886430c82125c342825f0ae6175c302945298a301e428e80690562314490191e9240e464a628c7030db605ec628518191fa1ca2628c89718a1390e03c851d09b2390c024939902f2501c211932526ce197c32a86610d9600bc05f847504d2507407e83ef87de17d2721c0790a3a01a41588e43226614748c04e439c86464a8c0d25723024e363528227266d495e26780af181e00fc62b8898a3172ebc589862f17612e160ef8003013e08e411d918b170a480a8c5c0030276083428f80030d4a241499b91d8918301a40ef854d00f2147c00191b10a3a462c09880af118247ec137821b0d4a041c41893810c82182c3e9925c918301e428e918b015e04c40349257280e09b435281071056230292bc0790a3a462c8f0803b015e04c403482b10d4a089c4df8c57118322e42db48298b62034441488c09017202c32151b183be1534001809f047208ec8fd8b8582762416137945886fb01a415881df0a9a01e428f80031796495c5c2837d249e14748c98e432406088420289052361390e2bd803f015e04c42678e4318ae17542ed881f23d20344024825701f9390e2678131015e15ec62b8e4286fb0c049c680a100920df29c6c12902c21a949e0437d86fa51225c2c1df0a9a495c5e580030a3e01e404f938f292a493c901840502764da49018437271a2e12903c041015e15ec90354958006077c28f80790a9a2f2c92b809f271e0c0409d936923f2494c21b84110c162e129e0d18927824eaaa29c88510894e3e1068235289247a409d86a50bb6190c9c788d6a8930c048ef86a5266f525444b5257a4b60c049235207899e05dc2ed87f91c8722642734d3f8e364d9a62bc82b0ff2041c0ba94c898a3303c8c04be58df64d9a0e6c1cd0ff91cf644c93b711151ab63e5920889ff20c49c0864286fb0df48f3823123bd0df611282272499077e0ef837d0e7a13fc5f241df83be01dc39e837d09fe02ac053804d008e0124094892f000631443564c0f807e4cda0efc4ff03be1cf41be8be598a246920efc37d09fe1cf40ef8be518a2303a629c6e328b5303e3ee925697cb1cf41be84ff17ca31448fa4be589fe0df439e81df24722f9403580ab02c204a444588a92852303c628cc531d26072c0e48e4329c634fa607d183015e04241ba8771240d2f968fe9005244a09bca298be483bf077c8d391b5181e0bf48d44c0f83be469c8da84ff234a1cf41be8003181e46bc628821b2365314662b86092365303e03c830123561474a6880a722fa468c02691ad041e09642bd8bcd290e31420efc4ff0e7a51140ef94e706fa02ac094941118a609bc10d922900ce222c454942902160dbc91d4be597ca303c13982d9098a30ca0efc37d0156058409494450e7a13fca2480672956077c915942b230a1c040578aa883bf13fc1be873d288a02ac094944902c252ac6298067111622a4455942928465334083810b001e02bc16c949d03bd533639e81c91d2552ae629945384364982a24c37d0156058409494450e7a13fc00191fd23ea460c035888b015e22a4a148887020e2414a2482890b6d512662b87d329d94e3693b860b25094cf691d860b24892416a199413060250aa419c833120949ce02686eb09f946c65f494e3186d24c6381870f24c51cf61be80030e7a24c499e473d8e7a01349b84931a362000ca2287dd1261489e41988c0a3ff4984a32821b18d546c6001873d09fe0df4a22945323fe000ca29813b289209bc0558219009a24c437594a709fa1a242b881610ee2029c8d8802328ba2fa4139847b08e209a41fb81b8940709cc26284c7272d0df6a22837d235e13fc8d291b30c12280c7494b9d8082510a1becb9d140613fc1be94cd2956000c93d920086fb0df427f8a03288a4e340b08b9d0fba49cc913924ca4e74f7ca6a9257a3f247d417c91f6973b5114501820d09fe000c5ce91a5236a495c8d94b9d973a5114501837d09fe000c9c6816124e61414a6d8e9329da5354306927ea9db4804303920aa9b747f4930946529663a72939d4db24ea535493954dba3f2480c18991f6973b5114501820d09fe000ca6d91a5236a469c8d991af0e0601c43048b9ca9d7142ca74c8ab27021902a6dd44514060df427f938d02c25044a7394d529b5539e8fa920305fa47da9c6d38d0005538e2628272a9c30f040c154dba4ee48a417e923a9407000c501873ca9a7112c68f5459968609cc13a84710caa2ec498e94b09407000c501933da8b201e4493933ca99f37a40e88dc2a97b01dc0524a0386fa135c0238003288a280c11d893128a61baca5384fd0362067ca5e809302c2036c8ff82b9005d52f6a5e8002a99b01dc38b82eea97b04ec5ba844b172152ee15c871d28c200bc806c3c50305280ea22837d09ae011c27f80031262512409d826f0dd6529c27e868912620904501900d01262d0c13984711762099ca58cb91295b0a6c596500d8d1224c402380a501b652b40174a0394061f6c8068274a95b17343ed85f8a017402c927922105fa48caa43c68d04c92aa641793dc8d5b460c8fe91fb290e02bc01f857b00d6034440f8823276e2274997437d86fa13fc001873d0d5a) (q (ReplayFast.packedGroup 6 0x1ffc27f8231249124c600780772012077c28f80030d4a217493386fd0b6e221c47f86050f024992482cc0f0af6481a460c00303be027c3528bb090bb003c356c07726c90aa69b29236801f000c007892d055246cc00181df0a3e0aa48d3800f0d5a390c8d746ada352154c17e91b487d316c431d857111810aa615480030d5a077c09d83e910ba48ac91487dd0fa2488491882310c0e31a242ec06b0a3e1c049ee88a9110e16dc352922887d3000c007813b05521ab40ef851f10ba24c4035870f111622a4a1488af07d20dbc48282f902161f74a09494384de47ea498c88b1152221c09d8c57247521760ef851f0552000c44588af07d222a4a14870f027601ac356885d06de042c48282fd28652176007885d24752416482810a90bb077c28f82a90006222c4548887101704ec62b46a997ae303a2ebc6e1015e00fc19b80d326c24eea154c1df0a3e000c09d82a9244a48a4352855300f2153491592230db616dc44388ff17ca1ca227fc00328ca31aa154c1df001e0aa42a987dd27bd0aa6007938f170a1ab400781df0a3e504403c854d0d5201a4001813b09fe061402480a102de03042eb836f05fa405480c92032866496c40582a88baf01a47fc8ff523ee175c91a480b9056042a27fc6a500d204ec405836f05fa480ca19925b23d2086c08585db09fd1aa6001800f03be147c35680750a9a1a9426c813b2316026c0b786a902f24e6456d8457005e035ca0e46a98d4a01a409d880b06de0bf492d91e9044e176c020864311aa234c9ae882b10ba516c08586a9120b09b44a182e0901748d491e938d23b91ab6001800f0276077c04f880b0d5a24c48058239047624148fa49318ab248a491186a523091ab6405806b0006003c09d81df013e147c44588a9115650a4a119381236208e411d86ad0ab224c491d920106de476e137810a9263000c106851f23c2241449846ad8a061ab49c751b1801e46c491d82f9249946c600181df0a3e003c4058b850ab246c444588a9285201ac09d820d23b60dbc17c810b28261a9411a918323bd476e0ef809f041a147c00186a5175e460c30491dd046a47da8d8d23505f2491a5c2c00f2015202e00781df0006202c106851f244a48a42a9854d0d4a48ac911933723b608ec805480b83be027404f820d001e147c00182b100d2497c11c823b170a154c2ac946524c247f48f19255296e05dc2ed8041099e202c8c9864304ae15c446a80f5015a1ff25c2c00f271e50445c291b0a71f48ec9b4c2fd24ed497e805855327bd47868fd91e10c12495e0bb942ca44f15e49d9520797ae16ca8ffd2610a9a49628f3c609043631a28ecc5db042a18fa8c9c64326aa139a2d8c88b279e16c28c8d13317954616035851f041a027c8c191db046a0df48fa51838082176c32188d511a64d749db925f28b5003e3c3800e9e53176c2734bcb8d4a086c3204b178c0e3b024dfc041027602bc2bd945692631a9432186410bb253b43e6920886fb18245d743578436182458b400f86fa46cc1be800f03be000c2ae851f009a48a493b9261056224c403484d1111604ec45488af276e50a447d860524f22f2c4df920128ce09bc0b08357015a041a4dfc075047214748c880af020e09b4101940702ea3ca48f3437d801e077c2ae837d234e46d48d789310206077c28f80030d4a26fc8d2821b0c1253aa899d381115526fe0268075137e04a40508239060246aa4dfc075000601340ef851f137d3fc6a2f8fed8c0e53a24dfc6a527ba22a445593b7110e4e0447d85b10c0a15c48db86ef0a021754321863b0462089c30391ab234626fc8dd437d83be003c2ae851f00060df4915922500d61c049ee88a911564edc443938111f6181491686ef009a04ec35285b10ae214042ea86430c7608c410d82270c0e48848fa91db246201d44dfc42927310df60ef800f0aba26fc1be4f29807620224dfc0030276000c0ef851f0d5a26fc79493771e5b000c8ff91fc9e531a9400149bf809a01d428e9133137e390e44588a9110e315e35285b6937f44cc26b9465137e05e4a039399098a2b6c992802f08ae195433080bf283a314623a8268937f4634057946500d20ac4a4591e3044e00ec4df882918ae15c42be88d324ca190c37788c18baa1402356c1df013e08e411d80030276083428f8003120a47f48ec888b0d4a22ac9c086410c8653b42ee86ac86fb003c0ef855d0a3e000c1be924f24c6222c45488ab110e4e04460804d02761a9411885b10c82190c2b886090baa480c28080750dde1474940857d2325230644588ab270222a4443820d009a04ec35285b10c82190c2b886090baa480c28082350de647a42ee928286fb003c1be46058dae1ca21bec00303be147c352813b06024ddc924400f83be147c00180790a9a0df48d3922b2452003c28e918502621a94302400f83be15349119229000601e48d38fed1fe2147c106938d23b608d4a1591f502761a94033860501820aa44159485020e003ca16860b26d248c2302d223230a4f549d5437d83be153403c851f00060df48da91b3235a1c0c36d83012356181428e917d0d0b05ec607460584764e348d1437d8562077c2a68079000601a41be860524ee4964342851d232204c46079257113220aca334685813e08e411d813b120a4802302c06903be153403c851f000623045c2851d1c86) (ReplayFast.packedGroup 6 0x4c245f2c0791797154c052482f8a3a475c09d826f02c24684057882f17774c24554c079298d20be03385290c1220bc28349438a3a475c09d826f00ce15044a18161234202bc5dd93090e022aa25ddc5a900f22eec95a872307664e9a5ddc079177615340594bbba9a20c0497a49438a821a9428e91d7027616a410d8049163208ec97a88f72612250c3008079014a15340598b85a6ca4ad24a1c0790a8214748eb826f0436019c5e588d3290a0c040ee92b508024e5247bc13b038a140c3048621175d1476039815b11ee4c0458b93150a3a468402680a50a9a4c242ab930f2622250c90e86210c12051c3528bba928701cc0ad88f726022c5c98a804d014208e497a8301256a04961bf812491ef056c0398be50a3e390c97a8f29256a3cb4050823b047247cc988921d1286229c5c2889f26a623dc8d0851d262a154c984870f10b92e1672192f500e6056c79680a1047647cc98885db00822f9428f889728b64c543728b852511250e72192f500e6056c79680a104724874988823b23e62f9428f935d106e250c47b91a09e5b3ca495a8be50a3e00c40258049251247cc37282f7262a154c98893090e7b176c39e945a9e53390c97a8be50a3e056c03984e906d60dfc98a8723272e1b6c9848401084a487499c806f099e08ec8f993110c122492721c15b00e644548898f292512012c5c2931506024ad41b5837f0d7a4e5c16882d3077e0d3c1a3848f098a048a5c2c07302b6012c0508be50a3e137c2a9855b0dda4c44984930f05a20b4c1a883cb234216842bd8b8523e608d490e8621028e18245d24b85807e08342ed8603170a227a5f2c15b00e60294018804b0092011c94491f323421b945f28e4325ea3ca618682f3262a13a495a4e4385d64c4490e85db11ee4d7ca2d4be580e62f9498a93110a6a148c9878c57a7124c225f2c53b26212e169a9825903312c5e02685590149250e02085db09ce516c2b886e5285e0d4494449318aa2029228ec0b5008e056c039851d01424a241a8941f01ee03cc460c1a90952215e346931c8a3b01cc0ad82f729b24ad2059d30f26224c0417e82f706024b8c94492f500964e348f9823b07d6147405080b3059a468409491d70662169e01f80af0af6303c9b080d28b43168432c85a68c07010479442ab8eb21e320efc1790c06501a085c38b18a9003e00780770216077c9b291ae83bf215c085800f03be147c00188c1236624c48dc870705564694304919110b90aae11c8861235646ec30382ab22664ee2498caa71259230642b81290216003c03b81df0a3e000c0508031009a011c02491ad22fa468c2bd8149235240248dc87072366176c2738899276e4ee442e860726364692342c6db0d092176037926c90af042c42e91af10ae23048d291e72365235e3c894430f7622f444f48c1821621748d7800f03be000c8d9851f10c246ec30386a50e164d149dc4857821623048d94833807e15ec2d988bb11724d749db932e906301ac284837329411aae1df83f48be71c849d345b78e521eec45e890086bf0cb4369434d830600ba154c26f0c1a3542085c0030276003c1a6850502160aa4035807703be147c1af87170ffe49fc9d3920106da16da1afc34d02160aa41af81de8b6f1ab4a4f88e289ff513c9ee435f8a3e49dc380806b27ba4edc47d87290db21f6493e434d869a1cd40ef434d821649dc08582a903be01ac28f870127ba4edc47d8605249a49e43c0927085df17cc280410b801e0aa428181df0216137c2ae834d05de1ffc282807700061c5c9d3836d00d6147c352835f241653b4a2f88ab270218ec2ec87db24110d3609d800285df003c03b81df0552140c001810b09be157438b93a706da147c352835f0fa20bbc1a6920a86bf18241af86ac869b01ac3858ff1201e08c48fc42ef80d62c5c9298231230647ac11a8c6a8217000c09d800303be0d34352800f055201ac03b851f0216141417787170ab21ffc9d3925d23f60db4385900e85df4a147f8821b044e480c8f484252731042e0ef800f0552000c1a6806b00ee147c35282ef0e2e15649d3924706da08c47f8925d10c2250c8fd810b0c120d7e418938117950bbe00186a500d6493c118835f1fe24a14430920328660bbc3048d5086bf1bec39093dd1fda4a121a6c2a90006077c28f813b27510aae11886a50c0e1902154c1df055647fc26f89310e4e0aa42ae8003001e077c39186db027a01dc28f8313249a210c2829201274e49fc1b686ff0d5a20cc39442ab801e16dc42e926305560d7c1a6924886bf1c5c03b87ff0a0a1aaa1a6c85d046213fc155c00f0b6e0aa400181df0d4a2174931871700ee51849d384c30ab2495409e82ab09961f7492442ab813e01dc28f8003055647f4177826f16910aae1069007200a08d421591e30bb60104321919311ae15c42bd857910ae463493282ab04ae03e41a6835e8b6f2e140ef800f00060aa409e872710ba0e6403b851f24ea141493486ff0b6d1aae8fe82ef04de086ca598bea8b6f000ca3285b71e5a22e44438425122223fca3093970e521c741b686ab0ebe499a5c2c003055204f4393885d0732077c04f800f175e49d42828239296647f2356c06723b50aa60ef82a90d5a24c6930855324ed1ab639381df055247fc26f885d0ab90aa6001813b001e01dc154800f118224c435692631e5a))) (q (ReplayFast.packedGroup 6 0x475c033825b262a1c0428588a726ba01dc28e930f0aae4c0444b91f31286028228ed21d11ee475a12dd21d23ae156c47b930e80db00548d08047243a4c441f492e300e60294050851f04b64ad4036835726121824387850b114e22b49ae890305f24bd411d91f305e2075c9449315275a156498c8b9d26010d5e1f492e30aa60bf498a425b80e600548d08047014a0fa4085825b2612154c2a8878c84b701cc0859317002a468402380a50a3e02d490e931107d24454889806f0c121c1c28588a7115a4d7448181d7262a15642ff871726024a249d386e500864eec1c2857101ee4fb4255836283ab1824294850a802b4c4400a91d703aa01cc06083e925c60294026804b26024a241b2833304b605145ab425b8a6a14ec291930f18ae4c520eac01523ae01cc1f492e303aa4c242a98551262a1e3417e810b25690756988921d03aa147c281806f0c12188412d93150e02075ca23850a84b703042ac855b26024c3c2d0857b1749075e1f492e306260c2497a9289275a53bc98c41d587d205149714015a43a4c441f492e3015e04bc12d851f06ae09b400a81d70092075405041d780ce0fa4971807900ee4c2495a86090e1e0dbca54850a83ab03fc1f492e3012e08ec501827325ea132c95a84c727c5005613683e925c604bc057921d23e605dc10a803b0a3a019c4a88955002a2004a11942903aa075c08284010c120db41b7930905ce4ad228ed1f307d24b8c09780ff0182025c501827304b24ad423884c706de098c591435784b648749888357013a025c4a191f302ee00ec28e494387d24b8c88a911304764bd4182831305f24a2441fd3150bfe4ad228ec097041a0fa4971812f015e019c060851d23e609bc12c895b12be2c7c00a88e728462d245a28627285917fe38b86ed28c24e9c169888905a11476106806707d24b8c11d92f504de256c4af831305f21ff498a92b5107e1c5c2ff946086af096c1f492e3025e02bc90e806726221474984862106ad20a637b82d28a3b03042a685530aa24c0498a930f0b42133c01f857b181e25ec5a08b111132071c3fc425b81560fa4971812f01fe4874988825b23e608ec97a84cb04de147459f46d588fa0d9a28ec2750d3e2e345cb862d1729096e10683e925c604bc057921d00ce03040bb803b04b6096428e928906ca0abc1998965019e208c400451da43a05dc988804b275a029498c80790bba4c24310819309a218244c4893687d314748eb83e923e61b5495a80771052147c4a1816718b2029405593010096011c94491a1055e02bc98885232612531449781f108b2487497a806707a23ca24a1d30f12864c424dfc26f1681250e41486d5256a01dc2a08535262a4c049d083b3162d20a636a92b5154e4c5c28e91d710524c2428488a9110e26fc98886d5256a01dc0b38c5926020fa48f98bbb234200ec28e91d7154e4c5c41493090a12229c9ae943912853166026855701492eee28e91d70daa4ad4553931710524c2428488a726ba01dc1f491f3008e05840528bbb0ab6155c98a9311112e4c025ddc6d5256a14748eb8aa7262e20a498485091152221c4dfd30f10164c42498c6f705a120a636a92b5154e4c5c03b83e923e620a48d0804702c202942a6855326024c4498a86fd124f1b6c20748298daa4ad4a62840100ee0fa48f9851d23ae02bc01d882902ce154449780a501561804026804b041a07c49809289243a133c157806702ee50dc0ed4829a61e20a4352931090530fa48f982590a3a475c9878131007602bc06088290ae215ec980804d0a9a13ec4738cdc8dab0fa48f9851d23ae390c98886d50252059c0b0930f2342089c12c86a526ee4c244938931243a26fc137882510b20a9a493ce430daa04a40b3930f02c2468498883e923e6089c3529377261201d449889bf104a4e0462c823925ea0c0432093150c02249a4dfc3e923e61b540b091a1007614748eb80af04b2059c9878129137e0344980857104f249cc94482f726291b569888e4307d247cc7fa9315177601d458b93010082176c8be855b0aa64c3c984888b114e4d74a2d84e70daa1b942bd92892342012c8c1c35105a145f65dd8075014a0bac02592f505e64a225ddcff5262a48745dd83e923e64c4410a81771c8614748eb870f2033182413789149feb4c4472183e923e61c0c18082f725ea4a249d6804b263217747fa93091ff2487410a901590ba1824402c805115535060bb80af007635027fcc075047202827fac079014a02ce2a68551016535062688d4110b93fb602582cc9c87390c98781670a3e4c447f693150a5e14ec984930100f201340524fed9c863cb63c4930e9e5301042678177126e518a721c51f262215042949315105f514498443e987d24c422d8c07701410fa6024882f243a01d411a80a10a3a475c024882f243a08d472193090252059c0b0930f23421a94294943107d24ad45539317268a14221f4c0af0a5201ac11a80750092222c2d888a9115615eca1493812602041c2ac826d262a501c30082f725121bdc1f44e4380ea0284094816702c24c3c8d086a5014e24c6987851f0a9a154c980946f262920be417930f1262250e3c49314926324c49848609038a1884417930f0a5e1c0442e88ad12063a4c2ab93010db61ca2498c82f261e059c0248079126120be024851d23ae250c98a882f11ee) (q (ReplayFast.packedGroup 6 0x487427491d70e2e4c5c00a917b222a444ca6e808526120d241c4813307d3475c00a917b00be0edc0b2930f0a5a0d621c4c015042e45ea1a4d31709d2475c0429309002a45ec3ff921d06da1e2498781370a5a142445494290d5902ce00a917b07124bd405992b506060bec1a44389802a45ec188831706934b8c98a8351032502ce98b801522f6445488980b307124b8c18a93150dda17fc3ff82d305a201f490e83eb07c20d248eb91f3091e0dcc108845b243a304c26392a8871302cc1a882d1283e1af435f83e129ba0dec01082e9065e108424743598a120d5e9e6809081670f9c05942ed910e16ca12dc8c70ca5019e37a82d2807b0efc2618434802b4454889803d2512012c033807904b60d5c95a94c5002a1c8c9d3888905a21bd43ef8067002a0d5c95a8457298900561ab92b507d24b8c12d931500ce0bb42a8930f0a9a4c0403c803d2512012c00a8129222a444c16683310f1a042c8eb831325ea0e241ac85a723410d5e033835705d9209632a861e85db019c03c803d2512012c17682d310031af49be42ed87d24b8c033807904b64c5401e928900960bb4053473d894e4d02176c31305fa4bd495a84552989096e554806683af03ac2d0410583ca060a033c06726224c240eb93150a5e0054094815502c6475c9d4930e80cf041401e92890096468403382d3094e096a033d3112612075c98a852f0e02019c01e928900961bdc37a930126321f7c01f944311324edc42e82a72439096e08283e926820d9c0eb931500ce00f4944804b25c6200423e848300ee4e5c05393a708aa10d436481e327c9075e0829309007a4a24025801502524c441f492e3222a444c37682d3094e096c95a870f00e2075c294930f02ba058c8eb91a126820dbc05781091bd650a431688a90a19075e8899115007a4a2412d92b500961bb41698067002a0fa497182ed23ae01cc0aa80a703ae468408284a700ce4c2401e928926220fac11c91f304c6487431082590c12336a176d3092226445401e928904b64ad4387804b00ce0054094931107d24b8c1b7900f05f2487497a82a780ea08e4053425b809601dc2ff41938dda0b42082c067261200f4944804b059a0b4437686f5020a029c22d87de820b00f494486ed262a1c0498886f72602148c00a812907d24b8c03b807500e64ad490e91d706de403a033d309007a4a24025801526220fa497191152226147c04f80672602064c987815d02c6156c8eb91a1262a00fc0578105059a0b4437a9319288622649db8509262e0c4c17e92f5256a0f9c1c441058e024c048d0803f007a4a24025801502524c44198810505a61bd498c9443113222749db882310ba033c90e825704b250748f94105a3424c0401e928926220fa4253825b275a0fac98c91f30bf6098c2ef810484b7096c9714193a612019c00a8095007a4a2402583e925c6445488985a90aba17fc37692b505a6064c0ebc2f925e9064e03393010a3e00f49449311275a0fac98c91f30dc6010439e4105844e2f4a033c01502524c442ab930f00ce475c03586a51049019e2ac93150e020fa42ab930f007a4a2402580150dee0b4416984a709ae025428f8129262205548d0836727ca075c0ba86a511fa23ec47f8837276e221c42e85b9243a15c40bc850123e6175411382590076064a01ec3e925c60a9c01e855905d900f600a803d02ba4c3c153815507d20afc1b292e323420ccc417810500cd20be03983e90a9a49bc9c3878c807b0fa4971803d00cf23dc90e403da3ae0a9c00a81292622019c01e930f0d4a209441f931524f614a4417483f802a04a415391d700ce00f498793110d4a20942a08e94904b147c2a6855926124d6c98a4105838a4c4498486210c1214a46ce403d838a475c15382bf002a04a498883e925c6058c2ab91a106ca0ccc10d826f007a47cc082823b060a4bd2082cbdd17f609d434f8c050c5a300a01ec26f015e0ccc01e806704b2033c40f88251056216408283a105490a9e157801526220fa49719301107e487418482f1060a4c5495a92f500ee0a9c0ae81630ab6475c8d094d10fb6019c05791f326320f5c79442a7907e4874988930104360fa497182f1256a01dc18493150e2e518420093a706da0c1497a80430dca0afc00a930f0a6a0a9c8eb815523420d942d08943066615ec04f8d96854f4c44352853504360054094826f1102214c44c82a7124a516ca21825723e6175498c823b29212206033882b290a220408249438b524c0415f92e323420d942d083330af62ff241fc3e911ee4b8a00ac83f002924962ed945a907f01d41f492e3222a444c47b928900963fe497a831305f220fa47bc30905e20c1498a92b50ffe4bd2176c3092629096e18992f480db08d40504015802a4684023825b261201e40368bcb262902ce1ac82cc80db096c984807900da18045c2860101665112036c3e925c601b440040b380f2147c059406d84b64c2403c921d00da475c03380152342011c98882ed0a3e153498084cf0db60284a628401124a250c8f942ed84b60bb4984425ba43a01b48eb80152342011c988825b11ee52f495a48f78c12019c02383e925c61c3c17e931511ee22aca1182f925ea02ac106823b24ae47ca47bc6090a160754291851da61e4c0437580b084b70fa4971825b262a1474400c2fd2569147628f921d0c12) (ReplayFast.packedGroup 6 0x47ee1dd91f98f4246128fac4cd26661fba8f9c6670b4547ae66e8580a3d306c42fc5185893e46143f651e78de613f28f1c07d072547862e68182a3b70bd494a48c985c604541c648139192204c1ef51bb81ce46ea8ebc41304de0dda8ddc26323760d9a8e8c367237346e41b051bb86c2069c8dcc6f105a546d60d483f8a367172430e51b181ce098a8c5c687231546be0498126a35b06141fd51ab83620fe28d3c07d005d469649e88b70d4d468e1f591a180aa0b4a8c9c75901d60d9a8c8d4150679463638f8514a3170eec43bc49f0f42063c1ee887710ea204449c825f0fe203043a18366a30b4d341ee517d88fa0d8a8bdc1b72639445646385e0a01f1ee43f9467d893619f40668ff5831e097a796c11707253ca638b82e89c87012c05348cf919e252a6cec71f12453376446893c99b74744137921a98af039c1344c5380aa0b325fdc6ed059d2f4e16782cd0d7a005c9d34bcb8106145a5ddd3cd0a152e962ed86432702010444f8924973b08d4a034b958456176c020935728b52e163768b5780960b424c4c553247125ee03d932692b7171c2f0495180fe49ba42cc5df18a5042e03e810a802b022c95a801522f6216417f92f4928700d429e892491ef014416848818dea0b3a42cc01522f6022c95a87dd06064c52417c6f7105d1cfe02a851c8d5b01440b6450780aa1bd41f982d288432334307434780a613ea197c6f700b21402045c32f25c6022c1a3876d26290d1e00a831522f50cbe045871d002a45ec88a911307024e9c1748021002e1dc498a8317061e4bd49448421083e1ab424783470e7e0cba0e6d3dd0a0e041c35a81cc90a705e41f581be907f0fb4169482f80b2529a301d3512775169e1bf94788ad3015ca2e40b180a602c228ec6ed07d30fac1694389810a4e421bdc083270d0d5e38a83e8869f15a43a040b3877e10d2045d317002a45ec045803101664c541ab834f2342014c028804f26024a248f982f5060e0c2c37292b525c64bd427487ff23ae487402f83890f124c3c09b8091102e4d74492931086af0d5c1bd92e286af00548bd830725120164980853d26210d3e05993150062005c00a917b069e4b8c17d8311060e050495a92f525121c5c3ff805900aa518490e930123e61004030821102ee024440b881526ba52140ed860106ae4c3c9cd93090c124c421abc01522f60d241ab9308869f02cc98a8031002e00548bd834f256a0bd417f928925ea016402a930123e614741a792b5002a45ec03193110452024440b935d28861f6c98c451d802a04fc8bd43e98a9e0ffa1abd389261e15ec3019310869f00548bd84e92742475c1b6805f015e04ac1a78091297220521a7c01522f60fa400a917b0ffe4bd41199310816700c400b8019002a45ec1818317062a0c3c95a92f525c64a2402c805500a24c048f991a10a7e02cc9848065069e4874212939706da0dfc8eb80af02564f0a1a7c01522f608441a48355261e475c1bf815f024102ce36d801522f614fc1879289062a4b8c18b92f506064ad488a91130a3a210c39191d7243a537402f812b04220d3c1f38091059e205c37a935d28e64c62045d317002a45ec88a91130166468404583572512169c98a8303062e0c5429992b525ea4b8c41793088b4f0d5c944801522f6445488986ed05a60b4441f92f506220bfc97192b50bfe02142d3483f802a45ec1bd92e30e7a0bec95a871708ae0ba21bdc37b2621169e3c493090a5a4c3a1bdc01522f6150c7964357802a45ec28f830f05ea4c5495a8357261202149c34357802a45ec2989310811700548bd835701164c541bd928905ea0c2c95a92f50ffe0fa610b921c86f700548bd911522261bb4169837b243a169c95a82ff07d24bd22d3c0810bfd0fa600a917b07d647cc114931086f700548bd821d04224bd41f591f2811700548bd835701160834019911522260c0c18b8315061e4ad497a92e325120dec0118085010201f4984921d23ae0844057850923e6229c1f58821059a06e41988257019d0dee35694dd0d7a0b4c16883e1068e0dec2478421272d0d5e00a917b0066445488983e926120d5c8eb805f0256024440b8815104220ac2d3931506060c5c18a830f256a4bd49719289105f021439194dd0d5b0d3c1f382cc8b4f00548bd812b015e017c2d3928905ea4ad404294972741169e00a917b0066445488986ed05a20cc406985710b4e4c042bd930f0f124b8c17d92b5010a17fa2d3c54b09f90d5e00a917b0a3a4c541ab92e309d24ad417f87dd25e9147603f801522f60c0c18a92b5274a4b8a1f4c01522f644548898349261e0d548eb83e9262a0c0c18b8315061e4ad497a92e3251201f41bf9397274e107c21086bd05a60b441f38347091d0fa61ab878925c50d5e00a917b222a444c17d8307256a4a2403e85fe86ab00cc095835886931c1c032803302860d5c9ee40b3a62e00548bd9115222602cc944830f05ea0c1c1858037262a4ad497192f509d21ffc38b91d7243a0d241aa94dd010a4c241f4838902660d621f4c01522f6147c29685270a390d6602f8358869300548bd80b325120bd495a830725c60c3c98a830b25ea00dc2d38471002a45ec27491d70ffe487438b931704e604cc10b826f07d20d24a30845907662c221f4c7ff243a00548bd821709d2475c09993a1010a0fa498445a78ffe))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc129865d0cd609549c980550dda16941888a1b0eaa17f417d90331f2e413c2bf85df1b45286e17d902e8f1f0c441ab8711066e272423b848906ce4e9c50d87610f1d175e2bf85d694371c44a30847709120d9c332866b1ffa1ffc0548fbd204a404430f860b043e1164601478f803e11dc24280550dda2fec9eb878f11d31ea41fc478f890a19ac054941286af272400e801f08ee12241b3866f0cca11fc32e84850cd623a450d838f14560c1c18a8311144e0d5c81091010f1e4262513c4850cd63cac7a68f390f1f1bb438b80a928550d5e32e866f1392199433588e9091211fc50d838f14560c1c18a8311282216941c98031003a007c23b8367066e1e3c5138da50afe4f041ab90a09b4b0cdc6d04a27849e405c85780550afe4ddc7d8478f8f1e42bc37094830afe149c487c90f27164eea3c7c70709a20cdc39b87171b4a3ff483f86ed0dc2520c2bf86d3120e289c3c787fa9b4b1c5c242866b0ffe02a46d286ed28571b4ca09c7550f2d369633285030cd618948008fbd204a15fc3068da4a823007400f84850cd6016480b94131ff928ae244847f14360e3c32e86650cde19ac47489c9003a007c24294111456137c9f98309060a3c3477c94138e2e1bac05486d30fb61e5a515d4111dbe0cdc23b848906ce19bc32e85a514563bf2a08c47709120d9c4e4847f14360e4c337865d009a012c2d2938d282205749e08da0a8230954128848908fe286c08f83929af3177c1eb8d78a7e74fcc02c804d1dd94fce77e804b20014f7e21294269437286c9ef93f31dda4e6418a93a70e2e405a9f9d3df14364e641838309274e1c5c78653e380c20844a4753df94364f7c795830905e23d349d08f30a7bf197433789c9009a169423b848906ce286c9c6804d27be28ac80053df809a0c241788da10afe42bc9d09032a6ef096464b4a1b8cba19bc12a8253272616944e4804b08ee12241b38a1b1dbe0bec79893a70e2e0c547a64a1b866e286c515c57f1b41286e77e82fb20664e9c38b89e9862a42ba4e4c47709120d9c9d5937708ee12241b3825308fe0954515938d14360e3c15c802f049e272412889e9050628ea518c3071e21286e9c68a1b04aa0944093825304aa4f3415c8a30a71b4f7c9c68f50a7bf0ccc19b901ca79b4f341b9836f20954f3633786650cba19ac7b283711f114ea612a8251024d28ae9bb847709120d9c337825308fe197412a825120de3cd48398ff714560ce42d284d7005e0ae41c7902b14360dd40938f68a6ef11dc24483670cde094c32e825526ee41bc79a93cd1fee0ce451593a90b4928ae7fb833904a60954515857d0afe418c82d84d7005e0ae4361902b09fa155c9eac2f51de94f3623b848906ce4eae129825527994dde9bb847709120d9c129825527560cd419b8f2b279b0b4415b86c1005d4eae23b848906ce4eaa515c25304aa28a4515802ea7834f042be85791e794f067a2857f21494eae1298255145a28c6518802ea753135c516802ea74b4e542ac9399a7320bc41838ef0a7333fbc17d8eeca72b4e5418482fd1fdd4e5680b82f120854e3e0ae934ea6ef11dc244836704a609547a89377005e0adc80e833314594dde23b848906ce4e3c823937705e240729c7c66f04a6197412a82b9005e135c36085a5271e3d449ca82d120394e5626b90b3066628ac2bd90e106121dbc87e538f8cba19bc26b85a5271e0cd4515939527324e6e1848f4ca733197433784d70b4a0cd451593951e7a15e43b78f44a72b135c2bf857d214a4e46184876f215d4e3e36084d7271e0cdc515857f05a240029c7c2d11e55286e129825514362864017538d866a3caa9bbc6c105a12016303880528bd320e1518c828eab0fb416747518ea21d54369536189ba136430e535f85760ae41c640bd8d1602f405a867108f209a29adc29b05422c1a9abc1f503f600ba9a9c6950fc6092433d88828ae717242fb43f387e615ca9a8c32b07254d36262869f03fa09da9a2c6930d2a3a1a99cc5670abe1c549b3532f898a07a413953278d3e07ac13a531b8d3e07ac13b5319898a07e413953178e5a143c2ae445f81de09aa1a2c6670cc2187a19fc34508be0cfa98acb2905062cfa641c299051a320a988c9cf053225ba987c99b051e26f2984c5c70c56179295ac495073a4ad2980d13925020c0c91652f5a69a0f7a2b9c6f505a90e5632785730bc50e461ca847d07214b8e0d588e6a4c712a493145898cee46942c452b5863e0d02954c1ab0bed4a263f7893f112a4a1622584cca4ff004c1c7527d83de091293dc9470fe549e60748264a4eb1d2c34183a723e949c6436837691e31c84174439f863e0e7c478526d8ba2060a934c0490149499e03e9396a46348c449c526589821a743fa52638352098a930c6f105a12136250867d0f42213449f9254a4bf10940409374a4bb4fcc3fb51d781024e5a407c6f1059d11be16c84bb049611bc407887d10e2475a1e6c2d906ed097e1e6825ea4af061413152558e961a0c3f852538d061622924c7d30c41491e266846307b948e60c285e2a463231c2f2522585c650223a9c7570ea61b4a911c09902e5487625b87f2a437127c3d087eca417233c30952098956039c131819b034e315c32c8093005e4f948dd815b017d481e07180d9005d480e33085a2a40315cc2f051ff8dde529a8fed33f0fd9) (q (ReplayFast.packedGroup 6 0x3fdc16986191f3617dc12c85db13b5186626c905f09ae416c33282350a0e06c47e2936120ee18242ec8aee818f419c40f906b1e6a0314129824f04aa031c4a18c9b137641ec30c8fc515662724282823b20563e6c12c89b7005e13644ee860920bd2726062881f20d6419c4a18c9b04a24794129825513922eee26b84d90ac52ace79a881f20d6031c06290671286326c4dd907b0c32094c332825526c22726017881f156641aa30cc20d04a6094411c84291dea082c019813f0c02186482f870100ca2eec04849bba0d6094c332866b04aa09443d989bb08b2082c30d84d91a0d26ee3d9906b04a6199433582551f8a187c30589bb1392341e0178ab3856e0ae4515cff705ee40aa4e4c20d09ae136482d905f0ac601bc402823b0bb63e6a4ddc25304aa2acc55a802e9287031c833881f20d619943358a2b205602a483d89bb1f8a187c4a1851f0a5e24bc82f49438c1609444a18ef5013a47924a1c9c904a609541878ff72726015482d8f9b12864d548ec49bb84a619943358251084a082c421861a818f207c835825304a2031c1018201084a10a48158a2b0cd6199430d84d904a6095401789b7856e341a063d06704a609547e280c7136e135c6bc802f057240aa4dbc2530cba19ac12a905b07de3e6c2fb85db042a26ec4db802e87df094c127865d0cd606ec1f781b89af3207c835825304aa4e4c683c2f71fed326e28f853b0a82416c83186ef10b5031e833881f20d63cd40638a2b20552c86026905a94570bdc1818ff700963bd2063c0c720be1c8c332866b11e702a4278c61f26cd031e0188fc520d6093c332866b0a061c04297860910ba01bc30e88a7115e4d7440e8a2b1dea087c4798bd50122158c27880c718c128ae026804920b6225c7cd49c98db61b7482d80591fed2466032806300c2417c81588431f890fa618b830f20ae0fa47fb485b8b2613f2413c77b0189207e3bc80c48ff328341408a948f1f094c12a94888baf04fc048438b86ea40aa162c3751bb9033e362875a818b122423b83671392033c8378f35018a416c0268ef500ae3e6c833822900b23fdc19c824f0cca19ac187830b05ea0b148359057205602a43ff871720f6187c7e294610c16326c6018db1031e11546bd42c5809a3bd402c8ff700ae197433585f9061e0c2c83587db20ad03160678f3520de2724018866f049e197433584df0dc215fc2d282c506723fdc02580551dea3e6c83385f70a7a08a44a185db18be228c6708e91103a0314048806500c6018482f902b1f8a4d9428781f128c10b1632e866f09be16940678f3520de15fc4e4847709120d9c16280551f36137c32e866b0f1e419a1abc6f50ea90b1632e866f09be16940678f3520de15fc4e4803108ee12241b38ff7058a3bd402d83571dea3fdc185905686af15fc3708357041a08dc8338fc50a7a018409f948127750d5e2bf825117fa0bd4815925f1f8a087c83342c5849e325c02482591f35033e4e4847709120d9c337865d06ae3d441c585a52166175c788804b271a407448c80cf0136061c870855b055f0c2487e4187829215ec5ac40cfa196033c7c2938f21c215ec2908d96819f432c025901d0dca0abc0248fb5099e00c412780af025e01ac12c8b21019e026440f8827178a1fe442d81870589289e12891e492330d5c23b848906ce27241c590b30bae3c44025938d0cba19bc2d28f511232289c7c2812f24de026c2a88b590af64382513c25504a2254404d811e92330d5c4e485d71e22012c80e848908fe0bc4184904721fa1c5c9d3855312320e4a2ebc35708ee12241b385d713d30c5487e45d7860e407437682fb06220b3c82390950e2e115ca30438b80b20134518901c86af272423b848906ce19bc32e83570716175c19b8a27009a01242d28a2b013627a49f98d07214a4f040a48b589a0f156c18490ae93d30cdc2bf8b5913d204bc0a48f5d271e3ea2515c65d009a012433785a50bae0cdc515857f13d23eb4683926f1f4928ae335865d009a01242fb833727e642ac9c890a5278205246cb8da316b218dc04c8bfc944f11dc244836713920e2c2eb8a27145615fc9f98efd00ae35e42b8865d0cd6218c3eb85f894570e2c1ab89c908ee12241b385d7144e49bc7808f09066e341c5154da5815e04bc0694d078cde197426f85230b4a365a513c9c9071611dc24483670bae289c337865d1b4a137c2bf85a51a0d36969f98efd0aaa35e61848f0c9a0f27241c5847709120d9c2eb833704a2341c1278da5192d289e19b847709120d9c337865d0b463c142be8149144d28ae77e80571dca0cdc1278259193127a612793768baf3b7c026804b00924e3479583091e9a1f5c2eb478f8bee176c6d145d79e4a3cac79e84770cba12143358f5707fa17f46bc438b87160d5c18a8f4d0e223d3423b848906ce0bec18383111e623cac79c94610dda115c167438b86ae272423b848906ce1e3c51589e90bae0c547c093a90716409617d90428baf0c542eb90af00b2408618390168baf050429385d693d327a418a90c693d30cdc337824f0cba094438d937d0a9216944f4857f192e341c6d2c2831b4d28ae3c78a2b0afa0c5486e4a2b8cde19742d18141066e022423b848906ce289e0b98b588f1f0c1c3c74a1b943642fc2a190c2943714b429890d88f1f1e3c0449399066e272423b848906ce) (ReplayFast.packedGroup 6 0x2bba081c25112c2093c4ac828112e5031e29190ee8187031409784f101861d9c86e40c38186040c278812f0e3a031c0629461103e1bc402582d30626115c843481f89e2061c063412f903e030c08182b9018e094c12a84f121ba04bc26c802f0096061e1848002825f207c27890dd21ca030c08182b912fe42947a280c704a6093c12a8251217e14940978f79023e479404d809f005e061c4e38999050e2742278c0c302060ae4129825509e2012c418c02f104f093c354c25113b2281c1408a8a89e3031c0618103103e13c415c897f091211dc1b0866f0cba167c6d086a90af620c2354d0af06124002278c3310282209c15c897f09e21aa429b8f4d0666405a354c2b90d5120ce42188f28d5325fc27886a910634e6c79546a982920ccc2bd90170d5216ca413cf450666000a278c99f1e79085e22c81f10f8a10d20c3ca8b0526250a004c57b0011040e41884f1018e031441980c7030e11fc244838d020611dc27883610186093c10b86cb1432272c19980cd200a292408e93b4842f031c08184f1018625fc413851f272a19bc332865d0cd64e1c10b497f84a6095426b804d005d209e06381870912040c23b84f106c2030c33786650cba19ac2cf9395104e154c10bc217206d209e9ca866f0cca19743359387104e085e178943a830f13c44d780c6820713c406389af08fe1224418838d0cde25fc23b84f106c2085c06180c7018a19744e089db0b3e274c2bd89e102060ccc6cb809b030d040e0a48fef02063d8c38780af06de528a4f0c25304aa2af401749db88fe12241c689c104a60954026802f10664e9452349c184a6095429089d3009a00bc4e08767279a292a4e9d0011ee240cc199836f1ad92706295852921dd26be79882f11e5525fe4bf8831891213c406280c708fe4ea4418838e933f0ccc800497f891213c406280c708fe0e345268833a79a20c63b3939489e3085c06180c7018a19bc244825308fe197412a82b72726012c2cf802f09e220c41c6897f029229349e68767133e410c7b290330a5601ac419499f86de0bf47c0497f9e623c8445dc36f149920c610b825504a64e4c337865d0b3e0adc061804b005e13c406380c504a220c479e8521269e479404f824f04a23d2435289c113c209f4508483184aa094c15b804b005e4e4c37888312066012c127865d0cd622ec9d690b905a60fac7d085fd04b2276c2ee90aa91770be483f48318292093c128857b0a4225fc4e98a01154a027c13e89ae89e3136412782511e8242842bd89d314020a0454242ed856e012c0174217a0763d1406180c704a6093c32e866b04aa0bf417882f921ba000c84382b72726012c39f93ad005e42947d490e90bfa177c12c89da8283012c9d540c3818e20c40a082ed103e030a004c521007e16cc41988bb0012208406940c38cde094c127865d04aa09447a68f0d21ba431c019899f0a5a1344032821709e20ccc80b82b72726167c2b090af19ae2a8455280c3005e01547d88189102e024417d8311041a08448218da3212106269ae87fd0312139a278cf4d1e1a4374863899f042e019429680330cde094c127865d04aa0c1c80b82b72726167c2b090af19ae365c552802f00aa0b1c7d88e150316063c04893d109cd085e12982550af6085c85742ed9062031c12982551e0a3c3410b80c71062050478290dd1e1a267c7a6825504a6136427882b9005e00c485785390af60c1c80b80551f623c647ed80610422024417688189e33210c6d84f058e6a4e1a77ec3111e7135ee188909893931f5430f44f193923bc40a08f051dbe13c438a80c509b2031c337848904a611fc32e866b04aa0be49cc8ef9056e4e4c39f859f1dfa3b942fb8f090af6176c559838f1e2a0dc46ef4ab38dce121433587390da61f6c3ea8796939313c40a080c70cde094c32e866b04aa267c17d831127323cc481d902f27261cfc2cf90330bee3e5c81f857b0bb605cc5d14827a07640cc7f7857b0666365a278c831018e409478641419062209c7868141018e199433582fb0622272482190910e46210c27841419062209c78680c71e9a2acc244825308fe09548638d7b071e050410bd3932041050688090c70e0e3c340a08033215e149c032825127ba0c444579091103a02441068223042e3ec492f8fda9b630c448484da3a7be3f6a6bdc831104e3c345599101018e3d3412a825121de14c409781271f0135e618890829a0f0c1c1888ffc9937115c1fc4b21860a1f7477c4ab38ed603121f9c05507e5277600f86d293930bec188904301524242418c0c7062a20c44dd80c6906320c412982552726272477e853b1e11272612a82532726151c29f90aa9063031c18a8830933f053c0a08f449063267c784412f815e04bc41849b780d6528a4cfc0c704a609544cf89b71dfa4e4c4ddc3091dd926de18a80c6933f031c18a899e9357094c12780550375267e18986db1dbe3be401f830905fa3bb4778899f112e510c77285071e31267e0548f1d0dfe05ea30cc73927ad031e40f906b018e415c30c83171de9186640f906b018e415c30c82b7133d186640f906b20ce031c79a89ab0c32415a4d5c81f20d6419c0628a270a762c8464d46198462094c12a8619128600bc025899f861a3fda4a1c24f04a226644cf828113551866129824f0cba19ac12a809d005e135c360905b061a))) (q (ReplayFast.packedGroup 6 0xc2c82390fd11e64252176c08b1ea20d64837815701aa40749a780731e2201f4176435981aa40740458f510b52122423b839906c6071c0aa8a30838f19bc127865d04aa03e407980530b3903560458f510b5219bc129824f0cba095402880d5208e071c9c9859d27d603ec1a8906f06b20554418435981163d4412a8051049e16a432e866f04a6071c9c9859d01f60d4483782b7005e0354823848908fe3e141c688ba838f022c7a8805107e61bdc0e38fdf126e460c83741c7838e0d6406a904701163d44244847f038a27a47c28087149a41bc1c6813d10124f4a526c051049e09541a8816101e527a60458f5100a2093c12a89e920de055c1a880f293d301cc78880d505f6411a1f9c08b1ea201442d4866f049e197412a859d01f60d44837893707e63f7a49bc0d5208e01d4418c2fb1e210fce0458f5104aa014412785a90cba19bc2ce80fb06a241bc9f581292166071c02e835901aa411c12881c510123e140aa8f11126e47942b086ed07e60b4a404c48908fe03fc1b78087071a02546ec41c780f23c4406a904701163d442d481c706a20df617d906e86b30d641be80790eab432c29490f286fb022c7a88051056e094c12a9393005e13648598521219503560458f5100a216a406a8077010a020478881c706a241bc1be86ed05a61d5418890948eab3f7c86586650cba19ac39f83ed1f6a443c2fc90f30c3a18242ee8eba87e700e439f83ed1f6a443c108948110b10df64f48f10838f0144337824f0cba095407d89310b39035612a8253056e022c7a880511061022e060808b1f0a0df406a8809208d03560e38f1100c60b5c1f980330286022c7c282ff168e425439f8fb501aa01fc03d90cb1fbe08440488815276e238c3ea911281ab0fcc39f8fb50dda071c78880330286094c12a9393216615ec12c82230122205c9ae882110b2035488783310ea90fce0e38f11203a0fcc4cfc30f21f9202603e80c506fe29321f9c08b1f0a03041f9904709d201f406143f3a03a071c17a8f1086fb071c1acce151e210bb617a9046838f022c7c280c104aa094403994e501890626129825505d9022e0458f11026216a4337865d0182168c332866b031201e403a90cb1fbe071c85983590c3a0df4879435980f2432c128809523ca49cc29590fc838f15ec2908ba1012a3a3a0c4c08b1e2216a4337865d0182168c129824f04aa071c859857b157a06220e3c0c10912094c23b824f04aa25fc9c989d5157a0da40668a2c83132b0466f802f009209647da408b826203fc2d4866f0cba03042d1848908ee093c044808b06ce05b44cf408b9b4600cc02f8131015e16a4337865d0182168c0459095038e442c774935d1042073418b90fd06b242cc267857b0a722aec9dd80d101a61b8c0c48331221e0fcc7da435984a6095413c93930a3e152c04090cb21e63f7c10f8358839b0c2c80e41c7811642546d18033026202bc70a838100be40244e0808121963f7c268821d0122205c40a93b710560732045cda3006604c40578ef1038e407404583811012270426890ca8117368c0198131015e442c18790fd11e6432c268808a91e71ffc38b86650cd6021447941c7818202bc0988da31de200cc2d4866f0cba168c332866b1dca202488588330117017c865852d06b24f0c284836d1152537ca14808b020e071c7ef808115ab10949cb41c78cca19ac0e2860d038e189456a87fc9013017c332866b04a2385438e83810bde2704a6f8fdf0c4a432c04588e30c1a22bc6a88ad5103a20240e380909de3017c4538ee92216385438e83810bde2704a6f8fdf2196238c0454ee9914e20b402f810906da2704865852d0a113b9626790b30cba19ac02c86f7065e3b8e41f82d31dbf0fac2fc4e158a8643ca6d1d04705fe2d1c3ee90949b431e3c9be4cd7849e09445ebcbd7199a321c1438bd097af2f5c69a827d18892f5e149828117d12d1e823830321f92c8e0a389989567005c0934aa197ae4eea542c2831a65293612a8251149301f40934a11969209f459844a58d0e12943f74a01a0e60bec82549e1a0d614cc82f49db89e201e4063497392e62e424e9c25304aa09448f2809b013e00bc127825113aa274c4d3827d13e5274e149930e938302149d14833810a1c8c41949af8152187a4cfcb2d16b603345d0497392e62cc24ccc251049e2e444b98b1f051e2cc24b9c29b05022d224b0c96120560c54821496185f60c0c8354943862240ba49bd04705fe425228ec0c3002e3bd428e8ee300fa250c23b8489126e0d9c0c99398926f250c061851d1dc601fc03e807b1de23bd4244847f05f23be44ac8f15071e0dc43ea893692b3009401387111565250e061851d1dc601f47788ef505fa3c3249bcee91de23c04332847f090a19ac78e843b0c4a18342088dc6832f24dc0cb451d8186147478080831dd23bd40428ef106de11fc07f8489071a03fc09f825102d209bc59c451d9e1203fc76f8ef5027e030c00b8489049e11fc0b4894301023bc41c6836f16464e6417e82f904b23c3477c851d1dc9250e28186650cd60944774861d04de18245a3413f8186250c79a813f025a3bd40398f689287052c0a281391dbe01cc790485ba3ca031e42d80c70a4a14ec861485ba14242bc29790aa818f031c863481f8d8600ba278c6ef009a155c42d40c381861dfc062412f8c12) (q (ReplayFast.packedGroup 6 0xdd4a678d128f9b1994244847f072e19ac30e8fd71ebe3f047e78fe31fd2181c1ba8de88eab177c6f3414186ba0502274c04b006d0fbe176800286fb0fbc12882ed06fa0fce7c082f71ec90fbe12880031ec60df6137813b16850d6687782f7207d0bb681d82f721b9071e3068de882cb4e54515906a825f431c17b900481ab400417b90ae818b3ec417b8f92806f0d4c930403184a200dc87080d50a3e05948598031203a010c37280c51e22156c2a890f321fa432c38082f706120c34823906f212a059c0958fdf10ba229c9ae89251f6a012411d83ee825708e49ef8ff8818b43cc06290cb00ca02240b290b30062407402180d50a3e158c0958fdf043e04bc04882f5060e411c83784e902663e12097c0d5011203140b28563219642cc28f8817102a4d749db94691142071a095c0d5011203140b285630062407417a830b208e1ffc84a40c586b200c60b290b301aa147c01b90e1025e005c0188051009601540628f111f6a0bb4865854f21e643f411488970256228c40e83030122411c02f93a306fe3e12176c2ed21e504ae097804b1e22005c0288f51025204ac41842ed825e012c788806500aa3ed40288f510062035428f82290bae04bc06a804b0a0605942b190b300aa3ed42ed8f1104520194018851f102e4d7442c837d221d04be176850701aa147c09790fd006e4384879854f2196156c788806505da3ed411481652166176c1bec7cd100a0052176c03721c2035409790fd0ab63c442a790cb02ca42cc87986ed0a3e11dc242910f28d222649db88a122260bb416987d507f10bb606a803721c243cc2a790cb0ab63c4428f81652166443ca348899276e2284889889f27021764335865d0bea1cfc4d59095041a0bfc31f90470c120df2097c2b702ca42cc06a803721c2094c332865d0cd609541768f110aa243cc86583f3221e17d42ec87551356025c11a802f1fbe4d840974755806e438406a82ed1e2243cc1f981652166154486587010db60adc28f825308ee121412a82511f6a01044928899276e21747ef8075005e1b0416983f90472115c10043f381aa00dc87082ed1e22154486590f302ca42cc36d851f275a42542838fb5172a0c043038609208e444c1bec8611fbd0bb639382ed2196136445d8b4685db0594044872701aa140c2b141cd8dea20fa0b2c0d5006e43842aa855721fa3c440e68f5105da059418a906e839b00dc87080d50a92432c2ab8f1100ca155487e870121e6147c12986650cba19ac12a81cd203a4e4c02c86f706fa3ed45a3831700fa020484a8f851fbe187441f86091a82443c2fc85dd15d50df60e6901d0dee016401b90e101aa155c788855521fa0c5c16983eb2129073601b90e101aa155c7888555133d035606a8a2706fa3e1403f807303990df651380d506fa3f7c03a808303990df607f8755208e0fcc85980d5002e00dc870848908ee11fc128837d1e222024479816302ce41bc1c6836706de24c4137938d1a0523ce0e28755208e0fcc859803721c2093c23f848504a20bb40558f5104de2c7c12c8fb5047642542188405167920261f990b3006e438409482ed025a3d421bec755006e43841be8789168d0df63aa837d208d1d5651380d5010a01dc0e6d0cb039a3c421f9c25123ca0fcc788853d21e50fce06a80792196148c87940d581aa43f41f990b3144e14ec87943f387e63c443aa880901490fce3aa83f310634d3c7c243f384aa094c26b8809005e0ae4823875507e63d4406a90fd091211fc07f812b12ea14cc865926f22160e5c1ba8966901309541299393203a035487e804d061e3c423aac3f3018a035487e803721c209440b38f1123ca151c87943f381aa43f401b90e10912094c23b824f04aa09441f9816302ca3c448f2853f21664e4c029859510610fce06a90fd006e438412882ed21660fcc0238f110a7e47921f9c0d521fa0fcc86584d904a6095445d802f208e0adc3aa43f381aa43f412883f323c90bb602982ec87e700dc87085330a4a3c44859804705db16549f542af8a4e4f7206ac03721c203547889389219609448f281cd8a6243ca06ac08b0f120312045c163008e029201bc08b1ea20fcc0298037039a058415780a501163d4401b81cd02c20bb47c2848908fe01dc82380d521fa1dc4885839706ea04ec5b340d5806e01dc82380d50eab0bdc80e42af806e0fcc06a901d0ab243f43aa897f00ee0aba3aac03707e6156487e80d5203a0ae4157c2f7208d073601b83f301aa4074128906f039a47942ac82ae839b1d541f9808b1ea2014c01b854d00f236820e3d10f0f9a444a01bc809038e0bb47c28f1100be04dc06a901d006e432c29681cd212a23cc9ee82f5061e22bc82390fd103a1c5c2f780911fbe087c87948f38e0e1c3c385910b208e444c1c094de839b073478841c785da03540458f510b52122423b836302e2071a45dc25304aa0ae4042802e87e7035480e808b1ea216a4337848908ee19742ce83f306c641bc0e388bb14610fce2d4865d0cde16740458f51049e09541f9804702c203d21f9d0b307e6432c29085a904a2157c8f241cd81aa07321f9c0d50b521974337859d01163d441f988bb1013202478848bb891211dc1278255008e0584418c36301f5202606a835986b240721f9c5a90cba19bc2ce80d5203a022c7a893eb008e3c441acc2f5061e) (ReplayFast.packedGroup 6 0x94446f42ef8de60bba372c05912611ad62ac92728d530214497466f80b2226a335d31d04d202d49b74665877e06dc64d465d89821fca2ccc699201d165e3df87c30ea1163e3d785f88a3b039c931448581d24b8a23fcf4b1e9219c20cbc4a904cd00ee057803b032d106e313933a88331ebc8f443f383d2131421843ef871e0e4c05a91a687d31a34134438b8b1e1664338437d8836118c20c43598db605eca3443558aa2022a177c05705dd0abe2ac94508087010c372945a84fb16fca5e421d80ea05e411a8206838f09f41448b30831301ec0934165850239b209fc4111b8504d601393e0821308a49c240c58a92030e2c98278806300c40b28189018a258409a835d018602140c480c5026a0d74061821d12c201f404084890cca11fc335813f062a431c7ed8f8102120d541c991010c4a441c1b981c6827f06240628961026a0d740618081027d04d609a906b061e3fda09ac315204103160c480c50a3a3bd4786835d1375042639c8189090a19ac4b0871d043a17bc09f8315060e431c7c08fdb202e134403281350de20d740618f4d004e005c01980af27ae0b4c16883eb07da0cc47d88797042205dca6f836d021220b4a1488210ffa22a440c8da50d6a0abc0488571215e147c13c413f831208744f08fc520be41ac48c830f0e023fdc9ee86f106ba22bc061813f1e6a207400b803301220fa41088f9a843b087418b831520ad08766d8906a83131d9c1ac835d018a14741f781891af641ca0c4c0c506b20d7428e83ef01860df4042838b043a06221c5cd7920bd08763bd8a1a83131c1c062835906ba14741f7821d0066030c02e813f27ba22bc40e81890121087677e8f3483130d641ae80c3018a14741f7837d00fa02141c58189062208747e243ef8faa0fbc1c5c0c506b20d7428e80c3010201ec1be895914020e2c7b482fb1ec90e2e061807b08fe0204244838d027e0fcc9e6838a87e705a45b343ef87de0d641ae80c50a3a1c5c3ee837c87df1f74373835906ba030c00b82d3004e031428e82b7091211fc242866b086a0df403e82e907261ce436987a90f2d0df61be894320550df617d82ff20ad0d76028835c86b303141ac8ef51dda0314590435986b23fdc3ee8d0686b30c2c18387dd20ad0d56244847f29be478c05442eda73240ac9ea8ff683133f247b69083211a3ce410f8354806f016401b41658f0200c20a0c91d0f4904be027816a818f201ca6540c584a204bc0b291e5018a1df415c807712fe4de4063410383e20902062c12f09d20504062810282cb050409784e9018a0594081c1030efa06220b2c0770a3e0bb40b2899885db01dc15c8253049e0954128829106b202740174141825e03141288141057201dc4bf877d05da47941be87830ab90df626c85511176421c023809b16463ce2176d09100ee0ae44bf907f0a7642320a0c12f018a13a4081877d212104be062848908fe0944097814100e601dc1c68cd701260bb47e490571eda40bc09c826f06de2ce2176c14119ae024c062848508fe04bc03b843100e6005c1be83ef04a209bc1f9813f027604e4176906287e72cfc2228b3c87df3d9417c8f6886bb1bc41ae82d082cb093c35489d28283030c023814104a60954413802f05721de40b24359849e09441ac412f84a6095403a80c3008e05043bc8165057221844bf802f09b20fcc1f7812f05da15721f9c4d900ea094c332866b04a2186c10143ef84a2027c42d437d9f820be41798fc509d23ef20c4d01705e6410a081c103061a0c047f741039ffa0bdc81740c58cca19ac1288cd704721f3406282b9015225fc30f8189020624bc42d41038572094c127825504a2027c04e802f02060d661ac89f7052e271a1acc27f05162742176c59727d5062638b80d588b25182062ccd70472199433580c501aa27244c440d58f9a031426c818919ae08ec244847f0cba19ac128816505da0d642fb80d507e60df42a8808b269e4794937853b072e44048218fb11e9a3e041ba85db025a2da21bec18902ca0bb41f9825304aa09441be91e5013a00bc33786a507dd19be1278251131e277c13f8a0c87e7094404f816723ca0df629a853b21b90d663e68cd7047208ec332865d0cd61bbc026854d0c461e3c2fc851b0f9e187a176c3592021035606a9032825f094405291e5009a031a062c7cd018a4d3c0aa815b018503163ee87cd19ae08e411d820d05da147c04f809d06fa13c406280370282030a062c66f0cca197433580c51f7a3d8c80b943b1f2640447f7817704de18243818914818b19ac32e85f70cca18741f98359018a410c7e090371f2e1c040bb9018818b094409780c505ee03547ed85db04de18246ac437d8cca19ac30e825304aa15749c9800f06fa3f0417b8fda85db335c11c86650cd618743e6825304aa094440b91e5018e13c49c9800f025e0d6429482ec8f9b335c11c8251012e01cc03b80790f9a47944ed88311fa63f5c2948fce9063335c11c809700e601dc03c87cd0126005c11d865d0cd6276c063837d23fe4eb42fc481784a2410c81b903f0a5e47923e6c6650cd61874244847f090a09444ac87d5072e10ec3e6881720a63d941549036902f205c7ba90d5219e430c1ba84110c16371a40bc6650cde19743358251102e44647c484110c1a09bc696481784a220247be8f8d102b18242088e509013)))) (q (q (ReplayFast.packedGroup 6 0x1cc1225047808e08f2078c4ab01e1076625e81d891032204407941f0cde314c82343dd89260f72885c05506c1441e0778264a20307a412050fd89321fba879d15522ae14bc8a850ef8f7a1f043a947958e3e1e52874c18d2611130625d84c11cc1439618f849b1005267e3ac899ea1c31e846ad47f1893e1fc2366c6c70d99437600c8029037d43663508670879f219c40183cf0679435601480230241433e27b805aa19710fc72950c7878e10ca861c3bb07b542fe2e987968fef12f40ec87b903964fd220ec4bd24ba10720eec7a10cfe06348c241d98d321fda005c1dd00160762852c185214942e60e590a0a1670f1421a50af896212dc73050ab8e2a1b4a852c7992645428625e87b927ea166277ed32f03d23bf41f9509986c21bc4843509585c60e32848c36300a2423637682d28b970f1c3d385caa10f012c16950838f8a07c4a6189c10c4141fe8108667276141ee343818f23f141de2e4942090530164414507380e60482837d06f1c0a112c71e506f88821114707506b8036008c05050678f561b4a831c05100cd417e028804f07e9416e3309324a0af125419e5053892a0d02827c021002e03da825c0472979411e34485a50cce17f2821c4a9206d40fe992942f048d40ee808804b07e940de0d488f724c533762c28cdd24a53cf679e8e3d0892312a819c32b01be50f2817c799235940ae37285a0a04b1724810c4ed26d50b2e0d982cb07f540760408390a0330aec15c838ea02f4b049198339233140461fa8fd705a1403ea0a83428fef1ee43fb5005877e1eb43d48930a0031f9ca364ffd83f207cc0174fef9fd202041c649f78fca27da7f4c393071a3f8e38e94609fbf005c090440d881a4a6222fc68d0952117a206c40d04c11ede26287b69fb74c842cc48f79fae23dc1fa4fd787ea1bd41fc4fd3895206cc1fd805104c522ce34c8ec08c9f22cc46285830c9e17827e7c4a3068250543f84999877e26625a3c3f70de22d1a446c31f111906ee02481ba9f930c7c19d488d89462064a0a888c9f8b0c3494a4efd9dfa10d27e0d13f225a0c348a34fbd8cd2196c2fb46038afe180a7d0cfa1247a476c8ab4fa19f420c0c187921e9f6b0bd48cb4fb1921623fa7d6c07300ee0e327d4c1ed24493e961d683a31ba53e8689782f722793e6e280832f00a60d827a6c4a7058e3d327cbc66101ba02fa7c9c311062a0bec9504f8d85f245025b4c5cf0f7a1ea45b44f85835a02927c0c7b9039644aa7bec3bf08613de613b807b26493dd625381b301da098a7b8c933128216627b6c65f04ed3da6a0082729ecb011c0504f639ebe3bec1898f0e9ebf3bdc82c831720d93d7682c902d05fe3bda77ec7211df93d5e4a2859887cb0f942474f5180ea081a1bec87d06f93d3602383608be701dc2f94f4b80ee518248ac75712293d26315933a8f6f1f140fe8434836f1a2c0db47b58f6a1edc3fd947c9e8b23c4173939701021882798c3bf1dea22243f28f309e8307ec13a4f3d88a2111461d4f3989321fb279ac47b13b53cc61df888909861f9c4984f2b83d60902792c7af03620fea790c7110da53c763ac83649e330b5c78ac0ff06ed3c4602985f6833301cc03d823e832b07bc2888620800b0664002819496430af45904f0d888a29e2784c57f25cd3c0632a92029dfb01f49d34ef98fce0ca42474ef5894e0b243d683f6821b079c0864ef1857e1e641fd480780e60292078c0f1100d3bb60f091e09dd317247084ee584a60f0499a4c578236315a22fc1b308bd385615f83f49bcf276c9314db18b760aaa6d1c2c727d936863c880c693b74c9405a89da9af70da43c083608d1f1a3c3384d79a6b21d3a6a0c1a1036600ba696c6e50bf5341e253848307ca0d8266bc2d9088a4a2a1afc48308ea12241af4c9b890611d41fb4c57823200ba5cec19d005d2da61e18796818f031c4164b4787ee0fe402a82d0947728dc51d86d296471a0c3438ce296430f0401749598d1213b44ac85f4900f1a3413547398d1a12a44038739263a1b9c47081a1005d2aee4728017009a4d9c2b24a4d871e289c1c94a3180a6159a1afd34306be123a515c051032528062598a00944f01f4a304a1b84d24c7402793fe940312c46e449f78786123a497c92f07f927a6247934306521b4a4f0c2c906c9276e13b932500f604824e9c8fb276e14224e8c0530a0127260148206938f1bbc472c56711ca15724ddc077272d0f861f0848e836f06dc135466b8d1619aa446c74b111926ae3cc85fa933f12ac078836693331314247497f90d24ad24bac05123052586254880692b3199c2ce4943836217ea49bc4ed0bf524c6369892505ca10ca497c48306d11e6e3cd946a924b1efc3e186d2911b03241a0486b911a21aa48cc4a92639245625383b105920c941b148f38ec21d8c36946478a3a48221acc54706b109f62ad827c821314f408440bd849e02f21cac6470729238e29d933691c30064a0d46658f5e199220dc6930835237e37e8604838f0a140e348bb8b924aa244dc2a326b5216e25491b490b30ed48c943498a5a0d220eac06f03a91a7602089248cbb1a7432e4599897a16622d3c07d0b4d0d5603c8354907f19fc90d48318a7a51a2416c04110b1209e03a8b9c9033128c92a48178956315a403c68b22f51f3603788e28f1f1c1c1b987370ebd1ce612788e08dcf) (q (ReplayFast.packedGroup 6 0x50ee38d8764a87308d4a0154378fce1f9415b84d70dee1b4aa19c6df0bb215e4272542d8e021c0c81c4aa18db61b6485d45b98af21b8455085b8a85701aca2543e780ee0f9aa14c6070e161eea286c06f0c1a1432a0dc3d5018d50561f5941e825f0124097541384ee4792005c6090015418e1f69062a823405430486b30c7e1e9448d88d4a80301d402494c08c2f185c8c653f581d21682786cf0d1529175e1a886e4806700cc2eb53f3843e182431f53eb86a228aa487c57f007e243ca4153e1a58a176495b53d582ce02928a8d14f0a4645429e9c2c1089e48ca9e8c077274d4f3635487c5298942e61dd90b8a74710fc266535b8582000a954c7150a2948c641f87a1246142fe03e93a0a0cf4e8c29f85332591412e34592a891c3093c47050198976419a459c69511653bb60b0904a9647067c77646658cf22c8a244c4a90cc90f261e490be88ef1224018874308ee0d9a43bc67f10ed0fbe80c83eea37712ac8dd41df80f6077a958c4bd1b814aae18482f12555451e9ad9146834b1ebc27a81a50bf1372e25b84b30962372a8e9d2f7190a45a68b4853722ed46f61fb856907e9344668891bd23a60dc48e14d11a5623444949530f89461fb24cdc2a113354bbe147930e9a5b07c4a5a4d2583621ebc6968f24977711c421a481f9776207c2b34aefa4a6325255acd250b3234f24e2c9c525dd2ac65778ab50c4e2ac298ac2c726293c9622d8f24a537008400b80fa95df18b43198aee95db18b43198aec820b06740824f8d9f1a4a6c17d915a9f1b0c447c653c3a29e4a3417f92b69ac71a5434b86931ac54f063798500a76b494c5aa4c9b85de326a9d5c7230da54ea602984fc93a3166c4e853a590c2186a8aed15b0a4a45729d1d2cf0a4e4b4a975d2e90a4e4baa4e9c9d311bd4bc697892d922aa0c5c95e492f925e13ea9cdc7ef126a12dc9ccc89109994cde97b9169266e45da9cad157229e14948a8451b8d7a146a9c8c6670cb217e29c7c47b08e20fda9c6c1a9048d041e02f8106a71700a400d80f6a7130adc9c44da3894e0d8c6d1836687c33e841f0906d1dee3d8e181902c9ebf3d8c7af41b7895206da97dc53f25f5266612889989ec73d8c1888315212535663168d58a52b350498e4f939f264a5297bd2f725fe149c983538985760d8a99bc52522dd4bde299853f25ed4b9e97383ad266d4e1e378875aa70b20bc2d05379961e18d45c941058ba204129bbd25319592e8e33b8675174549ce9398b36a5e34bc4188831322ed4bc68b0831525e14dae8a982ff25211ba637486ed07ed4d9634a8588a23b447427d519b8dd6529a623c6790cea39fa58fcb1f188e18bc73d4b1f8c6a189c6244b0996c22db41ce8b9a960f19ec33b867519c124be02c892e838f0a440e3829116120a5458f41c7838e0a0c5834ac58cee19d4562511d895206cc0298262828b05148cd814702a244728a3d23b25260bd48aa4f939f26451c17e8313227d451e7c9914705f2458a1fec7d907f94d862548b2107f20fdc15b8d40a6b74d6c8a282f122694d6e18382fb24514d6627e801d0da54d3e82f80faa6771d2c18f8fce81cb039401743c18de22d5a082c3c10209033e35e80ce99cb19e433d867719c94cde59b83a725cd4c0e33c8677175106960d2802e96572cac5c6829919912cae151829b165527a625389e8a5df27cc14189ce938b0a3c14d89c499eb19e433d867519e93c2678492ee903f207c2804b9d809e2e72642d303261614cc8b949f993f216ac4fe4a85990a2a146654c85851e0a6c6425335803a03ea999c6ef09f1274637789d0a64301245ce80a6a62b06b402d5277892e125424c8c9ea45708ec11c834ca26f01e41f3c04b01490f861f383e099772dfc14c8cba9f8344dc927922b05ee0c3c7e0524fa26e0c5c1808fc0a45744c41819220a26f44dc91582f306163f02915d2a105ea458a89bd24f24560bfc89b4b29965249dc17b830f228949de89a830324512ca693b917705ea4aba44dc89b03862ca414a8b0e925f129c0298057125d4a5698a928b252a0c5c89e5315a62a455c180914ca62b0c0c17f92bea5b707ac30e4f7d80f601f47be4c8399064c5414d828f163d2d8e5b2839d16b128f624a849914792d3e5a78b62a4bf01e40b84b63a4be35ac1d48b62a5630dcc1b792b0969f0eb45a74d1186ea4b6a59ccb39075a344259ccb3907422cfa688c3a31a210fa607483e8a61f0a244d35309926a494a973cd0507522cfa939d25316953abe33c86770cea3aba937d3ef24e649ba94cc657030549ce14482a1167d49be584828f161d340e1d083a71a052d3e1d083a7169d2d7e24a849916bd183e349860e939300844e4525f87460e6c5aa525d8d16205a833c69b03a209c23d3c7a720cd495625b84b51acd486e372880f283e1682904c1af048d480e9a487eea3f30eec87251e98582383a8f1c1ed05c610da8edd41f18a6098a45dc68b117546d63458268a35b1a2c2fb51ab81da469e0d38262828b466c890814522a546664ef829715293f7e00c8fdea32708e413b5183a0d63d427fac04b014127760e686f513b91a0624e86811fe945ee9cb89bb010208f2883c28b1aa5322e34681a7220d09fe13f82970516322a13fccd104fe34ea47ac8f50b31450624c843f107e44b699993bca2571ebc8d5511983a24282889c1ef221f) (ReplayFast.packedGroup 6 0x58c0b3813f0552149416486e509e20d9a164d03505fa4172154c0c5007601cc03b80750016147c055816302ce04fc245802708f20aa47ee8b8506ce13c47e685231fb10aa609f84810cc609ec3f387e50cd20adc16490451ece1bb436987130c4a0aa482a42c9827e1204245838d0fce1f9433184870cd20adc1648f831ed61bb436987130e2210ec3128f8f12e63e2a164c7e70fca0adc13782c906de0dd483690750dda3c82164c48109160e34331827b17be0dcc836821905910dce240866304f6196c23c826918fe0be41648f4f0d8209641f58fb285931204331827b1a321f9c3f284870cd20adc37686d30e2610ec3128d0f1a2a202420587f6827f196c23c82690902122c1c6866304f63ddc81c8fd11e8641841b7826f18fe2f7c12c821905fa3e9c842873f2191002e240803b00e601d403b8027018a1f9c24587e5090e0adc0058f7720723f4416490c90dda1e24369838d20c21c4c1b7843b027e435a164c03b018a01dc81c83010591002e01d8077001614bc164830120810b26062851f0cb619a4a299465105e4eb476f400b807601cc03a807700ba0b243c48f83208a3f741b9836d0016116c849400b8e1e083420282e110be508c137800b21e10dce3bb8fdd208a3e0c240866304f6440c1ba826f1a250b2601d8093090201cc331807504f601dc062848b090e19a41c682c910021c4c388843b0c4a116c1b990751ed640b44048fc686e71204243843b0cc609ec1b98fc305f23f2a1b9c3731ece0be47b74373967240c482a904d0c1a10241b98dc69673202417c909a90031204245838d0cc609ec7c1906d1fba09bc59c46c1a08a0be484942c98902122c01d807300ee0e3404980270fce1f9415b86d30dda0b245a7906c8077012c062851f091611e4052803b09ae1b0416881410116059c1b394530ef643c48648523216113a686482d5a162148486f403b8a3e012c052848b0cda00ec27480698116057405f403b8096147c053820d014a031424584790902121c33482b7005e05d416a84e901160574a4583cb2642060c11c81e320763fa41b3917b09e200ec834908f05f2410201dc80120723d0c7bb90a31f4e0ac403484cf0bb600ea400c523206a417417c908089d3147c02580a7018a196c33481411052106620c882e86ab150429490c885ab031428f866d0cb613a40b381610b4609e40a0c14105aa431429090da85ab14d429190c08283428c85385292159031628f866d0cb620040a080c5226e51b416a84e902ce05842d1827928b90b5628f8141018a012c03c80a7226e1364245866d056e0b541aa815d017e00bca4581052889522e2458479059a0b4c378836685ab147c4008141018a51b4a2e851f028203140258079014e527c26c87e70cda1234331865b0cd20adc37b8829286e188c13c87950e3606c42fc93ad05a95226832854120d151b689b949f091611e485886e510b209e2486d49f056e1bdc3cd86b7a08a0bec83641cd8cda196c01b85d70b4505060a0949f100242c415b86f70f36411428f882f04f220a40e686b7220907361f681cc8d6f19a43cc947707d6073617f90928283200428f85450a8e1adc18b83030282510481a414189b2140c3f3866d091a198c32d82b700b21b9437b8829286e09e441783310f361e541e5871b0ae21754a36903120aa41340e6949320a224343c88140923b1e0c82e46b79002140c28f90ad105220bc3d79488818b2004a4f851f1e1e3bfc414882f018a1b643d78f1a818b527c787948f018a1adc4008eff056e1bdc3cd8ef30a3e20bc2ea88290796527c787949d121a247418087a51df60fb478d40c5856e200477f86f70f363bcc15894370e363c5c33184d90cb61f9c336848d0f2a3c7c37d851f00b2527c787948b1e0e0314a4e8f1312161cdc35d87911e3607341808efaa93b50dc38d8f1704f215c43728331018a524c7894801a93a14fc400851f0a7614dca578f0aa9673bcc17e8ef6a95f0adc3cd913721b6059ca55d06905fa4102400d49d0a7614fc28f880100f23c2a4dfc12d137d52a626c848b0cda11e415b913706aa029c0b380bf06ce00bc08282cca93b527c28f949d1e1e01e4400949f293a3c3c28f8079009644dc26c82b70f360b4c82294a121be528e29a90f0a9430ac41e580a7041a133c245866d02ba058c7c18f4f017e01a4017932102ea3ecc01d85db21e1527e15b86ed2155527629e90f092a31ddc4a8541ba20a42c48848fb30f22506aa4bc56726f94eae01c92268f371f9c3f284d927551d36484879b0e991d163a2800728d552563f28721085e1f22429c05510a55246292882ca91f3c1ca45c5411e1551c636d853f28e1522636b86d9222243ac06290d2a8771f9ca1d54838e3643224a8c7e70916120438d8951071a1d92855c7e70fca1364855548180a20d44a3ec15727fd51e636d86d70f0242d2a39c301209151be2bf93baa8db40f481a9039018a4122a34d0f10a663c2a4b9c4110c1a25caa33d4671e16431429390aca8cf519c77f85312145519e291853d1e055176a2e90ad0a6e436aa32d08f0a5e4212a31c61f2889517629d8541214d25ce1b88dc684ff320c13f897285ab0aac9ce82d4a8b31f0430d5457a8ae14ac29b90a2a8af430429290a6a8a7514c292852f2159514e862853b2145514684280712061512681e80712181))) (q (ReplayFast.packedGroup 6 0x3f340928f72881f002c3c284ff0096000428393ad00ce0f2c11086db0e02103a110d0b11f66424c2ed80fd0f96442207ec22b0c0e21e44024001809613fc3c2800b0fca11e432d84870cd217d400090b1220a1b8c2ec8853212608847ee80fd07f23ecca0d82d3059a1a741158b9507aa1af4378889f174a18043e4813d10fe10045bb82a308a503f603a804b08f2196c11a8ff501fa058c1344221a126176437185030cc619a40e2860904421874a08844b1cf5214e371800b0c7e3ecc34e889f2702214c7ee860923b1214e02584790cc6120432d82391ff205740b1932504d22f5a000c4ff0cd2196c2fa804b0016122c24087011542000485d885310ba3f9c46a8dc71ff241440b382fd20f1235600084ff00161c04334865b0bea2a8485d885310ba3f9c025909d06020c4c828907910c21e0c0b38aa7222216c4598911690a7002c45388ad26ba240c34e8fbb0c7e4274180831320a241e43c18aa72222237c88b463fa3460fac50886f1027a314a000c9d3000218fc3e984ff00161c0442e88ad120619a42818663038a18743f28481090e10c43e4871910a60c0417e909b20b2237c3c1909690a740c481a85d90fed18fe4e984ff154219a432d85f5009611e4243863f10a6235403a89bf20620c4c8168167014208d41fc931d1f320b341ea8351196e096479949bf80ea012c33684790cb6121c18082fd210241643c18167212e028411a83f91f3e4c7416683510b4a3cec2bf825919c123567e183011f95214e380804b09fe002c42988d51f860bf47e381671422103c7c848d5809601d411c8ff90b82029a429cfcd206a3fe417e816720b900064e984ff0cd2196c2fa8d15000218fe2ec85dd1f9a3e8c4df823910a500064e98d150cc6140c27f86690c36196c2fa804b0f0a002c3ef8f230c0e3a6c0008fcd0b823fe2000c607001618fc46a88d326ba4edca21800128bd18fe33185030cd2186c76f863e9e473fac82a8ff905fa059c83e463f8096002c74d8f230c7d3b7e03a8fc305fa1e2c7e34d1589fe2a84380800b289e21724e9c4ff15421c04334865b0bea002c03b89d31a2a217445588bd1dbe17642ee90bd1f461e44a14840108123d2c84086bd23453b7e30486630a0619a430d804b001640547918e9a9a2b198c28184ff0cd2196c2fa8aa113a6186c03b804b0016122c2408d151b8e3fac7e686070bb23a6c76f8f23841a3c862e080a09dbf181c00688049b8f01dc7fc842502ba059c7f489ba9a2b2a844e987850fbd2cc6550804b001611e424388df0a121cdc47e8909166208d41fc82d3059a1af4198835106d61d3c791857f1ee52cc62408487086a3d841bf89ba93a71c0427f800b0a0a1c8443089d310ba3f2c1898fc7154e0dac7f285091ec1274e380800b289d247684090b5062624723fbc221202913fe00584ff16621fdc84790fb062e0c041898f0b208241a43908783154e0dac87a90f713a63dfa687c72118ff0bfc8224b3995421c04a274b3189fe1f4c87d4a1180960fac11d906b037d1e8e00587288e8b1b6c3c8872911fa4d7448d947128b613943d187451e251f363318481282513fe3858785001643c485686db09fe3f64306d44f0f9913fe856878521e2284427f8f0b00721b6c00583150c1a41a49dd87830eee4d7487a90f7163323f446f460d8cda198c32d866906060c5482090690bde1e0c35e90f512ea1832508c70b0f0a140c00590ad21e2423c36d83010e52410447e88fb26ba4edc3e68fd901022c6418b83131e1628448344b198016122c23c86630902196c2dd85c10ac63fd40258235263a3ebc41690f90dea019c168877f0f1609fc6d193249423059c1f349bfa06a25ce180908089ff012c85686db0e16002c32d8669275a17d487c872911fa23ec9ae93b729221f347d78fd907d650e2035cf87216a01ac36d84fe90133c4c3c18ef69003425c18b8f128fef1e1487846c182ce02aa306c57f08fd102e331848124950a460ae924a827b122c23c813c818b1cbc369400b8522102ca1b87130e2e20a428f882f001603143318481090e19a41b7873f036210cc30d860d0d823c7c29890fa8d831b047858efb1de6181c118840718711b06298908f05fe4102306cf0320720bfc842440b80160314a3343738cda196c2cf835d0b390dbe32d86690b1d0a46148800b018a3c3c864853128d10a46062800b05223c0c2978f0a852314cc2a390c4838f0a440e38a1116310aa693793ef16322e5c1438b488387070c44d8b19172e0a4c598403ba7963c1c29990c080170314025800b211a20a401d9453219104f60b1816706cd00ee00588290096423401d8077027a0aa416490b08553149429190f0827b031400588290096423415482d30de20b34240803b00e6198c03a827b0cda196c0b383510b4a04f429290ff1f063f747a7857f137d04f6a2990b08017031428f800b027a050416ac1cd04f10aa6a2b82d4827b03140058141001604f415490650a5241a2154c03b00ee002c09e837300e60aa41b74373a07a14a4820436f9ef614a47bf42a98a3e00ec372827905521204245807300ee0e341b78b67075a373a09ec51f018a00ec00586e504f20aa4240848b00e601dc1c690c11eee40e4830836f027a2d9a154c48b08f2216209fd06505fa40f2005c03b00e601d403b80c50a3e122c23c800b0156) (q (ReplayFast.packedGroup 6 0x18347ea40af801200048718331023e01ac86f86db0a06002c3f3848b08f2030401f857f02120d9c44e8211104640f41818f0709fe3dec057812d01a50d5e36d800b0fce1bd4284906506a625d48718f470afe042444e890b06ae0cc4a4990e7042240f4181830108fd0d5e37a82d106ae012c84483171e0d142618a831308ff3c1c9d6908880d71de43768009023e0004281800b0fce122c3f284810cb619a415b90e30eda439c03586d30e261c5c876903d289211fc7a38a2b06a241941c7837105f60be47839089275a1cfc8758fab0bfa1d5223fc6e1021222649db945f21b501ae004800121c6047c376837300d625d47a3857f158101ae00f8193001200043b68373091611e41b3806b0fba4222035d0650dda007c16980270916120418882f91e0e40f43e483932741002600587e70fca0adc004806b0dda1c44284406b823e1b8c2bc857b00d643fc1ae8f4e80d700243b480090b66047c371857b08fe1c042bc800b00d516ce08f86e30af215ec000837300160d4c87f8f5312ea520437a8f87167250aa23fc0010a06042c1c080510b6640b418a847f1de516ce02880010a060c0c17e8ef708ff01cc0aa847e87033cdc17e8f3284230e0438e87648013047c000837300161f9c15b8009042244341ae86f10eb63d542bd85b322061c0434245b38fca16cc39587528b671cd455242118012047c00586e10af216cc78b806500724eec451935d103a23f42ef878720ea053c18882fb0122426c826873f0ffe3ee41088fe48bbf440c38086048b67047c2bc8743001200041b9800b0cda198c32d866910a6440c3c685df1f1250ac4548887027616ca2efc5df2205214e00587e70fca0adc37680c48f9301cc025865b02aa4fb49988ff48bbf1c9c000850309fd0dae1a8820902c20b3499880f8801300041b9811f0a0604c400587e70fca196c33482b706d60d74378875b06a60cc400487c90ea62aac56085610af63cdc1898f3b23464eb42fe80671eb2177c56947c9823e0d74000837306a61f9c378875b0662002400586e30af63cdc189831505fa3cec7708f3323464eb4025872100ce3d641698f5b0f1f0f2c6d046e380020dcc281800b0dc500267a7906d029200221b5c001023e04c4383800b0f1a0dac35e89750f1e43fc3428f528f1f047c00083730a06002c3c7436b823e00041b9850300160dac3c7c5790dc71574747469d828e16ca1b5c11f00020dcc281800b21fe1a747a9857b181e3a3c44c8561276e50ac4458f8706d6412234ec70700020dcc005805106a251f4035413180161f9c3f282b70dda1cac284411f8d3a42c408f87792169047e3c790b70e0e0004098869d21621bb4853837300161f9c3f282b7018a1b8c2be89171e7e22b405a888b27ba40d402e806500de1c5c5138eff1f9a05547fa81e9023d1e3e09887430d3a42c437687e709161f9423c82b70e221b4c00f82d10f1e1dc41b3478f8d3a42c437682b70fca1f9c38886d3003e0b4c168810b206a04d400083730916196c4ba905d05f63bfc0aa8ff52662368a371c69d21621bb400090a706e6002c3f387e5056e03142be8f3f12ea417437186fb0e221c5c85b90350e6e51d2371c7e70fca14263c786d2818b3a3c56080c482631a7485886ed0002429c0058f730a1222a444386e3026241744ba8f3e8a131f9c3f2888b0a1240d485b93d70f1f1cd455546e392261e3c3b690b68d3b00041b9800b0e021a747b9942b115a240c371905d06a6181485a41318afa04c42d943538fce1bc41a9875a8dc7002c189831521023bfc9d68aa10e511a76380800b0d3a4174189831505fa420477f903500e64eb40548aa1217a1ca447d93b72772181c856469d8e021c9c0008503001613fc77f8065289622b448194790e5113fe025807302b611fe2ae80a4881f43d41ae847e84130d440b08208837b06a407c412588f2196c1f5823b142206f40b08268821300fca3740678af215ec7db835d1e4d000627f87850a06002c3f280010ac6019c8588f0f00ca049437a85071f7a3ecc3d881090452176c1f68243100a424c88482ff10c24112092c78500ce42c40008f0f09fe002c88285d91062226444f93b7270222849f991091fba218482282ff0fa6424a033c701000213fc00580671dfe0c0c18a903520ba1ddc3c190b7216a237c47d93b71142217485e88611f99019e03387010f0a13fc28180010ac61f94092840f0c071bd4283845387da3ef43d8440f8f0a13fc00085030ac61c0403381250db6002c20786f10f06468c2298f1b1dce05ec4164453862a0d6483c440f89fe1e1400085030ac61c04033812509a2002c3c5840f1e360c5483c440f8bb20d643e987451e3d0886789831520e104967af8efb0f062004092835921390496005866d0cb61bd428389751f7a3e7c2d281251e75019e380878509fe140c0008563001619b432d843d062e0c041898f5f1dfe3bcc404878300ce1bd428389751f7a3b9c2d28ee1024b176c2bf8e9080cf3bfc21e8f1b0bb21fdc77588610fbd000627f87850016012c00086f50a0e4eb403382d10796088409286db081e3e7c18083131f323e743c18aa706a23edc7dc8f2711be00fc301412580161e1427f804b0002141c37a93ad00ce0f2c110870105a2420448e830106261d0c81a905d027a2a9c2d890b711be23ec9db885d0a12) (ReplayFast.packedGroup 6 0x1e006800b000e3c3c77f86fd00d63bdc09f8ee108a6303a09fc00d1dfe002c4ba86f51e360f9c78540d3872e0b12035c00d0eba1d0c03540af82aa02d49f680a1005e066c98e4007815e1bf400687370b520dcc0058427000e237c47d88ff1222221c0698f7329023cfc2be869c81a71d7c1b68375138240d2003c00b001a034c37a8427015e1bf409f800b001a001c1f386690cb617d42bc86d7009616a41b9848712124d74a498c0f112e0cc47ac8fbb059a08240b0812510b603e21f3c3e72865001e00685790dfa1b5c00590f9000e1394229d35d027d001e2bc84cf0dfa1b5c39b800b11be23f49ae874d000e489a213c75d0e8608862d4878c81a702bc025800d0eba1d0c2d482d101a6012c16883310dae003400582211e7e15f41f5c8df1f62524a110c04b05a20cc437e86d7001a002c2bc9493121204fe47e8604815f012c00687370e86002c85886e10af202bc836813f05a225d4198847f1e9d04fe37a9105001a42c42bc85a906e6196c334811fa1e217d42ec86a51d5902be3ae800d00d716a4008c3990f190036000806b027e1d0c0068011023e43240578f0e823f527c781855b170a1dbc09e822121a10046006806b0002004486487dd023d0d6637d87110e261c5c86890d720721cdc3c882b10ff5047e00090850f120c448304109a10a1c5c17f903880230fac006949f20da02247af82fb08a64112006c06b0002003400890a3216e02bc3bb8eff062a4172008c00d00d60424008406d80ea01b2008c7270002004408f90d1210a0c4c1ac411f815e3c5c3bb8f5e802300440578f170eee3bdc229811e802304fc36b800100163c0c008935d11fa1ca437f942d0a0a435a084c00d00d60004084877321a10d663bb90608213003403581090afe146c88b8427209a1c0c1ac4427a98a109c88d86ff06b30d6487b451b8eee114c27fc3151ec50426006806b02121ddc18b909a82130224028400d80d61c9c00684ff02120fac7af4509a102423c84e88970a0e3e7a1f5c78b00d504261f584ff0dfa04fc36b800b0a1223f49ae851b0afe114c2ef8eff1e3604244168ee10b663b9a2efc57f26ba04fc36b800b060640d48288109105a3ccc7cc85b386a250522bfc7e50c05146e77b84531ec5142609f86d70f450fae27f86fd027e1b5c000800b21464184781850902f6002c0848f4306a2418ca0f90d307d620b47d34509862e421227fc001015e1e2c83043e7a6ba2c62110c04b0eba002c245848107ce201c81c8f77072e0dd46ec40af8016198c24080ae801b01ac09f8743001a088402580790aa244dc0ae813d2952146c168422184420c5477f44538cc619a4419422180d6003409f86d70e86002c4878221062a3b848318f1b099e1bf40058f0b0bb21d1478f82fd12563bca110c39900a31c9c7af40118002428c005865b0cd24eb4869882d1f4e17d431f400d800204fc00586d72146243c7a18051099e1cdc24586630902196c334831305fa0c5484290391e0614149d68dc700ee058c86b90d31fa2189486285f51eca1e4430585d9041a3b440068aeb0f6a004209fc001001604fc85190cd0de21e0c830877b21920884781804b05a60f2c1899085275a0fac86980091f4d0d5e17e903884431dec8648783037b0c54830413f856e1364a4f813f216243fc37887830f3641b482282fb1e1e012c03c8551226e5284169413f89b21f9c3f282b7027e1c6c36986f10eee06f4a208950827f04fc3c190b5221a1bf43c182211e2600e400587e70fca0adc400830320921c8ca6285ef13ba10042138fe12222005487a860b11ad0a4639185ef0f9908862a88167226d04fe15b813f0f361bc4a2081bd8aa2088209fc00b0cc6120408f902d060602bc404411f8016198c24082fd062a3bcc057c551052244da035c001056e0dcc860949f21be01ac87186f106a61e6c09f406b80d6429c00090c1293e437c36d800b015e422408f90e711be23f49ae81091e8e0d44096c31320c9047e057908900024304a4f811f21bd02be00090c1293e437c05790eb214e1b6c005812d207a53144218401084e3f5487687910dfe1ca447d89210f76182c86d412d8002430403590a7293e437c36d800b025a23f49ae81091e8e0d4417e9064825b1c0c39440af80024304a4f90df0fca0adc37a85070f36114c81e8301211101ae00090c1293e437c1b9800b00d63d1c06390e3214e1b6c084935d11fa02bc84488df21ce047e1898317060241947838aa72079031e3f39386815f429c36d810926ba23f43e990ed0dfe1ca2035d0a700160144a0f82d107961bd4875806b07d63eac06387910fa643b2035c0012182527c86f83730379002636d882d018e4d7435991808003002c0008373023e002403590df0e021b6c1ab90eb025a02bc27f8f47283e06f41f58fab02f652420dec05105a2507c23c848721123f5c18b83131e0e41941048161037913fe0008373023e002403590df06ae43ac09690e30e02002c36d817b021104b6005835d0de20d4c832831506260bf47839089207a012c28291a3291643b43c78faa815f0cc408f8001001201ac86f86db0016438c05790e70e6e04b47a3857f08ff35e4084412d800201ac05780d386a21e32057c0090002047c03590df0db61c0400580af1e8e0d44832831506260bf47839089207a141438e90ed0bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d9c5da8baf05b21ee482a414f904e4c7413f41499b860e8c5c1413f8902121c21d9069205a41f440a8fc6824b1d0c05780c50441047e04a81a5065d034e000882900b2135c2438669056e034a07cc0010dca153489b80eb04f1034e0398155016a4f9c0509393021a2e740c140c580021b943a1848b08f202bc1b3806b286e1bec414800b293e1c4438b80c50ab21ad441780eb015606c41b740c59e063bdc78b8ef30e6e0dc4a3d888a815f01ac2d480010dee002c3f387e5056e0b542eb81cd015e1564770857d018902be00085a9039a0cbc2eb82d51052135c245866d0cb619a415b80af01a615940ad8095017e0692069c0af000220a42eb85a9039a0cbc0db82d5286e11e43318481090e00342b2912b273a1f0c3e08ff5230601cc13d81c6818f4e7441440af800216a40e6832f10521bdc26b87e70cda1234331865b056e02ba035c7430b520004a1b88290dee135c3f3866d091a198c32d82b7011201ac16a81cd0e5a0cbc2b280af801a1e549ce406b8b520004a1b806b293e1c6c3c6406b800250dc39580010dca122c23c8367011216a4a1b8829001615943c682790e3a1c6407580070cc619a430d80890b521594878906d219244240a78607173d019e8d19476801b000437b80590cb619a47714009a34617e2003c089091612342408f5f062a0f82000c00d0b52001c0448001293e00242b394408013001c000949f001213fc35b401f85f64112004c0090002527c0038089001a16a41b9800b003e42c482280390dc215e415893bb11320bfc849857f220a1dd4881806b0e12019a035cf83208a122c24080d32205019e85886e1099e16a403f806722061cdc3fd879122121c7ca4b4067870650ea00fc007003e0c0c81a401f801a0024003800b27564d7447e83030c0a1bf43ba904c8013001c0448001293e00342d485670002527c003800d0b520dcc004835321fe0c0ca20904880130024000949f000e0adc836907106061bc43cd902c80130004a4f84d9000e00342d483730fca0adc18a82fb21fe411406387230ea50006003800d0b520dcc00080092192007c86683530379007e00090a300124324006800700161f9c9d5935d062a0c0c47e90612072084446f90d08013001c00090a30072022400685a906e6002c3f387e5056e1bb43bc90cd0dc215e49dd889d12160024198949321a21c44369855f1549002600090a3001a1de48668579000e00e400586e12776226437684cf0fce1f9415b8bfb0326007c369871706b240e486982ff07da4212003c00d0b520dcc000800b0fce1f9415b80070dda527c8518779219a15e40624007801a0004005800721463c0c8648009219a019c7a1803f028e16e435290c480cf019c025800d0b520dcc32d836a80cf0004864906106ae0004864906100ce0c4c8424067801a00048518009219a002c2bf850521a6435c37f83e72189002600090a30db600342d4837300160d741a980c71e864184198803f0af6303c44e935d104623f46d28f7706ae042c86886fd0e51001e00685a906e60adc003806b00123c4c37883530f3652ca020c2fd1de5002600685a900f202bc092910d0e36002483882fd20920c4c84b842711ca4d8a004c0af023e049409f8f53056e1f943f384d9221a1c6c36986f522221b6c03c804b001a16a41b9800b20120584104835120920b3407c8041079606a40048066827f02bc08f81250db60034607935d11fa01e400587290e060974824412589b200342d483730fce1f9415b86f106a61e6c369871b0589047e26c87e70fca0adc85a90b70de21c6c36940af801a16a41b982b7015e42d437883530f360b22057c6fd001a002c36d872911fa4d7460780af0cda198c32d8669081d02be00586fd001a1b6c39488fd26ba303c47f888700f2012c26c85a906e60adc057835d0de20d4c3cd8380815f11e432d8f53015e202c7c3406b800e136400685a906e6002c3f3848b0fca120432d8669056e43fc8588f0f06ba1bc41a98f4f0f361b4c836857b208a1c6c0a49103071e0dc46eb8b650a1e027c17c90f11bc23044849862b0afe17d46ef400789b200342d483730fce1f9432d8669056e001c03581252162440c2bc871b0da61bd408f9104824b04fc85b82b70fca1f9c26c871b0da61bd485d86d70016196c33490ad0bea114c81a87030e5224049c082fd20ba25cc006800b024a3e8c35285dd044e190a229c2b70fca1f9c26c871b0da61bd485690bb0dae01e400594c5154e1004229884301523f3485e86ff0f22182c2db4453a0ba0c4c840413f827e01e412ec2b70f361bd4a62872326ce0974213c6630cd2210c4d7413f801a15e436b84d90b520dcc00587e70fca196c33482b7027e0b1438d86d30dea109c8169051208217d4a1985d907ce2274358890b0e9e0e9c73444278e060bf483c906907cf114ca1942c5a09a0bf483a413f801a15e4005877521ee04fc87b800d0b520dcc3528ba70276051c7c594811ea904fe09481611eaa00fc35285b880831c0c18082b70fca1f9c26c871b0da61bd4006800b008205ec9d940418016010401f817b001613942ea813f0bb23d647dd850902c2284209fd08f024a3eba035c00709b2003400587e70fca0adc7878f171dfe1c6c36986f51e3601ac30288fd26ba50cc785406b9e1e1c0c37f8ef31e3e021480480a91ebd) (q (ReplayFast.packedGroup 6 0x242838fab04560014873871b0e3a1c648609449100a43b2002c007001a0054844812d000e003486d8015211200242838fab0456000441483cb0016175c01b8f4721c6237c47e883704b20012004c00d000e005484490db000250dc41483cb001643ac36c801f21ce00cc46f83130012438a019c007001a0004a1b8829079643ac36c8015211223f448d87a50f2243b4390830120790056003800d21b6000441483cb286e1bdc372800b0cb619a41f691a321d617e47d5832f0bba073400a90df0db20aac00fc71b0e3a1c648609449003e43b200ac00110520fb437b91a30cb619a42fc882f0e5e50da006c015000220a400685930f5e0cba00ac033002a01040008829001a0fb437283310dee135c00587e70fca1ebc197857110020c5c18086d71de64f5c1f58f1680b302c44144033800220a4372865b0cd200ca00ac00110521b9432d8669002a00ce2ab84f1027a1064055401580820004414800d07da50dc37b82b7002a00cca4f879b00d500ce781810921910056020801500020034283943700160164417832f0aaa16547d98f0f1e9e08ac03280c3208a1c8488488a1115e207401940c385fe3c3a02cc00110521ebc0064041802a0004414800d07da141ca1b800b1f3e016477d80410452424ca4f87130e2e1554084909f28a220bc2ea880480b300540008829001a0fb4a1b86fb0dca0164005855709e204f40559137014a20bc106908500ea175480a8fca80830004414800d07da0104842854901631ebc4174041801a141c000882907da3e7c77d801504521bdc26b800b0fce1f940328041213e228440288ad0baa240c19783030b2640c440093d711be426a020c00d000220a41f68041286d00560008829001a1ebc0008829001a0fb4847882f0aae1554785831721e1003600088290dca003437b91a30cb619a42fc882f065e16f4078845b038500360009437001a20bc2ab8555002a424c78780b118fd0056000800d105e15542ab9437002a3bec1808ef301631c843ef4015800200344178555286e0c5c02087de801b0004a1b88290796002c2ea800d0aae15542a480151df6424c847909d210a1b64032801f0082427a057c85d1f950056000800d0aaa155ca1b80150e4202c418b80ae81630004a1b872100d731fc7874015800200342aa80c6801b00044148479090e0fe40d894370dee1b9424580c301620d9c3608015001a01ac9ce80010dca030c24584790dee02c41b386c1062e0004a1b8721015f0c04779406b88f2121c1fc81b10d82003477d939d00831c841819030802b00044148479090e0fe40d886e50186122c37b80b106ce1b042ea94370df6002ca4f87110e261c5c00a8efb210a425c847909b213e40c4268873711420ac4453909d0dbe1e44a354015890e120438987170866005433186690c363bcc78f8f031e16101c3038e44802b1c5c389810905fe0194820905504662012006d0931e1e343c9ce4009806e4192003c00d00d60004a1b8007002a1c840048037008100560038015001a1c9c0638000801341241809096800f005400380010dee196c33493ad0011019e22b939c802b000437b80150dca20bc00687270b520cbc0e687e709ae1f949eb8db080a3418483e860720d100562d48001065e0734417800d0e4e1b946d885a900020cbc0e6800d2956000437b80070c4650dc38c85a9065e0734006806b0df61b940058015275a01060209059060240b2020c2fd062640c200ac0150eb2444200ac6d90e521d6447d90cd209200549db807128bd007e3c8945f27d21e92006c00700d6000437b86e50cb619a4006855921fe007c9d691a30bf21d64197401f800e0004006855900d643fc01b906d0b5250dc41486f70dca135c3f387e521260be482293d70e420aac9ce832e801b001c00088290dca09e4417800d091611e400f81b110b202aa00fc479090e1ebc1fc400d800220bc13c80070dee19a49d68066800f01ac000801f0082001c006949f121a00dc87f400d800250dc86690c9006e1c5c83082fb2071001e0208001003e01ac00390cd006e06f2003c0510b52000400682b700021bdc3cd8727000e0106000801f00d61bdc15b8f131e0600dc0204051803e000437b82b7015e01447818041a93e0102028c0af003e0004028890d20c20c44842405180a202be00f806b00021bdc15b8037219a425ca4f879b28e643fa00fc06b000250dc00f80371e2602bc84b880105fe43fc38b9048815f00042d4800d839a0034197401f8a0616a4000943710521bdc32d8669003e1c5c2b2882f1ebe0fb4004401f80d60004a1b800b015e031400f907120da0d743888f3720ea0d247ae873f1f3a08a4834401f80160004a1b80af018a034c388801e81a701ac17d9045209241341ae83111e6640c41a4873f1f3208a482040c58916120477b8ef31e1e1c441c78f1706e21cb46ec4007800e20a2057c727000220a400394b280833bdc787879b008101ae057806b018a034c7878ef7008203140008743015e16a437b84d70fce1f949eb878c81a7031400086e50e86122c23c80af06ce50dc07c81250e3a034c864835720c1034e0009437024a1c6438e86e50e86122c23c80af06ce03e441484d70cb619a415b80d3027e03ac06c811f04f104fe240848b071a11e4331865b090e19a44ed861b029e10ec09f81510292) (ReplayFast.packedGroup 6 0xcc000901b05ea41121f3c7dd00220f9c83690df0cda196c87885350a860d5485884d71e1d0f9e26c86630cd21f4c1f3945d21b6013429782a728c6430226cc011291219b432d852b0a820f9ca2e90c509af013403c80a529a21e040b084d8884f3fec17b902c8833000436e86d92045102e00083031fe50f9ea4785450a8e436a0c3c6071d2500ce3ee8011030e00cc21e83e70b4e102a1f3c001091619b423c865b1d323a5c73187811af6367c25b85a31b3213347478291a61222420c3c00120da3fec0c39061061e3bdc2828050830f0a44019c033288200eea2b84e88067061c019944107ce00ec776804d297a0ecc20c403b8076437c787852d21911066336865b0b4605ac27e840f80ee1af49d343e78cda198c240865b0b4e0dfc03e85a3274e4e5c35e842509fa09dc00c81268067510401943159086109a0c3c2b90dde1e6c3c08033a0da4194295906080231f7432d866900660c54026801123fe061c1f3801f0fb217e21f3c00106e2000c207901a830f00cc18a804d07cd00460198315002210640c384d689b3168c23f4187809a198c240919301464c941cc818702aa0dac6cc44d78022479220cc7dd00660c5420c807706e30c241b840118fba00cc18a8011083201e403b82f109ad00463ee803300220c5226bd045207214ac81e4011802201341cc81870cda198c240865b090e19a415394d1014e02940c1919308fe168c072815526be00244f5839b13c911fe32d86692949004602686630cd20a9c00893630fa6187a229c6630cd21414213c61f0d51106602680010006406c1f3840f8a82404a1f3c66309020a9ca0943158fba000418a8309081d0c5680d83151ddd0dae00083e706d6407a1f3c33506663d4a0c3c001091611e41b086af058900ce3ee80010066406c0c383e7081f0c1c78743e789160e6423c800106c2406c1f3837185e241120c3c7dd006642c486f94a30fba00cc0c3800120360c1c78782f1208a007c7d98077057242c41cc848b0902196c33490f10bee176c6cd833307363d3c6ed8769081e0e4a019c37100660fb2207c007008e121c3348155016a48ac051403380020c2417e8ff3003e14147ca90270066404a1f6c31500020c2477743eb80020bf41848ff287cf001c02384870cd20ae400f8077297a0a9c0c19206830f1f740c390b106e300041849002830f196c336859d0fba00041b887d90df20fac1f6818707da000429b830920460f9c80943ed800e0004245839908f20d8c3f387e52036437c19a85791b2e28a4290878d29061b4a1f5c0070cb619b42ce800109160e6423c83630fce1f9437d86d307d6406c86f83350af228a21f5c2b90e06517481e857915450dc6000901f061243fa1b5c3371e5d014633486630c3641a402890650a523a4a19fc00709860c941df88891dca095423b905f005e3df484a42b5890611d41fa422985820cfa072c00701b603920dcc00701c2463a097c007025e00bc06b81b882cb2c7c0b24221800e1bc430c4209803650920b2ce7d1d0618ac6254151950a352c0b28ce281fb03f4141828f192903f663e829b1a09009e22a803c800f2b7c01380071515009e1b8815115b203f41b883eb06d62a2c364802715d248742cc87b314e6116499781e9022e4e9c21b40fd87d6252c45b820901fa0dc2104c37102a20fac1b582b5041208a4562822115621a9a1f5ca8b0546261215aca8b056a2b7a1f0c32507010e8e08b932e841308241b84383822e131c1a4c325075e0e4a110c5a904420d221c0c4c71e590dce34f80d2806f1b6c01b437195be26d41508a8a86df039c1b04351a0160d44182830905e24a821a8c35105e63f121b5c69515d10d66186908e858b122c16243578cfe171c0c6923086a7488491982fb22610d4694582f7257d0d2656085ab1555034e08b80d285ab480c93242c9822e3fa2110c4db09ae0882162c00106c508863468220856b0a6c4ec42b3916a23ba003c28f140d0016003800485631ecc059c4c503d202ca155c7af128509fe073816e841306ac104415189b213740a8425d85820e9c91941c7838e4bac8b1422989b6135c34685bf044303a42cf42118d1a03a4135420989ae13748d641cd8d1a49e20e3d15d0a6614fc97241bda48648bc17d913a834b12648fe417b893e4cfc41f41518d3e4b6a0a7c7b302971a5490e4149a7061a9a09fc30905e24aba09ec4c7263504e632a931c82674b3429392d082631c2c286412da5ee14c42a3853d25f10496291852f22d5047e9c788d8821314ec8b840fd89b2135c39a809f0ac503e63e5861a81a7131c99240c78a6a148c8b640c585660ad440140c387621cf2058cf8d278501ae39a80a48083011c5184037981e14dc0bd40338dfe14ec493401f80ee534200ac2391ea10036006814b02724492006d1c302664552005d0672729001e184800680130024005800d0a82485413791c8801b484c13791c6801714a42958cda8013002413791cd239614bc8e24009a43248442979216800f001418692ba800b4bb418292d680030004003800d002a422400285d5065e073483281310626437a002c00d000e005484490db000250dc37d88290796002c3318481090e19a400290df293e1c4c38b90c121da186c21994490fee201407e8fd504663eac10e8f06800b003400380152112436c00094370016))) (q (ReplayFast.packedGroup 6 0xd66003875286ab001c498434d800e23ca18ac00712490bae0039356835f001c0d742c9800e1d4210cc00726dd083e003920683bf001c3234187800e077a0b3c0072975057e00393e48283001c369402f800e00ba09ad37d0d8a15ba08ec3b3072102be0ae8806814701e408e407d88ae236201dc5c7006719fc918401f809a13ea008c007026a028c01d80330572007c39380110fce1f94331866902be10643ef872110c24f34369861d00fa1bbc38080af02823f2c84d909710ba511c46f40af8e021c9c000810b0eea1dcc3948f5f11f6003c9db830d015d057e15c86630cd21bcc3e5879b0c36057c03ec00100fa42120afc141030e427a0a0c30d1d26000430086070c12409ca4a8fbe826b007c00881348147007c00880a3026b00041ac9012814700ec019801f0022028c09a8141061a42020a0c6dd061a4214380830f1df61ca438088fd11f64d749db889710ba3e7ca008fca826b00047ff8663090204d47fd941323ca492c18b837f1dde20e499589ba826b00041898ffe81475104019403b8022007c0198135000200ec0518135a8825192051c52f0002510403ec30d200d00ee18690128067007c0088001007600cc7ff403b80020c341808ff280670c3417b9030803f007c3c3801f0076004403e87d70cb619a401986eb0bea022c8349079026a3bdc82e85d90a7a3862045c00101163bec1828eee8067000405182b9028200cc0458eee82830ae47ae40a3800e1f943f3872b0da5022e000830706223ffa03ec00108f2121c028403b803e00440008479090e00ec028c7d707ed00ee008801f00a201d43eb84790cb619a401d86eb009a1ad4a5385f9046a028c1f4941c8077001c23c87e500fa00043f3848b0cda196c3bc87850e621cac1b1859d01165004369803b263a00ac99a405180221f44028407d87961f5c03e804908f2196c33487d100a201d411a8179283a028c0df83e90d6a17d209ac00120b23fec1e9907880a3001c33486630c3e26242438481086a09dc00087e709161f943b687850e621cac5268f4b0da604d40158127001e00cc028906080fb000403e8fff20460f547ca408b9ae62874855814080fb4f241e983d71f3d00ee000836b1ff63cdc19c907080670c141789030803f004400f80012036424c182906c803f000480d80112126007c1858f0e803f00443318481003e00cc03e883926e21b04a20804d0076492a03ec001203601f48494033803e000480d8011212611e4243803307ea01249b8807d85e64112019c01f0002406c008909300660f447d9804926e2411400082f3203500ce00f8011006601dc3609441014e013401d8e1680673f748498481090e10c482284050432307a00fc011003e437c000901b212611e4240865b090e00cc11a83f51f664c7487883d10d4a386c65c835504b220f47a791091dda411421984071c0900ce008801f21be000480d90930cda11e433184810cb6121c7ee82770f0243fc03e80330092013402383f51f664c74858859d1e9e0f4412c8579196501f686f800120363e0c09d826f168605841da8f4f06723422019c15b100d007e0008479090e059c00f807900fa00cc7c283f480fb01e40b380012036424c1e892691f6500ce878816708f2196c334807d046a3ecc98e8033216217dc2ed8e2080fb49a4120401fa192059c000901b212611e432d84870cd243c400f823507ea3ecc98e83d1006642c42fb85230bb63862019cfb30002406c2458479009a13c423f90ff0b2a3d3c1b482590672324200fd0f12192000480d909308f2198c24084870cd23f7430e8241282618240248523297a42c421890450ad210141fb910507a6380a008c0010cc6196c33487dd0022007c80d80331e1e01f4864808b0d82059c17590f104763f7430e87d908b63ecc30491050bf20f5c2ee8e2a811743240198f0f0cc61204045807302ba057c8c990f123ca148c62c90b082bf0574055408ba0da43240198f0f0002406c3318481249643c429190b1069a0dc203ec0110f16007c3ee8001203641b4a208370806700cc3c5906c80d301942988ff080670004183901a803f007c1f5801f00220fb41cc866309020d34019845328a6504a019c07709161204034401f8022122c2408033062a40b403e8ef700ee007c034c42504720a9c9ef89bb059202aa00fc34d0cb619a43318077011619b400f937f1f3a121c0c1806901560f9c0af4069800e3f1c03b808b1e6e0ae4245866d02ba01a47b58a03005e09bc12c820f01322f0a1a6c007003e01dc15c848b0cda12042438669009a31646e38069069901f6187807c862b0bdc03e415f8cc6120411c94128067004403e82f700221f4c3ee80330cc619a40af9041081651a418a90c482bf198c334852f0a76151c0af840b062a3c0a205c0770d82059c11c8c5907cf114ca29415fa07240d42058ef28067198c240924b282600cc0af82eb07ce3bca03ec0011ff6404c26b803300f9135e000852f0a76151c80390031dde102e03c804d27a901f633184812496504c0af82eb08163bba019c6630902492ca09807d06fe2b52008c0110066135c1f3c00106060c3c7f940118022135c01980011de60bdc777401189ae0f9c00880330cc6120492586630902504c00082eb02b6109a26bc3e700221f74331848120da135c787924b2826056c17544d78fba) (q (ReplayFast.packedGroup 6 0xac3c5816b024e0adc3c382b90dee13a41da8a3d0732007401686b7165213344478891128224d42fa92e3265616cc11f81cd03d61ec440f861915da1d4c55b45f595b60a844d845b38f0e0ae415b8b290d8e0ecc012802b0f1605ac0938fc1076a1b2c361801d005a4b8c11b827708e20fa43d88501103e1a949be80030b66031c19c8a2489d31b1c1da87430f1613a478087b10f920a3c14d82a113aa17d40ad878914261d2c4fe47898caa09a42548265056e1a7c287800f046a1e922fac6c7076a1d0c3c58f010f621e1c15c82b716521a9400183390b6513a632a865f0d8e0ed451e87870f160ecc1cc86cf0d961b0c15c80250da20adc0b086f70b4603a43c4869f0d6e4d9c3d88795099a2ca42b2889109d224d406385f50c32189c55645a38b4627523e4c6c7076a28b23d8cafd0f6228da3dac79b25de0a1c4de47b18e962b222cbc6c70766165a3d3c4a907d10dd615c82b700061e9c19c917f233e0dd48cb47a7a61a4ab41ba91ce8f4b0b044d144eb89d6098a3d1d2ef13351e6e4f992ef15291e5615c82b70fb21f5c7e0479395fa0a3c509478f93d60a3c527478981821b1c1da83b307321e2451e86c90522284c4fe87770e9616e2148c4b5051e1334564829115f91e265218a2115322a0418f84a30e96505c92947838946494c3a591908eef27f492989e48ebf111422889a48eab093c25593428d8f260456d82a3150d1aa633c91a5107d19ae54a84b70d8e19ac35985df0d52131c2d78a79263613347ed8af68ea716643138a748ea324e449f8875112a491a2efc4a9035216749314353932225bc24c86b3098e264c33584b70d524c6c4b6898b088a23d2183c2b9056e0d4c18385de8e9b1a2c10c9322885b53149d2442b885a10ac24745698a9615a209cc13904ed1d161e2926c8e7f1efc1e384348e7b1d2c66e473b87624d02287c27504e6195428747398036005c103421382ee102410981da8e5f012c9b8472d84a6083c23b471990521682002c00500051c4e2df93f487df115c1f747118a3a46ea183c399060d140e3138502813b000404e41258a62049236bc4432171022e0458f5c8bff00042ff45a7876a1b5a2c8c4590b4d01b6024806c8a931a7c2a444dd803613721afc47d06bd13c62c884f08ddb1bb484346ff80023fea1e7c49b079d0fb646083ec87df130c1f746fba66624ba272c4a909c90f5622b83d48df3258488e46f7887a493a1afc48b06bd1bd61e387968dc717342fb46e1864a267a360c3c503c6502207ac6d30d820e6407a84ab0dba1b84162c6c712de255c14d898e81eb0e6415d82b706c203d407382c51486259c1518a4e8cd719ac4b793f915290b161cc82bb056e0d8407a80e727121d0c018801d005a1acc26382c5268503d69c4875905760adc1b0801d005603d436e86e18c46175a36ec9cb14860a6c52746d781d63c72369c3a1150d0dbe255836e8d830e6451086c10742258c50c86230d9327941478a368b470a6c56d42258b4608944d3430785720adc1a982f1060e44fa1eec43f07760f72363d19902520a8c98845b385720adc8908fb5000516be2d785b314ad1b061d683a914411ade25b84b314a51ace35989f312ba0a8c50646b38d660a3c146896e8d672a54145898e8c3f08e430f46b188b2420a354c2b9057a11641f9469d876a05ba342ca67054625a2336c9cd0536299a2d1c2250b46265a31fc4b1096618fc3118a408cd719ac14e82a1131d07761dd81dc8cd7254c15189bc8cd319e479c464786ea490231fc4b5096227ba311c2b90576131c302461b8926125450e461995f22b1c9298a348c1b19e49874427863e4efa1f5c84b0cf90dc615c82b706e2109c836437185720adc1f583712035182e00e80251e42029a116c5eb225d06f60de822d252e0bd48ac4605822e0e32301d36924510bf615c82b724864a0c17e922e8bfb1f442194333a4a24b04199919c8bf30ae415b83510ef2494495182f1258117ae17f921e8bbf453417a928a8bbb4a4417b92d68baf27143fc89de845b0c1c178914a844b08941508295139d08964ef82931529088e1118227045e08c48934223844645841129128844708b411191f08b7324ec49f8869112a414c23284cc8b6f071485045b3888a29520fec2b9057a13140fe87c5087516be220844b14d9169e0f894c28b470a6c4de459d803a00ac079885701ed165e1ba8a4a818f04b48e980c706d704948b242c58002122c16283610ed20daa155c2ab04f23c922cac3bf244915fe1df845507f115f6263811704e515e61ce93bc8aab480444245498ba207d430f44dd8052008c26e4221864a0e349a0822106c114fe22d824086b71ffc421855c869710944dd409d86960d6c2474097813a025c01745278a5616bc9e7944a8a4302d402780068a374c94287c47104d10d563628457077e1b1c35e83548a1b1b941e085a08a1301fc28b45078f2617ac3d845058b4219bc00145038b8e1a4c30844ff83c607b407244f18e7602e42b74007800e25ea274c00726b11396003929489bb001c9b044db800e27a226cc0071641135e0039208890f001c5ce447f800e4c82229c0071a81106600387a68817001c7fe410d800e0432202c00721dd0fbe003900487db001c39c43e7800e315a1afc00706bd0f560038f3086ff001c335436b800e0fba1b4c0070b2d) (ReplayFast.packedGroup 6 0xf9e26a84d107cd148626784d30d0647ac92944ff821e01440e644e581ea009427b85f689af133c26a883f090f1e849e34421a84218743e083fe87cf0f9c210447f813e07aca1087d30489114e27a857288930efc3db4433a4a61d2c49d88b50b0d10663cc87ef0e862562205c09f047d10164f18acf090a26521f7d1150ca50fb634f91b2827f04fc30143e789a6135444143d58e6a16ec2b343d38372314405f43a9833606e21bfc2f3060a4a421bac2ad04ed0dc62c9933286d31ce4153435982c20cac05f42f586b2458417a924c86b30bcc17f913486ab48a4185929e86a712ac134434d822e0e4219fc8db1251007600e874c862b00743964307803a148204bc01d012d0bf600e84fe85db00741aa42eb803a0cfa0dcc01d037104be00e812e81cb00740724007803a001a164c01d09c90b1600e84d6857b007424342bb803a11fa15cc01d08a50ade00e8418855b0074205410d803a0432148c01d080908b600e83ee844b00741f64219803a0f9a107c01d07a907f600e837e83bf00741b441bd803a0d620d7c01d0699061e00e83148283007417540f5803a06ba045c01d0591014600e821880870074107402f803a077a016c01d030d00ae00e8140804b00bc00ec2b7004a007415c802b00a2010c07a802d01420d4a016c02d0fba010a016c05100561b3c36586c305761b4415b802d044a0dbc51d8a2105422682016c331056e03d415c802b1f42014430581bd004a0074053808b0d9e1b2c361802d044a0dd40fe876511ca1e343ad868d01d213b447c41bd8056014435b40f580a200ac07a86c705fa0ea435b896e8117010c028802b0572007401282b70fba022c0de80a11f4218641d485f4837b014401581bd0d6e0bf20dec0430fba00ac15c82b71f420144305808b00861f7422e802b0d9e1b2c361822506ea12a41f486232819022e02880430fba00ac15c801d0576009415b833101ea3e84050836f0449010e01582b9056e0d443b6808b00a200ac15c82bb057a06f41c7843305fa112402141bd80a206f417e8043089213141ba404380560ae415b83510fae022c028801d004a0c1c95e923325164b1c05385590aa64f8428f92b70b2e010c038945528bd06f602884c706e9022e01582b9056e01ae3e8835080a32a1c028806b011612a44ea829108e200ac15c82b706a20af43e8843305363c32035c06b00a211c454386c700560ae415b829106a21b2c15d82bd060e4a2c04f87850eda4aec1c787d1257a10cc0de85350a524adc05192b8837b291c16c8a7080d72a1c363802b05720adc1488351003a009403587d701160c1c919928b258a2f9458b80a50b2e4adc28f92bd00e217640218899276e517c3e892c681170144238802b05720adc1488351057a0dc2035c051094e0b12028c02b05720adc14883510fae2a1c2ce8051003a0094342806b0115014601582b9056e0a441a882bd00a20adc15d802b05720a441a8877906c61db43c28a870d8e1b3c36586c3055a1b443e887d70e6a06f422585f925764b1491992c325164b1c36f82c10e121cdc3c8894f144a28ec3fd85ab120e524a0dec02b05720adc14883510e6a2a1c3c286c714ce296c336826707d2299452e86330b564b52045c02b05720adc1768307011606f49a185af07a6130c17e822c8b3b00ac15c82b705220d4415e805086e317f42d7429188b60a4217ec6c70da6290a162c5df05890a4621e802b052203d4363833107520e6c52b85f514860b043118a9d13e61f743ec845905fa29b454c87a107762a3488c8a911dd2175a148c7dd0522295c3ec837100560ae415b8fa10b6608e42ce83d70fa6116490f91f7248a1044536459d80560ae415b9243252e0bdc96f437180560ae415b823b06a50a4601582b9056e0a441a9c7dd1f410a462d1823b04721f74015837108b21f4c21e802505221acc34284930c36187c2ce84711ed20d4c151866b1601187e11d843d005612ac3aa931d271212bc32b86550ce61d0c266861f111e22444a089350fde29ec581859915f1186e131826508e2195413b429180561b3c36586c305760adc31f81cd06de1d6c30d84cd112224d414886230eca1e340b1815d0a1d0a463c986c905221dda363c3a701e91ade31183748c3300ac15c82b7146e03d44d08fa10e6a2894047863922a917d64b783a712c516ce01582b9056e47748f682f723dd11263af844914d9165e01582b9056e48dc94782f32571112622489a689d31f6c92143758b661e6a0adc5bd02e500ae36383b5145a1e04015815b05720adc91682c10d8e0ecc1cc8a871496298424a84b30f0e4acc18684cd112224d457184a524a627543d38abc82b700ac0ad86c701fe0ecc36786cb0eca13a42cb82f70f0e4c4a0adc02b02b61e1c1ba415b80561b1c15b815b236e0bdc3c391d489d30ae415b922d236e165c943437585720adc980837525660bd48bc4375861e0bdc8a4402b950e00ac36385a301d21f24571874b157900ae274878b0eea00ac2d183750be916ce3d187b514190dd6363815b0e860ed41d986c3003a027c97194a70b421ec414785b313ca1e3c4fc83748b674c9413a8471046a098a015c4e90d8e0ed451e87870f160ecc1cc82b9004a0adc01586f702d603fc09385b313aa089436e829b265612cc9de8a3714f2223c18f82d924e116ce36383b3004a)))) (q (q (ReplayFast.packedGroup 6 0x17e415189b301be03bc086846704ce06ac53f84711eda40822fcc5f512aa25dc276826719164b8c825897108e2037c32f85cd051e00947bc895e8a0f03a42fc8507051e2a3c97189a88bf30fa423880e90b2626e44d684ff0b7a416c9d84593839a03a434685928a0f141c971899c8b27322c0cd85928beb263431389868a0f282c3138a0888cf2a4c3138a8e87cf0f9c34a86790fc21354269846704ce3ba423884910f324c6c28387ec88cf0f9c34a825b15a2119c0f5931b264e135c23884af098e16742fa807f024202d4134865728421ecc3f98945126a17e22fac6950c421ecc3f98945126a20fc4b582a314b1148605a823f0332011c01244678c66119c29081050bfa27ec93180c1118206a433c85f508b6037404b82468a0f141c49945218d2a19e43f08521126617e641f8a628a4313542698507910a092c502446b8352041493181b903de024c11f44678c66479404f846703520414931823f03de06e2233c6950cf21f8426a84d308c22214499883f14b20a3c4f64461899e13542338461049611ac4f689f5107e1e84499893910f621d446385e7030a091c11f843d08b207140bd83db13e20bc420944d78bf24c9c0d3819b0c7d0f9e12d89b30c7218d41f38ad087db18d456843e785120f9c05e82a114fd02f634f89610b921a2c12780bd26464c742fb82650f5611c423c84f50a0e09dc05c8140817b1a7c2e481a3036a10cc05e8141004a14441f644338d3e1724345824f04ea4c9428d814109021c121f3c2a113e90ace3a5852084b70f9c4eb8ae715ba2b9456b843304b626cc34a85fd0c064c6c23882670c1e19e426784d3151e135c52c92631182030430582b31505183e98d847104ce0a8c4c384d70b3a25aa305c9710b5a2a0a301c60312bd16ce25591b084b7096c4d981cd0cf21a543f184d509a617e42d9824b051e2214499860b092212ac3f78a230e962a0a305c5f90b6619e426984d50d2a1f8c125888511620a3c0e682630182039c30c45b3839a19e42d982630182039c2fa45b3839a12a42d989ed09ae28222fcc1eb26364c9c30d847b08e2044c98e92990371096e34a87e3030a184402b85f90c1e135c12d824b136606a40cd860b13d917e634581a3035617e2308c1850c22183c34588bb034606d42fcc9a9051e267434f863f04ea17e428d4611899e42a412d460f951e26e414781a703362824305c63f264d10ce1448ad70c1e135c150829f13ea29644b8869f095215cc1f48a83086609a413186590366182a219c6790182039c2198a228c1f183c1508a8e8c1f1f8c33c8289041a2b5c34a84d509a60a8414f896113ea25c452c934d06e6497424f8a6f148a288c25e844307760c7c35c845d2115182e31f850f264a050423e80be84b71354269867f04b6133c26a867f0bc517e606b81408b671a2c33c925d04ca03042fa427f876a09fa2cec1eb035214fa2c3d253073a44b22b9c5d103ea0684a7043e793ae16cc2fc857307ce4dcc13392e308e611c407080d709a2161c2ce8acd0cee2bfa2cec6790d062b2a2c3c0c1099e1354269859d15fe2b2c5078a390fc2092c34d874b110a22c42c3459d8182135426986930b3a092c30587e1051e2214458861883db078c0f681b88b3b187c50a44d1964618fc1f7c10d04e50f9e2b985f90b3a0f9c33986450c923abc99883ef15fd0f9e26784d509a218440c281a703360f9c50a8aff15e6194c2f18a7d11862c1446587b90c1d0f9e308819b034e061426784d50fc20f9c2f188c31196187c0d4862309ae29a2311c1a90336069c0c284d10a060714311850f8c7e143a1f3caf11412194c53b8af50f720f9a308c4d509a219ac5788af314122b0c349861f04c6186c25581c51466184446892528cd719ac57f8acb141e1a143368a968d0b133c26a926304c629a425587a1147217849e288188cdb133c26980c101c2035c073810d147215f43a58a510b0e21ac95a466b95ca1a4c26a84d10c3e498c13184ab0cd6233430881c50c36135c4f6466b899e135446289350bc21e8452f9253143d187e06080e7157e28bc219c4cf09a610ca2fac4cf09a6279c21989fe8b3b15cc2fc85f50b3a182a2facaff0b3b1a6c12584cf09aa134c3f085f52662498c28e8673018222144588619051e28e42ce8aca8c33133c2698a230b3a2a0a2fac69b049617d41f7caf107de29a22fcc5730d1a17e424280e9266209a40e68c8b08e611c40cd859315ba061430c86230c3d164e13484710c7e09cc28d81e70b26043231fc1130c7d194e99785a30c7f043c012462389aa282401989ec8c3f1a4c0c284cf09aa134457986750bc62c1446187e307ce232c3d987b90c2229f40e284590869186634985f50c170a3c54d45f584960a3c2fa45f98ae62b742fc85fd851a0a3c4b845f98bf22b742fe85df0c070a8c4fa45df8356177a2fec1ab12be177e1338c8b0bbd17e65688ae51182135c53145f5951e0fbc52c45dfa5c611cc06f8b23021a0094238819904e5175e263821904e5135e33f84d687df1f8426784d509a619fc3d083ee8b672b7454482a3130515ce2b989b28b5f168c262868b04e64c940f9866103720f4c2cb45a382264c621f3c69309aa134430783e7101a119c93d45738ae62b72159c6a70566160a2cec74b0b0d165e02888e68b2719841e944ff822613fa2b9c2a11511) (q (ReplayFast.packedGroup 6 0x165c23880e1028209da2c3c6dd269a161c34ecc37087e30922c3c0f9186e30946338bff0f420eec25580e724ae46122bcc01d0a370a8414d8bd0826b12542bc40f98932161a05ec0430d3900763fd87f70d66311400e934d0dba200200ec69f049e172434580bd002219c4219810f022604d407c801c88671a2c34f843301c2146a400ce771ce238dc0ee8e088c6b39dc7388e090c6a1aa23fed3971f811b7634f85730dba038406b863f028209d236ec69f0ae606cc28781410c7e1b723fdcc450ff30a2469a47f7988a128614a8ccc87d7128412483bb07d506ce25481b304c51fc673b8e67073e362a359d3fd0d651f363e682a1171e2e645cd936516a91f3658d8b1d16164d9458847c997421d2c5ad46dda64a11f436e851a8f8f49dc3c78d708ea71d4c17c47bd8096012415a8f4c8f6f1ac47a245dd8bba000a3dac04d0a01177695585dc8f371954a2647558906060c0af432f865e326a2e7c04d009217da17bc5cf05ed1d160fb874485ef1f1c37a413f827e48ec94982f725b10c46848836685f31d549b5831105f10d5632b865528b10bd63cd82f506a91ec602693c08f4b094c41d47a38cf219dc63142f985f2450a3cdc2f522890d861b386f106c11e5617181ff29851e4e01285cd017d191619386448f1f127c24e8cd28f13151c29d91668ef31dfc98b81bc8df71574026856489f313e437986fa8e4b1de439587248207116408147878d5239da3bbc82f06c910860f5869f0841158e27a85628ebf112c2228b6e8eab457c94e82fb25751d4e3c587851f251d361b3836500aa057a3a0c1ff03ee009239bcd2d28821642224c45708911c7e38f88ba8e5b195c41247258e8200aa38fd1e71dd11c162b580508adb1f2c3e983f887cb00041f244538ada114a37bc4b7097e4ac2370c15f017d1b7e36f8c3f087e30ba36fc447089a381a36ec659017d1b4e392802a8da3173c3cb46cf81ba1ae2013c1f1004d1ae60f786b88b9b03742e6461d83de187403c823e8d9716b475441f58d3e131c992827703ea0862364c5ad1ccd1b1e33a86771a8d1b0e3d08d468d7716ac9d746b983ca00922afc5110abd1a160f2819b0481025e012809724f90226044868517221ade1478b428d0b0a3415180891a69054e1468d3481131a7c34284ab0112131c192932504ee04640a080ed04c601541d883608113054c04486b397221a8e1508b128c8b037405f865906a5077622181dc82a74ff4044c6850566022434d87b30c1e4c9c9a6859d263612bc23e8b9102a6037409087d32225054e2558153073247420a9c15317162db45dc8b7d22822f020a9c6950fe6253444a8b7509264a12044c68505461a6c3d9860f264e4d34933859d01fe4c6c257847d03d60acc98f84ab0d3e1f4c3e58f2b048a444c322819b0112009405a83530cae0a446bd861d06ce20a42a8839902a63a346ea8e411d02384c16c87a108824a920a9c6951c121fcc73389490b5a20d40a98f09088238da34dc60f264e07ac3108549284201fc32b8025016a0d4a342d4b10cdb0a64335c2a31999192614d8b908c8b09141208049100d13c627890d88c47008c00b81be82ff05fc1c645cd81da0092267c5cd099d00f622b803c8c3f131c19284ab0c1e04e42eb8219021a3e5c992413983c2066c09c437d86fa251a30dc3bb20f5186633f86831d5518462eb865f03364032305c60b1d81134e25b84d28c17182c739460f895646aa305c2a3175d180e9a4883e8bf3060c012425b84b61aea2fac25b0ff5179e12d87fc8b0719fc3d087f08a0f157427bc71f11c90f3e49a87e121fa1fac32483ce89ab0ec437044d3896637e220cc219206503be0778596844310643f6409da6820d8411083c7013913461df8efc840f0b6422283a1251505fe0bf8081040d133e0d1902088cf06e48d344618d12039427b941884b7096c56e829b1511114e3e087bd0055101619582ac84f71a7c0a0827a84b7096c56e43ed9f823e4c1da86e487ab13b41ea425b84b6275a1f3c0df01de009212dc25b15c90ace1338471263507ee34581fb02820144229425b84b60f9c159840507da270a202c9c30c7218bc150828914fe2a4c05e89f485670f9c33c87e104b6135426986a30566119c4998885049613441518405159e2304267863308c2164c4ca446184964794230809f12bd101612d83e705661012268c3e7153d119e159867909a2099c0d584910fda1e64774846715062a4c49b862d14fd119e26881ab0cf2099c24887ed0f323ba42ea82b3051e0a8c3018485126e119c4c64405880a0a8c54f44d185662a7c14782a3159e2304267883f14d5133e5048593130d0ace35286a30cf21f8426784d509a60acc26888851162141a268c6a50b060acc12585e726e613441518a228bcf2bd450b8627107e2bec2ce8a6a8b0719e415984cf09a624ec45a85078b060304971926315ea29ac51f84ab24ae133c26a87a1107e4f142f344678c5a2ae21f3c25b07ce2b5c23385070c5a189c35285f9051e0a8c30182b309a22abc2fa8a3301ce0ed404f85c102e513469b9826725c6259426889e68c072b0c4ff897d0bfb099c97184d188e611c407080d709a117e65478a8326e60acc51145078c5e26ca233cad70c5a189c31785070bf20a8c14685fd08ce27d22fed487151e06ac4d4446795ae18bc31686270a0e) (ReplayFast.packedGroup 6 0x212419e80c10e86141476485b5117220ac0838e5305ba0c6c47c4107863e0b0416c879306ee0c64126810686eb13141ba437987320ecc1da8d7f089624044488935107e21cc16089550b7e37f46f986890f020de46e482dd03fa250c60c43798776237c4af90c28637131407481fd27ea073478088e100ae09dc003932485bb4cac99781571e01096e73a8ec7076a36b4225925507321f841d983b51afe240444988651122219c447886d12aa16fc2b881290582258c18f8849079e03043a187470e92141416e8d530496031487283bd0b6a221c12d42dd85ba0de437e831a92c70ecc6f5495f87b242946fb4955876a36b47128399076a0ecc752849b12aa112c4808891126a494c76349559b220b046c889551cd925663c48958830711cc0c1495d81ce2f5a3c4c95d0f121c6a4aec5350a82150c8b5495ba2ea3214297916c92b345a48b9495780ae13f24aacdd31d120c7c3c149539a1a0b04690495180322aca4a7c2811ac916be04d8095004907662d788cf03b1250e1498caa8abf024c2e0855e858f0d941b382c708fa0c9c086827704e6197c089819d0ea924de1408d16926325e4266492fa64e041431f42bd821a195c32a827704ea11ec089863f057a060a2d7c6990b5d24a61068bd6924f17040b84925a07608f2490c4591df9247694d80fb01ea3c4248dc11126a1245e1e2819f23c1244e4e8816c921716fc48548f991f231aa485c4c50b4609cc485816e9223507c7f68168921f1164a3f46358b8e18d2486c2d91bd5242e0f980e492134afc5fd92328b4b19bc40785a4920313349de84b71bf9024628f809091ff111c46f48f9852633b247ad4990875134622a84c509a110862109326815349143ea80a91f4123ce07a823e875f0ebc192871091df126421f83cf273120261d783251011143e073863f0a1e079c23348e5834e099246fc4b711e9236e1dd843f223123660f5824491af4b8c0d581ed04812356225817a90130e8c40448d1888a34ba466c0930049230e1df904291630aac22d809f265906760ce81ad004922be6c880cd19a122863a588a124a522a67b8925287a31e0c1e8803291471d2c92980cd114325fc49d489f85ae047244ecc0b0f72305a44ccc370f7231a2445cbc90f722f52444c18508d114262848514834312a448c81a1110706e4134465b8dba196a38dd2fd261614f48ba43ffa6fa0ffc92f45098a121c6a1b5d337025a0daa38dc71b28820e420d9c1b30c7d21fe00e8ea28c6b16640e5863490f30a841ae8e6690d70cac012426b857209aa424c39b1f9116be0e587b91e9107f62d185af021e07f42cb805108e603840dc82ad23c121163d090e8872b211442483951109196e25580e7076a196c0d98263102e068432a863f07e921769bb8c8e90af2bbc669484b86ae2e4a1aec2a106b920b619588389013131c3ca47f9822e034c2d1857d0caa19840f983d30591196e07384ab1eea0d4c13185a30cb606840af8998880b10144cc446989260e9c160905708d20f62175c93505d50e56463839486bb0d740e146358f72482a250c94107c90d7673c801d094239cc317934506ba0e641d983b5101219dc6e78d8b1cee0bac18f874b094616243c1893912760afc16088c710d238241a084a90912115c1df83f70af639c43cc895a86bb00742508e730ff20d7408b80d305da195440b880886bb00742508e730ff20d7431a880985d63dc471b46358956039c92e881704c619541fa8113021e0ae440043f584ea08740b4435d8ff21284176810f0b460074739862f268a18d41758dcf1b1639dc49984bf0b1225042d488090fea1cd43ae878d019e4d9c4168e7106ae38242548457077e0ae41fa835d04c520b62cb81550ac918d6176810f0b46131425580e724ba205c1318655057209dca01804902e616a431a42ed898a4c94139865505d91e5608b8fef0af90f962cc8cbe85db168c2d781f3037223e40b4804904c90bae73b92531b150b2e2cc8e36841f27dc0d741f7841e1234175403d8f8a130c12784a908ae0bb41df8b69007a1e54800802b03ee08b47eb82cb004a0fdc19583e48f9b0cac23a868b04d620b408a80508c7312542498d74803b212c00e8c4503f70a8c58941c3853e2e4200ec2a1109618ac41b801d03ea0064263869f04ee0a7c425808903861f3431c937903f62e32429c6951cf1212e41b869f01a6007241bc84b106e2fa2425c28f0ff520f61478c44906706d4419882c90774ed45cc483989864f6a41bc2a10ff10dbe1d9824f09560c94073820f06de0d848d08262906b06d4419c1a3105f044408a8024813b130c12784ab064a039c1d7809d069120b626183b3023a4d4417180509053324c9298cc485d7115c175482582de05c402380fa904718cc3544793897e1f8c8fc47578d2a355a364c75713c118ae3648b9088cf057c3c943f18036119a1b4c23906d10f961f883e486af18ac1ab478f89261e3a176c4c305d916e624a85b885d7129c1754225849e089225ac4b3096e12d468c481f854220661478be88d971b2c5da4815896612dc6f2480b9cce20262d58e62900b494c5fc47a398820a5466446b381ce06da2c3ce3f24a636022bcc6770cea317a1f5c31f07d5007600e828f05422fa400e82a1182600741508c5d003a0a842bc87a305462c4c34f8c6d0b0e10cc089810f03fa))) (q (ReplayFast.packedGroup 6 0x1a5c3ab425584aa20b2414d26311824e2c827820a84f73fbc23a827a86b315f40f381e101a619841d18117098e026408683590ae509ee7f7827b02d1183608c811b0c1920161df81e908aa3ea499781190e43067412043f7905232f21a7c8051885036e1af834e817f0cac088856b01b602fa1b5cfad014d0b263908620825b1a3447082c8824b0efc41c800107ed042699b836b025a0494084497da6f614624bdd4d71f25166e2cd816e8a5b14b4983414ba692052a4bcc5650ace5314372914692ef195c8f9497584e609dca078f008f373c04029879a92c74004116491582c21432435c4c71fde09ca1f0c963189d083e2638251064a2454253820f07c11ab602586ac8ae721ac7f4427b890623da0bfc48302fd0866263857308be0864819827a86bb02cc1ae49738572098a41ec8cf16190d761ae883d06ba207e40f8be286bb0a84144926f04ea0d7469949718c4e319a4b6c31f040f494c251874b040d1fc60b8816f012603923dbc1050352498c06b80e103721ae4049823c8ee31cac3b8877d069e00aa351c09911990d0e183824484c31cac04540fd92be02cc4b680fd0c1639cc130828f06860a6c644851d24c635844b98d0a86870d745f5426192da03f47514207926624ec1308869077238541a140fd92da257c05987f112e20a3c00e845b12ea03f404483b50d621edc14d8207190103f600e89750d620a6c07e8c8d0d4632024bac46b01120a8c9318b4b166e25ce06088a08fe334d44b5801d08d602243f849719cce0a3c6a243cd863e0e6c1e6496d92da02cc141828f12d233324b7c0b5004925b60598969128725b469a415b8b7e03ac1da815b128525a63d3896892db0a6c643496b85063332374c6e90fbd25a693788c11905259643c8c48806b138c01a85e292bf02cc4af415b813e056a4afcd13051e373a492c3bf095206a493181ed83da2492458c7350b4918360ce824684eb1e9c5eb414982921662010c021002e024c08980fa834707f427f81a304e63d440b540b384ea02cc704457586a23fb47c943f3853233a213ac0b312be259473c896b12d224049a284d104ea0b1c458857484eb116c6928e371ce2362c73b85750f7216642df8945128e24d4406860d094a106c3cc8743038a0fcc13a82730f361b949c745758cf638dc7388e671cee16642e38627128a252c9a98935116e12942ba86a692d724047394969857a33324b2c95f016625944b3c2991721161e2c386a692cb33340d489190caa12a422d80ed1bce11ec81b458791d623b44a089350b32161c71a47f18fe22e424afc0b312be259462288790f4e33324b2c0b3038631124b1c5991861257e0598955852a3112436ce370cb34d3473940b3816619646de46a3888a03e232cc95f12aa02cc351829b096632d470e8e2709ae12642878d77073a0c7c07c92530f0624cc436896305e63c54997450f8b66205c307819b0cb2143a4b1ce291c46224c700495f8d4625542c980b3053632d2230c113021e2c8c07a84610c7d255605982a11849250e0758759270a169a059c0b30d46250c4af82bd12a9257e43c8c1292ab0a6c65349438d4602cc14d87a7194d242634a8cf085631a4c63440b385621a8c14d8909057a33c44a180b31202126415e8ceb112632fa484c29b05420ac4351865b17a122661f28cea858f03ac2538759076a0b1a438c5d10c7d0ac6351829b11320af41588cf087e7043c089819d07f62424072815503c208f2158c89905360ac415e8c988563226415e92771202116c18f839d057a0a6c2598ceb056225244388893197e0efc1f9932e8563052c15883e492870af46774899854231bc1508c6d17fe0a844a1851b0952258400e831f073a125433c869518ba31a463392530e9603e43c186270b8e24cc49c893b087a0afc2c48941118e21a40a58341113215ec91c86aa92871e9c28d42bda662498c07080d70579240649781ad120124262df902a920324bc0f58099047d0fce78c83f291f33f7c9ff48cf8f721664467841a90cb0a8c59646a385462d9c15186a310ca2dd414d82a308b603b459648938742221e22288de90cb0a8c5ba82a30d46116c43288931182498c99893030caa276c93180c1118211ec42d8bc116c22c245d5879926752196351845b05360a8c43288870c16224c0d492632662030432a932b11f24cc432a932b0c162ecc5c188a916b523e65af8ba916c62d645c0831f0b322514433893506763bc43344893854652b2443c59d16592196151829b11822cb2059c4a708b6094426283bf01663bd477c81868b971efc2e540ed8352498c48c80ed01ba1954086827520e608f2424c29919dd1a8e15186a28e3316fc07587590e32169a415d41d0a0b013c024816884b7322c0e683e9033611cc7d4825a81f705c40b485bf01f5097e34387e1093603342829253126624f4130881104bd1d262df80e902dd1d1e2e085668bf30d7c1c745a58b821592272c68909c90bf617e891701c914163a580cd0867403c92943cf8b7e486a1dec099047617e21bcc90924661c9c7f68bd31f250ddea0f85a4867b20fc3d0818f25e90c6e001880f0a090c660f190b284b700940889032820f389473a83b51b5a3b1c083825a85bb13fc2194107876a35fc13683b312aa16fc2b883990252112c1608901111e2244449886d10ce21941bc84b3063e) (q (ReplayFast.packedGroup 6 0xd43058149027202cc0c8842683331a543c34191830a06420a4c2a30b8e189c09c80b3032206140a441918272322c3469487263a037c238810d04e606647b44183a492236209ccc8b0272078420c810c8273131c2eb8277033604e432f8182808b00d40228e7881974cac0f48610808b0a8c5da403581e6135c01a8da91d7603cc1e88035078a164c75f804508be24ca022ce6924a639fa01ac3d11b160f4407984d71ce60f4407983c50a0638dc2e386270cea0f4c05985930252095c136820d1cf2166446789451292074c0e788c5126a1e4c152883f049a21545708ea70bce0b0c0c884e3019600d4022450387a203cc1e98dce87a303cc1e88da9078a0f4c059859309ae140c72b8df11d5610fc07c8ece8a070f141e980b30b26140c727839d092610fc1ca8ed701f23ac2281c4931bea3714235c3a707290f4607984d707a236ac1e98d6d078a360c1e980b30926224c6d743d181e60f141e980b309ae0f442358e51073a4504761446b87a6135c6f443d1878a0f4c05985930c4e171c235839d063e140c7248e5507a203e2281c39d09260e548a08eca88d70f141e985931bde37746e188a91bd90f161e9932b0b46131422c86551dfa11cc1e2888287a7034c2be81170caa19840f381e103720f4c4728024879b12cc25b8cae84f713141e640f381e609ec66680f310c9106e18f84b904bd03ce20d829b01e639c222fc9410b32393a20dc0f319d10ede1ce8395887e237a079c0f3160e0edc14d839487d703dc7114395872a39e422f865901ee106c7338d8b0dee1f8c71b83eb1b9d117e09e8e72883702cc09e8e0c872b106c07b8e09031e1f8c2e386270d26092422f8e671b160e5433e445f8d4e23b47338d8b108e19f220dc0f71cde3654709884d1d190ede1db80f7196a329c22f8ccc87cb126c6528ccb197a0e7421f93bc876f03cc09e8359022e0e8c6758909160e189c1d981710b521a9c475894107ca33c2079ccf501e504b607b8b7481e703cc096827b8536259a0a4c033176503ce674812d01ee11ac079860b269a4c9c09e81eb02921a943198b2b0b761cd47ef90d5281e070411f89bb0a1a0edc2ee4149a63612bc0f5932701ee09ec34a8635107e1e843548933127216a44a088c70fe61ecca1085490e5a0d142e285e10bca137c0c285210b3d03ce07b812d04f611ac34a86270b8e0524995932f03d2195433086350d5220fc3d080330b5224e40c288c70bc2137c2cf80b501e6011c22c823c84f72c941518cb08293189c0a485030b321ee44a28947126a203420d81c50c1a02cc41f8cad04f6334a306c5a901ee131c30687430f8e1fbc31ac84916650f360f482451dfa02641e28652825b04b405986350536373c1e68e71269a0a6c0c784279cee39cc01dc62700750f3614d8e7101661e3c14d870b263612bc99380ff0492109c6c5824901661a3c43783cd1c6d1c2e7388249084e081c6c5468f926a1e4c41f8e3e884f3a347208d950fc220fc25c83bb084d18d6666812d0166329c674845f993212cc1ce88d519dd09ee4a2894d126a225441f83f3198a089621f81348433189c35442079c6e39cc3c98f5682cb0f142628920825b0d642be811703ce078407285bf02d5046e1dd8441214103de10380f7023621e4a02820701ee046c43c8b128237226c4b083cb06ba49bc112812d0432117c348802302364c6430585d7038a09ec0b28c45053e2e6c5bf8635172509ee15082a3162a20f458e420781ee081c13d8879103e0f2c07b835d01a6195408b857d076609ec00e868f09521fe498e81a1043a20b43b981708d1f03dc13d887909b2146e14d8c4489b321e45e842cb8a36311213dc0f70f4e146c3fb420b859639ca07bc0f704160f2c05984c70afa045c1d981e103ce0e8c13d81ad0ae509ee263857d06b2045c1d9845b074609ea1f9cc9f0536364a105c0f70416498c07080d7035212a422d84d927190c862d58d448417081c4a140fd8ee6246a07bc3f301ee230493193310caa116c1e580b3098e0c8499240f787e623041e580f701fa498c827938b0352116c461820a872f34cc1518b408417180410540f787e6258c4609263209e4e2c0d4845b01ee082e105824081ef0fcc93188c108b606a44b18247008e03dc195942f2662195432b84a90a7e40dc216847b072e0e321f9cd250796320c05984c726362014235860b08b6140c2cc87b9128e20341f9841b038a09cc08c811b0e410fce1f98b9305362cba0a4c6930292140a309c56f0d1d183613b879b12e9140e65d829b05462c9a25dcd3d05462d32235c46b166a0a6c5cd446b85320a8c66a437d86fa1662190d42f0c19081e1478289188a25ac4b0826d12d20a3c1038321124a11ac25d8d8d1cd239fc71c88a91cf512ee4b58207064211ac492828f1ce6260471b4321851e09c61468b90840f498c060845b03522584136896909520a3c34b828d04963a346ca8b9b1cde3a043f0892508d6494c7208e87126624f425d81d10c4e171c42788cb116e25b410382710a06184c35d83210e1626da3f8c0bf0fe204540729223004925ae147896a9303074446747759a6235a42cc8d6089b3024c26c903a872f1dd41cb4963835212a412783bf0986258c2bf492588aa2492013c7c5004d25fe02991e68e2f5314a3087170ac90b26a6282c928c120b603d901c8eaf) (ReplayFast.packedGroup 6 0x1cd42d2874705be038428086bd26ce14640418171048a0e641d9843d08b212d4266888f1122250449a83230ee90b7e2e0849502e60e641d982de86ef23b449a8d550647494c33486c31a390c861d3928485fb1b1c19093af1ab21a9a161c2c11a45097627781870069046e22090c2808b046c022827104ba046e02282a300321ada022c11b1b1600cc242811b188e07340c280f70b7e0b0c70480450d4a0bf426f8e7106371e8441f93c50bd10bf60748c8b039a066c2df868d0e26167c2b5802501261e040b94045806603a407b8044858739dc08dc03307d211d424881cd0336061464580e9090a16fc161882f00320bf408d828f0032353a08dc28f1a06046c3d0883f08961d4208dc28f02350bf614782eb8032355216fc4b51aaa0b7c49f889529a6133216fcd1f107e353a161d43d119a05aa152c3bb088211ba14cc73525e211644bc427b83c6245a12fc75d1235097600c8d3484a700646a24249803234220e9c44b04b9073e1d989c08383112c4444199813e249a0c1c019023703dc68f404585820c6a020c1c104a617c201ac45923c6130c18c802480670064019828f128500ce6668283128500660208033006a006430582b30cd901060cc8033006a006430582b319ca03dc3e3869f03d650fc3d981cf0d2a4c6c2578bb30fe6251449a87c90fdd00d602281cf008203dc01980350356060c1518e3725c606ac133847108e62c8c0e981c5023501060e78033008a099c2398b2308e206ac971801901ee01045a88b550306074c1248b528083073c0cc8041008908961dd843f2141074e2908272808300cc00c930304ce11c40d592e301ee060c0e982250082081c32f8b8304ee09261dd843f0b6d08965c7883b1ee22dfa020d2e303561cd40c1826708ea11c4300875f044a23e4a1793ff0ac601043c5897c844b099c23a849108e24c94139865f1c221e6411283991fde2d3a112c4b7072a06945c4420783561a2c70885f70f564ea20e9cb7316f622a45b741cf839e0a8c73c41cf80322ed20ccc0330bbe0112062c4731241011606282990089031602280190c91011600c866b165900660e98199003203140228033032217f40a78e4b1cba361466081cf0449074e0cc8033032217f414d8cea8333074c0628199003201140a7820704be39246c082258166092437b82251b81097e14d81d2840f0a6c72041d38032011401985fd029e331c1fb84a1126506660cc81cf8746006414d8e36833300640e78032803300cc0c88045018a066400c80b30bfa33ac0e982070536363a103c4bd049202cc14d8e6b04be0c7c6e841d3849236dc75a841b1bf106660cc80b3040e16644a281d3077612f417580c50fc202cc01985fd008a24d413d82491b1243946e6427b90ae332a112c31f04bd06660cc82079cf2074e20080c5008a00cc2fe8499003202cc0e98599072a25144a6829b126a225410383a110b9081e1f28c9683a710fc14d8ca119ce03e465740198066100402285fd098e034c2be811706b2197c32a81e703c20062062c0c503a60a6c0a78e3683a700cc0a785fd1989053e1d1814e839f17f41d18cbe818b03146c9829b006617f464c40c5818a073c34a81d3097a00cc10382490536089413d8793128a1fcc3d990771d0909ee0c88dd0844b0dcc7394207806617f467741d381660dcc1f541cf9d1a00cc062829b0bfa33ec0c8c5c908fe0522062c0330bfa0fcc0c88599128a1f8c01985fd018a0db405983bb0972126c87283b70492334a0c8c03303a617f467840c5818a06640c88c8f053635aa0c8c0c5033206440e780c5053606646e741cf893611ac651419983220eec2cc894710fa1ee425e857d038a110420b419181ee02cc1e98cb5053638220a7c45904f503160628dfe80330ecc0b4891d003215ca062c3d303a633c2022c0f700660644062814f1ca208942c980f7006603cc0598191018a053c7628dab008a0a6c73940459132333c022894c829f05242de8198818b03dc0198191029e03cc0598593039e089406282071b05093604f83d4840f32fc12486010536081a062c4bf093e19e43f0857107761ee42cc8945128e24d443e87ef0fda1e7c3ce824d19320924062880306461d3c48385f505be110420a424d8b3225143c98249076e3332112c03301e6164c653829b1b9d073e0e781d3853639e20e7c59319e10646344932b265e168c0f48661021e0bf448b8377004a03d404c90ce829f164c01980f701e602cc0a785bf0f8e066473b8191053633e20ccd31b264e11ec230419183220a6c64f83b71989064614d8d00829f03cc6f641498b921082096c493072903ce069857d017e197c0f381e109c9011644a8224806b0a8c7044033806a00cc0224035806600d45d64045854639c2019c03501e601140a4812d0066182c0799327263611c450d8657269a1bdc059869528421ecc3f98945126a20fc5d982a31ced00ce019814f054618aa0a7c62701661a5433a86a70d5223ac4a085991caa4cac0f484c5265e116432a8a1b08e606640a78434825b0524022803501e604f430586270cea00cc06582a30d2a18ac2c340cba65607a422c80cb0caa069c82382648067171c313812d176620fc0198933030a25042cc8b83030711648804149806a03cc346813902924c9c98d90d508e209a41f3807300fe07ac0c1414981e6))))) (q (q (q (ReplayFast.packedGroup 6 0x9c62be81c501a61a4408b84c705860104192820f07060e343ae82d7010209c40f98243003a0b0c163829b189e0ef461887b905050b1e5ed8bc911160a0e1dd841c84e3010c05e81690b821dac129c72f06c9090e5e3829b184107ae22580f8833f067c02c8041058604345f4804105860bac0fe81eb18ca302460e8c4f18f61b7c07c41eb8082071c17582c303d630445fe8c430c720edc61a41eb8082071c161814b03ae07ac1f09349069d07ae24f804117fe0edc61b41d7980e30f46268495076d052e00e82c3181a306c5f9889d0296494a0e3c01d0586305c6248c0318ea21fc2698c39063e1d2c1ce88ee833f497402c410d85d602cc5f0405980820b0c28d84d9008301041418058808b027c121404180320ed400c804110120112020c04100320f2c129804583ae0162020c0190e3209c40f58d350032010404f80450e6a17040b9810d01c6071a020c05900820264163819e8083004400c805904ae01040cf420b8dee375425c8e40833f202c429867b033e1a9c731862d1ce5067e475894104150106210931b264e1a7c0c8819f0cae199c2e8847108fa044c02080432215082e1058e78858f10844389326821b05c40b9810f0226038c08688f284e307ac0a78d3483d70a6c02c41d7853634d20cfc1eb047d0626086818880b3075c34b819f003201649b980e7076a00bc0b985c10b52147428791e51cee39c44118e0883af067c00c80590a1e34d20cfc019076a016401780e702e616a414793730b82147428791e51a3e35543ab88231a9d056e1da87590b4e0ddc0ad80eb0b7e030c9cf82c702de05cc2b591ae83330aac27c405980320ed41e88059013e01140cc85c10e6a22c40b9807f01d6038c06c8043024e078411f819f038f14044e881b18d7a1afca05400b838e132c005405984e233341e8801900b2094c3c78cdf19ca24246778cf119b216ac411814f0032094c22583cd121233a40a488991296253445b88950d4e133431683a1195101663ac85a706ee056c07585bf03ae4e7c02c81b1272109c61388c8687a3333414783d081871d642d3837701d6030a1e8c0191012321a114c69304510df63dc837c879f1cc43b840ed8a3a03b21dec01d12c90cf624e833c872f130c93f43958cfe47ea14cc7310531083e1da820e86ef1c641e7435d8cfe21121a1c51d12490c8e2bc8c6a86430e8c268431b92be36fa175c3cb06b90b0e106887885331db43924271851e3332129c809016509261a182468207027c2e0819902e602d407086b9047e0ea42af85110a021ccc2b240339a660a345c740198032040c6c540198032040c01982711a6908a62d58298839f2e4c1468d368237027c022c7350e8d00ce019804502360c840818e71023608a4081801901ee0924929874b127624f445a88b70646479404f85c10e6a169448787470cde531459486a500060b04704411b806608a4081801901ee0924929874b127622d4129811b013e170439a874709be19bc0e786a50006161406092e30582382a0e7c09f0e6a16942e081ce82370bac929893910ea47942d582c30b1218b473d81ab05be239c71d80c10e7a046c26f89aa85d71a4c34b8d38858716ac68d8e0d0d2e0a66316858884a708a41249253127a22dc49d88b50e96040c00c80f70646479404f85c10e6a1d1c26f866f04a60a64352935a853319dc1e285c71ce5094e04f87350e8e19bc2d285c11c1a189c0e74249820639da08dc49b0582046a114c103008a399a081c28f0205060e0d588bb05d6239c27a80d70d71040e124828f0452094c161818300320a8c5a592730e9624e449d893f10ea21a444a849525ce0a642258469167a061408142fda98a3e82161c28f05850bae0d585c904ce239c120823f08e6035c04983bc8587094c00c80f71a3e0c6c04f82eb047e09140c2843d08b20b0c929874b127224ec43a886908d10b0e24a8d31058612c41dd83a712620f62175c0f7003200cc11482531a3e07940f781b925c60bac6ae9253127e22541cb42eb81ee00641298d1f05d6494c49c887505f90c6e07b80190066011411482531a3e19dc24a91e506ee005c04981ef0e3e13ec11f8245030a10f422c82cd06363574695874b07290c6e33b84e10c66496418d82c286ef094c2d58229006603dc1bb80e101ae0ea435c823f02c63fb49ad43778066094c33b849500324b8c1bb8d5d0e96112c1d382c123ea11943c14397892a07c41cb8d2a86ef00cc1298677008a006407b84e10c660f44971837687a31aec3258d55078b121c9294397874e0a621cac3a7096247d2103c1ab0b92081c47343238b5619dc27086bb0c9a1602190c1ab1176239c02980d70e3e1ae420542fd8f4212541d382c108960f6c231817a84a70a3c129429989624e8a129c04504a508a6151829905fa00cc0d58045003203dc14788e7072e2cec5a5927301821d2c49d886925ce08a217ec299008a2e8c30580191ac603dc14784bb072e2cec5a287e30b8e189c5a592730f421d2c35489331272231c2aa85e108da15ec9738fce853300cc022801901ee0a3c14c82df05fa0c849298933128235446ab85991a510c8624a8d1d1a9235342358d2685fb1dd44a6889505f90b7e22c88d68533011400c803301ee0b7a0e7c299039e2ca217ec4951ad2348c25b832085bf0a3c6b1849506ee0bf48f2809f0b82) (q (ReplayFast.packedGroup 6 0x32e00080c9003203ac24f8059170e0eec21f80ed16ba04645d3813901950466258927481db000402c861f01972d2488c8bbe819301640658040818b0eac3a580c90b72494a02cc00100b2031418d8b6b08b623049988dfb1bc6195433981191a2e4cac0768dc91ba635bc6fe87b9140212643a5869924061fca08cc0010516374a062c1530082070c22d88c124c603b499880c10caa19cc07581cf003203143cc8f3510b5031624c83a5018a04640f4cf710fd9073e0008b97174e22845ae41c380b203da0a9c05900824cac32a933101ef00047124059800237ac0008059003200cc1d280f7003903160008eb9111a36ea02cc01900660e940758041018a177c00080591d79031602081532656195499784c5018a286a0d1c0011d79054e9958655265e435422c81e906a6443c2e6414b800236b208cc0011c9a0e7c6c3410d8002394a07bc12d1ca5010602080ef8002354a020c041003100ee000803a81d7000476340b38002441a044c0011bd50106000828b176100ee1608d86806700045d8401d80023b2200cce750003000414d82a100322f4401d8033003a006400082a1051e1e9c020810d05d62f82020c0330076006400082a1051e0b1c019801d0112010498f803b003200041508c1318d22ffc1ce82dd269a319c8a08c368113006441b4041803200041508c6c807703ac019c001054207ec00cc00105460a6c01980010546010400c828f0076187c5a1403b80020a8c020829b165a00649b98001054601045d680ef003212ac08c80f701660004151804101122ebc41f803b126606144a0931d0b3219549958b82823303dc07780b300020a8c020801901122ebc14d8b3526e64c7c5dc86cb043103de00082a300822eca077c0010546010435b400181de255400040ef800201044b34001999a068c0008e7702a6073c161829f263e046407b814b16e2070c305934d0d3e07d415686e701dd070e0e782c3263e03dc14f81a302a6052c5b880011cee18bc14a82890595068e0008e7702a602cc0e1801d039e03ac2df81a31ce2077443641c38386073e0008c4482a700043fd403380822cb2000ce77199a010400c80890c161a4c33c9373263e054c30f81cf0066189c125828d0b5a0002125c01926e601040a9861f039e4c7c044860b17362cfc125898116fe18ac1db415380324c7c9b980410112182c0a980b30c560d3a0a9c15305610ede02080190112182c9b98b930b8e189c98f8b8f09561a4c33c87e104321a9c5b888eb11da06a49318885126a15fc06087990c9e15dc3f4400184321a9c00088eb12822ad21a7c2191ce10c8e045802b0e621e32175c3731851046608c903285972e345aa820d110202ac04782c12269000630f83250956093c68d81a908aa1aac0008838858f2fa41b98c68856301045c841a385ba068a10cc69304310ab65878b9303ba2dfa14ac84b161d0a2639a85bb07aa13b4267855d00f20f9c9d8870520fd0a0e03a820284eb0ec49a5427189360b0422783de84870fa45eb422988e62eea0f5c39b05b2487a0ebc517179601fc13941c7a88a145c03f816882d707340cd87f081d703ac0b581c7003a0a2415081d70f4e346a0ebc04117ad071e00e816b0166030c07b814b01d60a8414a8cb082d705ac07583570c020a2415081c71a6a00742df80411ce2068e1f48471039a03a40d141c781d60a541508ccc82d703ac1508e7682970ecc08b874881d7052c00e804101d609d45f0828f184103ae00e85bf008202cc1d981170e9205bc12180eb01ed052e00e814b0b7e05ac0208c45008220620cfc0e90b7e1d24039817282d700741f4847508e207340c280e90c020104636803b033e50f4139816b043a0124156419f89fe319a0a5c04105950076020801d051e0b0c62240598966235200ec041058600741d9810d00b20104161832307660ed41cc814b033e317c6318c43102a23520cfc041058631b462281eb17fd052e60a8c0d183a306c25b844b0f42069202cc041058600741d9810d076a01640a58be717c62f745ef844b01f22fba0a5c04105860e640fe83b3076a071c114814b033e075a114cc65188604b461a419f81ee0b0c6228bff0d3a03e20a5c2c30296307200ec01d00820b0c5f4401d833e010413880d3022e15f432a81c500b20bb440b80f7045200741618c27185230bc4678c1e84e3067c02c804105860074634804105860434138828283af075c63d428380820b0c62e8041003a0b0c158832318da0b1c1418c1317fe319c62288a10b8e15ec1e242c780820b0c4b842838d521624600427180820b0c2d9818518da00ec633414b8586052c608419f80820b0c0cf8bd717c62f9c5f8925d12c219dc25b8bdd17c2126c5f7874b074e4a220cfc19f0082007416181170afa0714138925d12c207f41148c2d184630bc6148bf51152307a114c04105860074163822918c231946218225186908a602082c3003a0a0c9298933128208a41f083bc84530104161801d05060d3c63492531266250411482ea869f17040b88fed08ba074a175cc330b32316a163cc3d18f631341128c74850730246018bf9044a2fda138c0d30cc615f408b84c704a2010400e827101ee12b414185c102de209405b89c908560e32141c2c305060a6c62183bd189a2fe411487a2850700741618bcf17aa2f145ec82291799) (ReplayFast.packedGroup 6 0x529a243c22b090d0006000890c820f000408344af80022342250c001115d127e000852680d30004034449d800241ba24dc00124a9125e00084c0892b0004857449380023cf2243c00111c511fe0008e5a88df00045f6446d80023012235c0011add11a60008d1688cf000460c4465800237ea231c00119f911860008ea488bf000431e44418002190221fc0010c7510d600086428857000476644278002372220ec0011985106e0008e048833000472644178002391a20ac0011c79102e0008e5e87ef000473043f380023ab21f7c0011ab50fae0008c7087cf000472c43e5800239f21f0c0011be50f7e0008ed487bb00046da43db80023b021ecc0011d390f560008d5e87a7000467b43d180023aca1e6c0011d050f160008eda877b00046a543b9800234ba1dbc0011a410eb60008d3a8757000462543a580023a221cfc0011cd90e760008d7c86a7000470f434f800230aa19ec0011c590cde0008e2e866b00047074333800238c2188c0011c650bae0008c7285bb000461d42cb800231e2163c00118ed0b0e0008d86856700046dc42b180023432156c0011b210a8e0008db285430004668429f800233fa14dc00119c50a560008cb885230004679428f800216d2146c0011bc50a2e0008caa851300046fb42698002374a133c00118d509660008d64849b0004745424b80023ae211bc0011db908d60008dfc843300046dd41fb80023a820f4c017004607462758352839f020c03a8560838706bc1af83928357178c81785e080571f943f3802a833711c436a419588fa0c9c1f7418f87320ccc19a8337231105960548018829f465412c91ec81e7000449b40c98002361c3dc8db48153000407980c9029e38c476c8cfd1dba3adc769818f129e000471881070e3236e4010819506ee0e9c160845923ba397c11d87b90151053e06480f3033603dc00081070276068c0c787a1107e24e449e887510220f7434080c1029e16fc0b9816f01320d6431f81650219053e000814f1c99066e06480f301ee04ec0d1815105021c64225808d06790326075800101e605140a7906f1d92000407b813b01923b3430d8e5a8193000425b81a3031e21340bd839501920e844048dc8832b000471881070e320ddc0e98db882b700040e98c9c81e700040cd810701e638c476c8edd1d6e1c6412685bf1b723a7c1bb81d3074e0b0422c923b0006397c2a087b9247a054e3ea924481e700040cd8145029e41bc000810702a638cc75c8e6102b60ddc0798dbb004237f4160939703d5054e00084991d8200040838153032a056c0798d6f1b920e9c46f4195800206546f14145828a04ea0cdc001027605140a784970ae2041c0ca8ec900023b040a7815301110656263811701a60d64404879502d2197c32a832b1239054e00088931ca5051614080ee82770004676413982c6426208cc3190fe101fe03f8d3e820300040788bb081bf06ac77485c904ce4b8c812811908e6037c080823924da13943e780790c4103c60008e750012016430580b3027a2d3c159934d01e104b60008d7d1b7220fc6d9412383563ba497188bb12fe0466645823f290e037c35c41018d1606ac2e492e30b9e1c7c342824103de0f9a06ec0011afa36e40bd8db2818b25643c480c50e3614e497f40c58a8a4bea04bc00123d23642046c00112a500360008e9480130164305808d018a187c192860f263e12ac133800d0f661f04080829107621cec1b180dd0fa6000402c860b0d721a1404b82450b86248c40386ed20de00241d691c102764aea004c0011a760024732410180022de45de8bbf16922edc301865c801b0164305808d018a187c192860f263e12ac1338119025a06140cd82370476048c310872d298a09a41d885cd032a040427d85c3072200348f287890ece0c42096c60f09564c7413186cf0e59046602c860b011a183c06284ab04ce1a1408c80dd06a6098c3968185046a048c1d8873b0efe0512091c00116f22e5c5c3843f0259046635c8025012e188412285131245031630784ab0f8a07c401a872d01ba09a2046c0010956099c02c860b011a1f140628fa5003203c6075800101e103160008b6b172e0e8406240f19bd6389475e91411ca503160008b7916d62e5c5de8b8722822eda046c0590c161a6c09180590c161a6c30786450d721884396834509564c740628195010a01e4122843d0e6e099c98f84fb030a170c096808d0fb602cc078408d811a0462096c00116f22ef45c38395176d04660008e650516350a080c1ef00fe1882078c0011ba6383c7448d3b1c7a39f416c81010f4246fa046c08d12b103160d3819b08cd016606281a900b2116c078926311824cc432a8119098e40fa08cc0f1018a116c02c896303521804414824081e3000407580c500b2258c30f80f10032126414583ad1a5e234408c40f1800203140d480f100b2187c075845b12c62e5c5a48ba7170e126434181d1177e07a43cc885b0772111485040ed8eba20b2065c7bf0de9031600080c51c490326000849f1b0e36cc6dd87a10cfe07a2062c00101920064075849f00b2032c062813909aa03b46978d0d087e0eac08cc8df1acd03b600c828b0195031600080ed018a393475c8da7075604b2062c001018a361c6dd83ad025903b6000849f0c3e0a2c6b38d2f1a961a0c0f4937321c1031600090cb0189))) (q (ReplayFast.packedGroup 6 0x182c9319327027a23e20bfc5c9293619c2071c2470446099a02ac3b500aa038c28240238036008c0534117905e05ba084c0290046049a071c3b501c6247c4a840fb849205ca062c0c50ace0032013c0270d6103b637291bc811f023c00640d383f614b41d540ab8aca02aa005c11700164cbc1a580d28017034c1078373022e15f41d9818b13921ce407d80ed0316131c08b83b30afa0dcc069817f02124c94331865504a21e9c254891912c20684247821d065e020c41681710ede1704005800c81db062c06984c7022e4c9432a83730afa0ecc1d583cd03ce25840d080ed03b1079e08b818b06e615f439c89c901a6083c1d980fb81f6087415341c5a4ee118c14d829f1932199425b874b074e11448fa418b8766045c485826705da034c107801924ee0b1c22882d682b70e9c0a540d3821215f41d98117098e079c06982ed03f207cc415826703f6056c19a82a103160714488809723bd07161d98349064a010c05e876b071a05a42e0825282b7034c0f3826705da056c149829482b7079c1d9811701a6099c2be81f303f20bb408484c70526056c1a487730179056e488815a81a7079c2be81c506e6034c11241e786e615f41d9811706b207840f383a302c9034e00c844d01d6126410681170afa07141b983b304421d2406984ed05ba0f141fb824b074e161a16ec11706e6083406984ed07661d2422680eb0932125426393250d2215f40e282dd24ea106216ec2dd07a20cdc92983bb1266250443d87f508261d7444f42dd8dae22a41a9422184420cec112c34f07560b2c16e822505d50cee1498335079a149c1264221852a0a8414f841d044a0f4a084c4c7022e15f41d9810905da242c212834d0c0a0c941958773104904261ad84c7022e4c9432a83730afa0ecc22e82210f4e24640d0821d010620b40b8876f0b82003437c8108854f15f403a835906e6029c2e084c7022e0ecc1ad817f04a20a9c23a83811fde0e343b0845703f208b421783fb0d5a17fc3ef42d78cca0a4c64c829b053e0e9c3a5939a82ff0efc0bf42a7841e0ecc08b84c7264a05c40b786550cc6011c81d807503421014110c35b041e088427582ac84430ecc08b835b0e72272410780fb054e17040b780c1104a08742638fef08ea0c740bf81c501d61514249833b07560f34126841505420df42cc868705ae25141a689350eba08840ec433b892a0e9c266889110ce0cec15f83fc86b70ecc08b84c7265e4c6c1ac857d02d207840f381b902ca0d2e22d857e818f1584063800c84e30424006426b853a099a104c4e10019081649c818d10ea09c2100c4a904d507ee228844f066904ae1049430810315540194015802a1ffc212808110861c5c055c5170019005600a8425010208e42f786bd015610b432a869f0256509c9ba82a706b611742c78501099e2f5a055c425010200541a58239030208040558239084a02040c08201002a17242f786bd0696210c3ff86fb06b605042d880bf0a0102ae1b980aa802b535c3ff842505ae071421e859f002a15941ec841706fa07ea00ac7ff084a020411c80151e960d2c102906b1fc60da442083830aba0ecc3c6859b019d167e3ff84250a3e0da428b459da372066a2c4c0f70582052a250c4a1073d161620e82d90515111e2c2865b0a8a1e9c223841508320b0c24a86830e96124c8fa44478b0a196c2a28493088d151624c84a30559111e2c286dd0f4e196c4b08267088e15141cf88df049515162c286dd0f4e196c4b08267088e161c2a282ac8b0f1a0c24a91f511be1d2c10c4447879a0f441ee86190932111c24a874b23e916169fd8032807700ec20d457f87660af44048359022e21ac0b88169090611d419585bf269d0db61b683a1272e335a2bcc69f02263d022bbc61d0b990e8e0dc816885db0e8c17645278dae1052290c3b126d9146e0d481f10a7d145e28b85210a36149c8b74573a6f64df21b5c04d06d50c4e1ce925306a50b36166941f009605ca0c7c18f202d0c2636883c904050c161848305247e0c4c9404305861a0c1496e4309a5824bcc18492508ad7130c4644563898623d22afc31b089609a22aac0190a930a5c09d44bf80b2167430544b38252498c078444d888e113420d446788ce09a425f824c88cf12dc259823483bb119c0ee83e0846f1f8c3f082368a8b22a412644eb89d63262296c44b069d0bb608b87f9020e0bb2295c1a30f4203da293c5210a5645da290c5170a36150429491708a3715142a1852c8a2f256c64285470a624c12289c2670a23006414380ee89bf137c00c41d9882a09340ec83e48a0713ec00c44ff828a006227dc281027513e6049809902c6057437086a289df0ae42d944ed873a086423683dd0dae0b0a275c29308d90e961498266858f0e942318293058d139600c84e384ce137e149813a826704cc8a89154826704cc29e85312591136687984d925a2151c96944d98a6214cc96c40d381a6195440b44d5a6661dda269c2c101ed06ae15f81aa83bb119421381dd0635134604f88b10e6a25ea0f6c3bf24c606a428e84a903d9133e254821084b309641d2828108c5132e222841c8983038c98a447384d20b6420a43638ba249b43aa847306c504e60b185d10132024c936875508e604e41b344bd896a12ee24c91f487870f0c22d88e88973111420c429986be0a62258c559009a) (q (ReplayFast.packedGroup 6 0x48f405787dd246502be91d80a5246e0d3491e832f246a1f44922834b00061ad4026827d243e1c3c038840705160b84057876f0c8e46a2145d23b014a48dc1a6923d065e48d43e892450c0e0a842ea885f270208c422f42898fa24912052c9230512000c03c923b0d7a1c5491e8383246a013427e85bf01490a2691d8249055248d4157923c84ef24ac7d0426d845e48ea128c7d5247908d689983f683e744cc1e241cb8bb220c49aa83d8836710a48fb41ab80d249120c6c7070e1e4904085921e82c30c94006923d04a248d20abc42307c505461338287077904f622884bb0cfe07ca083c4a30582113c0c687a110260d72022d11f061a448a013c0eb0766041c0b0815706860c8413b8045004e1d2c0a84027803205840838157064211541a181b30cfe09dc022839921fa24e40a888c7004e04f410481c505160f4c18f85c706b606ac3c141c585020334450846882af0ecc0228267036619fc13b801902c2041c1da83990396055c14981c48397114425e81ad8e9611820b0c045020e0ed41cc816101d615140d6839f055a0eb43a59253001624ec1348869063e0d0425082bd088d06b60b081ad095e06b40758045020e0ed4005849309720bb40e58445084e228c20e41cb888a0b0a0d6c3b501d606cc33f83990766372c25d81ad0e96052a0d6c04508c1058613b8161008a041c00c80eb035a124c25c88a10502030493184ca835b03ac07c846082c309dc136804503660e641d980eb04d212d414684270cfe11143a584ba808b03ac00c80450396138a022c3b50a8a0ecc083839911820114145826901e60c842138dcb088a1334447890112820a242cc8234808b0ed42a280450032041c0b080ef06420434449801c82c3006408388c109f5011600c8107008a23041ed84fb020e06b449780ee808b006408388c1008a04341908144808b10041da85bf008a1b940b08915018905863be93eb0b4101161da83b3020e116c02285bf0366175415a83fb0f520f3c148932902c227044dd80c682c316fc7e0878102c10a4600b80990ff9011604f811b008a1cd437291d71f8109de1da814a82c306cc2ea8107076a0584286809f0132168499483fa83971e9c08341b38366041c1da81cb0346258427241cb88b634943db890104ed06ce08383b50366072c14880190276096619083a48397041c4b0834302ae09620d9c107076a0e6407585450366258414a83e483670ed40758545020e0e640e581b31a4a0a561f3842b110e0f7a0d9c1cb07320ed40758545092604340d982eb05260f4a0d9c8df03660a7a0e5c3b3020e0ed420a83e5079a11cc69284930756072c1be824c85230a4414a83e485230a4414acd2517ad0a461f78281052109de14883e505020fba137c019088a043212cc3eb07ca07ce14383ee83670a4c1654157898a168c0d0865504ee4c940f98157036508ee1d8819b0a4108e696b834b25a505ee96792d3065e4b620bbd2cd069a4b2209fc47d08e21672021c459008504e60dc88e6820304fc2ee82a9049205ea021c1010066027c0bb802f0032116c05480430ba2108409c4043820200cc11c8177005e006422d80a9249205dc08080330126010c11c802f0032116c05482c9076a026404f8aa91b3a248c1a286bd09f20b4c09f85dd06ca0aa4124817b0e3249aa0bdd2a7259e0bc492d4139820200cc049823902ee00bc00c845b01520ed404c809f047610f4936813908f6120c13783ff1b3a15cc35e872d02120b4c0b783630e86096409d817b0d5e1b8a0bdc22302f509be080803302ee00bc00c845b015208e492441eba5264a3c197928c82f712f414083a108d105de00c845b02ee0404019823b087a12546bf817b03d60e7419983a7099a224449a8313039a0a0414a41eb84720404019809f02ee116c0bd81071fda052c16083a7247647dc13791a902ba000c154834b049248f491b82af246905ee00580ee82ef0404019809f047208ec106845b137610f47f6810703d6125411083d7081600ec213841b247647748fb921f02ee0b6c206860103b65214469817b08bd103691d847f0c124cf421c923687af08846bf840d073a11ac16c91ed243e0f5c3ec9296881b125421e841305820ccc18d87e105b20c7c9069029099a223c3e9840c882747dc90f84110fa649120f5c415055a09a404b81ea820304a400c823b080a016601984b30202016499888c10c16195c32a80b3020a15da202c54900650ff628f872887ef147c22043f18a3e139a1f6c51f087d0f6628f8434878b147c28543a38a3e4ee2006c53d00190e0e29d800c870314e400643738a8600321b4c63100190d6e314800c86b314cc006434f8a6200321a6c52f00190d2e294800c86771494006432f8a460032192c54700190aa62a0800c840f08e409540df81be081a0f4c4ab03d1090e12182a8862b14dc48242ed857a12fa16ec34709a90b5e2548972858f0ed438840f1825203c2105cdcb04150a9e00b83f085431bac2584183876a0c52081c1830205094e01584da84a31bac4ab4133801a04cc43184d8849314d40064247889a1a72112c801075507fe0ff811505c6158a111c67f0d0e0a42110c3a7074211aa107c46d050e0ac20fcc0ef03cf0a1c13341d98f5a1ba20c5c637001904f604f8735023622c41d989c107d902ce0948555027a02cc00c413d80b2) (ReplayFast.packedGroup 6 0x4ae419792bc80e346344528bcb268d01be15d84ad0f4901b60628e430201001e00392cd25aa0e048aa406580ca07c43e2872c80d71f1403e406580ca11245eb406981ce1b24129406580ca146c1338019050e1b7407740658a36099c0198285269a03ba031c3e504120e7a030c22104d20e6c156405f82760a5c019805f04b2051202fc13b052e00cc149826701524d340a24037848e00dc1d5405d817e07340cf805080b305ec0bb833b07064b42027c3a70005011e2c4800280731704019803900320a7413380f10352016201fc4b7003900e600c85c1080900de123841508860cd2006c0b9001900b607888c1016500560ce853e801b16342b74007800e0dcc124914e800f454c00692ca8007001c897802d2466000c18b923c800700b49198007225e00548fb80612476087c3e89245267a01a42049237006e0fdc2a5854f11a6237491a8003290a207401c82ff0426076c048921f23ba05d40a18137010a461c8d4804f12dd00de91d8007225e00548fb821f0fa249140349237005a48cca2085ea805b001c897923b005a0c943ee923c805b00548fb8007225e00b491b923b043e00dc003802d246e00548fb803f04ee4cf201fc007225e00fc8ee802d246e00548fb923b043e0fdc4699485008e4f8a01fc02d246e001c897801523ee48ec10f803f247a0c0c90f80850e460354133404788020bf201fc02d246e48ec003912f002a47dc10f86ff1fee00fc1b9800d02c2000c91a86eb0ad2015c2c592430712529c90f85d50bda185c922933d0f221c34208845f067e1eea01fc02d246e001c897801523ee48ec10f80378a9648d40e584e8805b001c897801523ee018491d821f069e182403483f7248a234c9db83c50e02094200ac007225e48ec0168233002a48ca016c007225e00fc91b923b005a48f40348288802b001c897803f246e019491d8037246a0034016923d0ffe487c3878047078a22ac00a806a808f00fc91b802d247a48ec3038152807f48ec003912f045e48ec003912f006e48d4006802d247a153c001803f230e050c0b98032807f48ec003912f006e48d4006802d247a153c001803f029a001c897803924760034048805f00c646a490f83070ffe038a01fd23b000e44bc01b9235001a00b491e854f0106206c9c083f70c024ce201bc02d247a001c897923b006e0d3c1bd9236806f00b491e8007225e152c91b8037243e0bfc9198153000e44bc91d822f00d100de016923d0a9648dc003912f2476005443081aa805b001c897923b0e4e3e8418b8861002a48cc922884300d248da00ac00704da44ba003d23b014a017401680070ab2153491e92370e0200fc023840100da00dc8fb80150852487c9228071078a22ac9c088bd07da50a42ea87910f62490a01bc06d006e0294003854d246e156491e870100ba000c91d81d5042a22b48ee890305de490c36c83fc80db15c4036803f014a001c2a692370ab248f402e8003002a487c038849e808f00dc91d81b3006e0834003804d014a153437f8ff7008e01b403a821d26ea5074a01869f02821a2c27985ed08a605fa036c03704fa48ea023c037247609f401f8037041a0294003854d246e156491e8701009a00b402e923b00ea005410e937502f2487c03883c511564e041f685d527b21b74050403f806e48ec1189232806f0294003854d246e156491e8701005a48ec1fb88d3276e0e8a003c05d014a48ec37f8ff7000e461c01b8095013e055413382310436089c91991f723ba00540bc921f0b5e06e409780b702ae4dd443584730526161201bc007230e00b402e8003006624b402380730c1602d49f381f50241001e02e8003028e00cc91d80a5246a00fc02e80030af601bc8ee8147018200b40b78037246e15740c6800723ee075410d823480d74e041fb4007814a063404f804900ba000c2bd803f005a05e4003882f015a42fc90f8071078a229c9ae882107e203442ea8257037500de02e80a5246a000c0a38553062a48f2016c05d0006029491d8601001e01ac04d809f02aa461c0369235007e15ec03791dd005a47dc30492370aa6535c91e921f0e0600da037c5db044e0f649aa83f080db0174300800f00d6029404f809b2476153491b860923ee00b48ee822704cd01ae02e8601001e01cc0359233008601b402680a080db0174035923300da47dc00a921f0c02003c057806f246e1c2403f924080df017400180a5246a01bc8c380af246e154c01b923c815f01ac057923280df01ac919804300ba180400780731ec901b6052923b0c1248dc2a9854d267a017430084f680d70174300800f0006029491d806b246e154c2a6807f247a48d492084870dfa00dc8ee9187060e47dc283933c80d710f491d860923ee181c922886100d50176052923b0ab615442ab923d246e48d402e9233090e47740f9806f0c1201b48fb41f380ba48cc052923b013e08c4133406fa47602942ad923d00ba48cc2ab92350aa248dc3808301243e121c8ee80490b6201b410691f707ee01bc0f9405d814a170402e427d843647da02ec0a50086154491b80af00ba156c91e8557246a1b6c38083fc8367089c8ee405d814a156c91e8551246e1c042ab9235247623f447d935d276e225c1e291dd00ba52fa057c0432476180430480af2476181c30481b3248902be8c191f6814b48ec0529237069a)))) (q (q (ReplayFast.packedGroup 6 0xec004846701d6118400c822102961a0c056874b0976112c0e2813b068603da01dc019000216fc075810d0a8a1254222814b005b0e9c2668891126a494c230401f8002052a006c00d00161442006c00d015a1442006c00101d608dc2df80390b5211840a5801f0d061d2c006401f8412068a006c54508ce1fbc499893b127e250445a8895021a160400e80890032052c32686510fe60c7c09a840327ed002601c85bf00020024006873708b2009c284814b005a1e1400c83a70efe016400f8279068e0c14001830b06720112016c0390b7e0004004800d0e6e11640138509029600ec0168063074e4ae43c2833b257d00ee1b88279068e063a016c001001a1164013814b256e0e9c00c4023874e1d2c1cf400d8016144a004c0270012130c006827b01fa1a8a004c773001a009c261891b0046047417182e500110036006802c80470034011802d80162f5a011c111022a057422c82c4801b1a2c0068159106a0992006c0230072130c013856b071a0e4c3b0802d001a172405c80e101ae1d040288166805b1a2c0b192e304ca06d4053400d80161a84345824f004e02bc0b48479001a52340dc40238d16093c00585bf007211d4245832b065a15bc016816302b2038498e80af10660b8c3b7802300e21a842f68270805b11d48da4023804e07fc3a08615010d002606a82c480031dfc011800900720004a2085bf004e1dcc3c2827104f20d9403f81590691008e004815d02c61dfc3b9823a8013000401c802d02c601dc00484ab005e50d4131400980122f5c0048001005a026402180770be6058c01180270d620594253877f03360d9c18c815e805b00040048023004e00b485f816901ce02ca016c039000200240168bd7007600e42df80010012008c01681990d62059201dc03900025104138402da882009c07384ab24ba098c0b48055149202ec1b080808047009c93389bb02d2039c27f400980720004a2085bf004e02b4005801b1e5223c48eb939705d226ec00b85790d7a13f4004802304ce0aac22d810d0032111401680dd0075008e09d8293011e10541268f81079900260b284e48003019409d800102ba048401380230012010c0b293270b2212740258469050209a2025c13b02024a2c23982d901050026032800900ca2f5c011845d0002058c0ae8039004e01a40259431027e09ca034c3650ef60d42011c00102ba00e40138069015a01e401180a51e9a11f499282730d3e3d42052c07900d202b40008039014e15e4068407980d200040138163094e057404c81950efe0d9a009c329030e004a034c0270002058c034809901261b2425380390ee61dfc3c2836709060c9c194815f057604141e1856d288a1b4a034cbd700cb009c000816308ee05740908039095602dc00d802f24ba0124a008267014e01e40f48d0700ca02940584065902e195432b802716d2019431284c90f8201a2058c0890ee63442000c121011200e42df800104ce02c400d8101016a039c047802701ee06dc16e914f03f2018a05ac0b10036039c0008121004e0f2c0b484ab01ce254408481d0816300042724009815a2f5a000c0390b7e04840008009027609a423280f102ca0c6c2af8591084e0eec83d83e1029203ca004c465004e039c255851d04c6497418d855f030a0b7405a83e1016211641ca8426800300640008121004e03bc004805f01ce12ac16382a702d2120c23e832703121164218400981d612643f083a1021a0a0409d82c70a3a0c7415280f6800304842df8039004e0024056813b021a118400c8001074204bc0ac8113021e053c07a82dd0346082494640f18b52009c078412f801216a4013932701e20592090c0270ee61dfc13a811d02b2066a083c49709360eb2080c3a1003103c622d875281bb0e8405a40d184ce137c0b1815d004e12ac40b80b70caa0fd205cc02702d102de0b18262816b0a3410483e08167017c00c40ad8032006c02f4081a94e09c2020c08100360102052c18b06d210aa048c2871a9e0f541ab83b6810b0f941e68335020e0ab2041c2810771015e89e80031f420bcc3ee914c8077456c972835925d100b695c914d06b24afa00dc01b003200b404184910952029404880f70016127422e80ad0076021415f8221004e015c0e9857906da11aa056c221004e0de2048c00b0442009c0fe934d0122000c1bb82cf059a3fb435e80390a2a04ca052c5fd0b26135c0058221004e028400186e5283e3fb408d81c70265020e016801b003202941338451014a0fa413380270016020c05780ad029606843398467044203ac0d684ba815b119c11091db03f6000c05680dc815f1a2c9f88882815b0b041a9831b01f20cca052c00b0442009c2fe82bd23b6000c050c00b0123119c11084d3073a0a8c46a82b28107002c11080270b4615e423380eb0a8a020c2fe82bd23b61274001803b010a237c06e82c1066d021610c82c10621020e2a28267088e476c22e805704324f4c1884057800600ec13388ff09da4f4c19b402d8032006c019802d04d5006e00d803327f6002600d82ed0011006e255925d0b66205c073850f0caa19cc133865b0c4643740418027098a4d341ba801b0092015c3a681730ef600e40eb82708107196c005850f0b66497401380eb0c4607ec105845d044a07741d0836d034a106c3d083e680ff11c48be4073a56e) (q (ReplayFast.packedGroup 6 0x22c01690fd0d06014a018c037006603ac0158499007e1d0c0048031008a43f4032802c808b00dc01980eb0cfe088c1b782a2806303ac0158499007e009402b82e305ca130c3a18009066200b487e87eb24a619fc3cc83f303be022c1e383090e7d00b6004893f112a01340f3845108dd00ae012805705c600dc01980eb09861d0c0048027075a093401683e50cfe00ac2a282ad05aa097c0048331008a0efc5eb82d7057212a447b402d806e00cc1268009075a009402b82e305ca03ac26180270e8600c42e581bd01161514156839f0d06494c16a89330eba250448d805d0cba2f5c3d980af0272165c345822908f206043a284f0804b1f74012402b806e00cc0048064804b115c22c843d006e00cc075874300020024012802b018a00b40aa806300cb0dbc5eb40638a8a011401f804d1122219c439893521fa04b4339867f044609940e0833c809b002426683a7041d01161d582ad066a0f942c187a1040900b622b876908b21d0c02280370066000401384c312361484026826707260c74075816f0182018c143802c80c7151404b82ad08660e7a026c0370066009c412404589861da401b8033004e0e4c3ec845708b2015c1728001008a1392015c025006e00cc000802713a205bc02b82e50dde00ac01280370066009c26187691236109422c8743006200040048385009a492405586a106d61ed42d7808b0ba60e2a026c05705ca00dc0198027004a274400080a302e5009601b8033004e130c3b4891b0fb2015c212841f08b20b8c172800100ba17ec8f08025009a13d49be80aa80bb00dc019800910662f5a02bc76900ad016600480370066009c1e48309050601ec48981ce80af015c3e9805d006e00cc0138391022a130c1c784831236015c22c80010876018c3a080590fb20bdc1af86ef018a026c036405989861f6c17b805880c700dc0198027072204541c7848300121464101818100c61f6c3cb805880c7120c01b8033000200243ec80ab0f2e081c4e3835e80bb00dc019802709860e3c23a934b00ae11640048243019d015e01b8033004e015c3e18763072d015e261805d006e00cc013805700b31cc43b385f880af130c02e805900ad01763df90c680b300dc0198027035e1bc41a84057806e00cc01384c3071e4d2c1cb848308ea1f2c5a38574807700ec00c4055a2720bec91640438482010c11f405380120542028c02700b901260048037006606845eb4045865a11d401380e904220c8c0b687cd009206fc0be80ca805b00dc019809d00120ac42618499007e009c1c8891b05c611441d3802d01d21a340b6850d04020234001403b80be0036137803b002a03ac00c8047001a014408680370066000424c8027050204ec1d7805301fe0154266816b0089015602a83a707b9015680c8851129616641d3821880a700dc0198499050204ec1d780270e9201140ad84cc808b223c4488941126a011432e85990192494c1e8405180a200dc0198047008600ec00a80010032009c140817102e604ec08a811101c20ea435c823e80a300ec00a80370066000400c8047004e0a0409d805103de07940dc816f02e602644174051808e00dc01980150002009c12282410d0a026404983a9022d00ee00480ee802b002407780370066000400c8047002a00bc27d401580a200dc0198001008e009c01d8043137600541a8802196ae0f040d84015806e00cc023800100322e1455480370066009c001809f0086008400a82a1090a13ea01dc051006e00cc00080270076014c39a80070fba1b9417c82f506e6015a029c0c50dca3e82028c061006e00cc02380010a0600be01380e7005e05ca025c7310e5609840d780db0645011e13380090a21011610c92530495010695d92bd05524afa010c00306a21ad4010804104924af4179929280830dfc95d4021a56e0bcc946401b806e00cc01381030e6d00360048106801706b40a54009808a006c01b80330002002c013800900c200341668165000606440508096801b02b401b80330016011400d802700120084030800d00860264497800b0036009c010939700023494020926105a21af435f876503261e32020c09f004e000c1a880411312005603982f303d5003601b80330002009c0b8810f033a116c0714009808a00dc01980010016009c004800d002a05cc0b880d9022606240ce845b0479005601b803300020114004800d0126011c01481e10029011e000863f0179003604c800d0981002602280370066002c23380ad01d6006c09d8687004e12740b28191263611c423e80470096002418d887707c1012e1d0852b0349011e01b8033015a03ac01384151ce2462c19a403b9e5200ea022c0190036138a020d19b001b009c026800c80770b9c4dd80aa80730b3402340378252010200fc7e70916123423c8457045a0492006c05302e5002621383bb06350006075801f0032000404480090002003401d88a1038a030409d92e303f10026000800d0b7e022423080ad01f22284066813b12c217f401b40018012002c00685bf007203bc000839f04961064143828104ce0a6c971819702c60d4c09188db07a10006004810d001603bc2818001001a002c077803912c201141568219073a0a1c46d826701be0f72022c00d001603ac01c801d0a2222a413380df07b500ee2df8460801b16fc000800d04ce) (ReplayFast.packedGroup 5 0x1cac9e884570fa21f5c08f40118016018401b8033004e000c007801508ae004400d914d003a1cd44c482a100e50076007800b002a115c03080370066009c0008041001e002c00a845700c200dc01980270006006c8a680110002002404f809517ae0d4425493d118aa1aac35e86c50f1a0ae4470875a8037003c005801508ae00dc019802700c2006c18792be8037003c005801508ae00dc0198001004e018495d873506e64af2008c00f001600540048d2509122f5a007c00b00c200dc0198001004e00e2005c037006603ac007800900361d7400580c30a8a0044637846f075612dc9328281129a04ec44a87a701a60132008c01b0eda007c01b8033004e0004006801b0ec21d8c005801d0a12116412d80bf0186130c05580930d4600440f186c1070e01bc021401d817e000439a811b15760972005c03700660034075800f04ce1164016801b0eba007c00c80230932002400e80ef00160b52011c02703ee0dbc054401b806e00cc013800100360034261878d12361f443ee87310e56008c18c86a3004a03ec0e14025806e00cc00d8027000200343c680250fa21f741cb82e30986008c18c802b12361a8c01a801f0e6a4aa42e580cb0266195c00c803103722392018c0370066009c0068023015207dc0ad402b8002009c02580e512ee032a011c00f04cd007e01b8033004e000400d800d0f8a07fc011800d001e007c39a873704cd007e01b8033001a003c13387630f8a130c013859108b2085c39b810b0fbe0f1c08d86f30385003e004820d001e007c006803d17ad008e3c68f050e561cc400d800d0f8a009417b949b0531007e01b8033004e0004006800912520dbc16680310031003e006802b001e00dc019802703ee007c1df8457000200244948fd309521374808882f04aa0ae40b880750b29003e01b803303f6009c000801b01d60024494836f059a00c41d683cd055a025c04281c900061a2c028802324a248142128055104e003c0aa82648063002401b8033004e0a1c158808d009d00ae01b80330036002401287610ec60adc006822d01d624a41b780910109009601b80330002009c3eb878c8037003400c80370066015c1728025005600c400480270036172c16f81bd0276349440782810562074c1db40318986000401381df0231006e02f8037006603ac3a18025005600c44998941007e015c1718001004e0d0c017801b101e1344999801d098600dc019802711661fd490e875d0f66246c18c80350d4606e40d3805a805b00dc01986830d0e00b2018c037006643f42528683005b19fc09d82df04b60fca015c05705ca03ac3a1802b007e126401885cb037a))) (q (ReplayFast.packedGroup 4 0xea007c0370066001c04a809f0e6a002c000802718aa1e343a182670016119c07580370006002401984e50d66022400c83a10279001e0028003006e00cc01384570f7a0efc77a84a7000e07b401d4007800600dc0198009004e04ac0538077002610dc3e187bf037a25741b34005800600dc019802708ae1ef400586b1000a029ca188077298500165b487c50006115c1df8ef5094e1cd40338003006e00cc000800504fe00ea002c03700660254001800b0012009c093815501760d9c42c8f9b0ef1000e0058037006600040138061001e005400186b1000a001c4e0801101564f4403b83550091004600080270e5642fc9e88170800f115c1df94c306a201ac39a84710d5603b4a008006800b1f1422b83bf000a00440358f9308e207645ab4003801e002c00a845700c200dc0198001004e000c002801100423e4a008c6e50e6a2e1400340058dca270400280c70326005c9d04005881e2d5a001c00f0016005422b8061006e00cc0008009004e000c008830d061600744e0801b22ae001496993d10be61c74970878d019e15c414788b9117e4edc9c08131241e209c8f792d9045608e430383f68037002c00e80370066009c000801b217e05c200ec00b00c200dc019802700060044179830b001e005422b8351227a006e005800f002a) (q (ReplayFast.packedGroup 2 0xbc0b24005801a000c253800b006e00cc0008027077e115c77a8005000e1cd404f8095001e004c00a80110d9a1ea42e587bf0f1a016421b401580121a8401b80330006129c22b83bf1dea004c42c81830d8a1f0c21b807d280e080c0c0848107f200a43d784ef0c25004600180370066009c0de836701ce) (ReplayFast.packedGroup 1 0x480370066009c0008003000a001c4ae8172800f000c01b8033000200bc01d40058006002c01b80330002001400680470d62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40929 : (runProg 6 (evenMask 217) (s40929,get4 s40929 0) p40929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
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
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h80 h84 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s40929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,Z6362,(R u1 Z3 1)⟩,⟨Z559,Z4220,(R Z7313 u108 108),Z559⟩,⟨Z1360,Z4959,Z1360,Z1360⟩,⟨Z2189,(R (R Z5590 u39 39) u103 103),Z2189,Z2189⟩⟩,⟨⟨(R u65 Z128 65),Z3589,Z6496,(R u65 Z128 65)⟩,⟨(R u16 Z780 16),(R Z4518 u96 96),Z7552,(R u16 Z780 16)⟩,⟨(R u93 Z1492 93),Z5061,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R (R Z5737 u96 96) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z308,Z3797,Z6658,Z308⟩,⟨(R u20 Z998 20),(R (R Z4706 u112 112) u127 127),Z7761,(R u20 Z998 20)⟩,⟨Z1763,(R (R Z5192 u126 126) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2578 49),Z5994,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4018 u39 39) u103 103),Z6903,(R u65 Z447 65)⟩,⟨Z1181,Z4840,Z1181,Z1181⟩,⟨Z1945,(R Z5443 u96 96),Z1945,Z1945⟩,⟨(R u128 (R u120 Z2881 120) 128),Z6146,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3373,Z6386,(R u65 Z24 65)⟩,⟨Z575,(R Z4326 u96 96),Z7490,Z575⟩,⟨Z1391,(R Z4980 u96 96),Z1391,Z1391⟩,⟨(R Z2239 u108 108),(R (R Z5625 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R Z188 u84 84),Z3639,Z6534,(R Z188 u84 84)⟩,⟨(R u16 Z796 16),Z4553,Z7582,(R u16 Z796 16)⟩,⟨(R u29 Z1508 29),(R Z5101 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R Z5782 u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),Z3850,Z6723,(R Z349 u103 103)⟩,⟨(R u29 Z1050 29),Z4753,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1819,(R Z5242 u112 112),Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z6030,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z491,Z4062,Z7029,Z491⟩,⟨(R u20 Z1206 20),(R (R Z4868 u39 39) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1973,(R (R Z5473 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2965,Z6194,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,(R Z6424 u108 108),(R u1 Z44 1)⟩,⟨(R (R Z614 u80 80) u108 108),Z4374,Z7508,(R (R Z614 u80 80) u108 108)⟩,⟨(R u20 Z1415 20),(R Z5002 u96 96),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2267 u60 60),(R (R Z5662 u96 96) u127 127),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z247,Z3696,Z6572,Z247⟩,⟨(R u20 Z894 20),(R (R Z4592 u39 39) u103 103),Z7638,(R u20 Z894 20)⟩,⟨(R u29 Z1569 29),Z5132,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z5823 u39 39) u103 103) u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z365,Z3880,Z6808,Z365⟩,⟨Z1119,Z4775,Z1119,Z1119⟩,⟨Z1835,Z5271,Z1835,Z1835⟩,⟨Z2731,Z6066,Z2731,Z2731⟩⟩,⟨⟨Z510,(R Z4104 u112 112),Z7107,Z510⟩,⟨(R u93 Z1286 93),(R (R Z4903 u126 126) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2075 120),(R Z5521 u96 96),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 Z3033 124),Z6242,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,Z6460,(R u1 Z90 1)⟩,⟨Z714,(R (R Z4438 u39 39) u103 103),(R Z7532 u108 108),Z714⟩,⟨(R u29 Z1471 29),Z5023,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),(R (R Z5701 u112 112) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z284,Z3735,Z6610,Z284⟩,⟨Z962,(R (R (R Z4641 u39 39) u103 103) u126 126),Z7676,Z962⟩,⟨Z1723,Z5158,Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z5956,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z391,Z3984,(R Z6832 u108 108),Z391⟩,⟨Z1142,(R Z4812 u127 127),Z1142,Z1142⟩,⟨Z1867,(R Z5301 u126 126),Z1867,Z1867⟩,⟨(R u120 Z2817 120),Z6108,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z539,(R Z4172 u112 112),Z7205,Z539⟩,⟨Z1335,Z4924,Z1335,Z1335⟩,⟨Z2157,Z5553,Z2157,Z2157⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6276,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3327,Z6369,(R u1 Z8 1)⟩,⟨Z563,Z4227,Z7317,Z563⟩,⟨Z1370,(R Z4965 u127 127),Z1370,Z1370⟩,⟨Z2198,(R (R (R Z5600 u39 39) u96 96) u103 103),Z2198,Z2198⟩⟩,⟨⟨Z141,Z3595,Z6504,Z141⟩,⟨(R u16 Z784 16),(R (R (R Z4523 u39 39) u96 96) u103 103),Z7559,(R u16 Z784 16)⟩,⟨(R u93 Z1496 93),Z5067,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z5745 u96 96) u112 112) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3811,Z6668,(R Z323 u39 39)⟩,⟨(R u20 Z1002 20),Z4734,Z7789,(R u20 Z1002 20)⟩,⟨(R Z1788 u39 39),(R (R Z5214 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),(R Z6002 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z466,Z4025,Z6948,Z466⟩,⟨Z1192,(R Z4847 u126 126),Z1192,Z1192⟩,⟨Z1950,(R Z5455 u96 96),Z1950,Z1950⟩,⟨(R u120 Z2885 120),Z6154,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,Z6401,(R u65 Z28 65)⟩,⟨Z580,Z4334,(R Z7494 u108 108),Z580⟩,⟨Z1396,Z4985,Z1396,Z1396⟩,⟨Z2244,(R (R (R Z5631 u39 39) u103 103) u127 127),Z2244,Z2244⟩⟩,⟨⟨(R Z192 u84 84),Z3645,(R Z6541 u108 108),(R Z192 u84 84)⟩,⟨(R u16 Z802 16),(R (R Z4558 u39 39) u103 103),Z7597,(R u16 Z802 16)⟩,⟨(R u93 Z1532 93),Z5109,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z5795 u39 39) u103 103) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z353,Z3856,(R Z6757 u108 108),Z353⟩,⟨(R u93 Z1077 93),(R Z4757 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,(R (R Z5250 u39 39) u103 103),Z1823,Z1823⟩,⟨(R (R Z2649 u56 56) u60 60),Z6045,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z497,(R Z4079 u96 96),Z7083,Z497⟩,⟨(R u20 Z1213 20),(R Z4874 u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2030,(R (R Z5481 u39 39) u103 103),Z2030,Z2030⟩,⟨(R u124 Z2976 124),Z6202,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,Z6432,(R u65 Z63 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4386,Z7513,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1421 20),(R Z5006 u96 96),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2301 45),(R (R Z5672 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z263,Z3715,Z6580,Z263⟩,⟨Z927,(R Z4602 u112 112),Z7643,Z927⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5138 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z5831 u39 39) u103 103) u112 112) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z369,Z3884,Z6813,Z369⟩,⟨Z1127,(R Z4779 u112 112),Z1127,Z1127⟩,⟨Z1845,Z5279,Z1845,Z1845⟩,⟨Z2752,(R Z6074 u108 108),Z2752,Z2752⟩⟩,⟨⟨Z519,Z4132,Z7139,Z519⟩,⟨(R u93 Z1299 93),Z4909,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),(R Z5527 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3051 u127 127),Z6250,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,(R Z6468 u108 108),(R u1 Z100 1)⟩,⟨(R Z721 u80 80),(R Z4451 u112 112),Z7537,(R Z721 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5030 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z5718 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z288,Z3756,Z6618,Z288⟩,⟨(R Z984 u84 84),(R (R (R Z4648 u39 39) u103 103) u127 127),Z7691,(R Z984 u84 84)⟩,⟨Z1735,(R (R Z5165 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z5966,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3998,(R Z6841 u108 108),(R Z400 u80 80)⟩,⟨Z1146,Z4819,Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R (R Z5312 u126 126) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6122,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z544,Z4196,Z7209,Z544⟩,⟨Z1345,(R (R Z4929 u39 39) u103 103),Z1345,Z1345⟩,⟨Z2162,(R (R Z5560 u39 39) u103 103),Z2162,Z2162⟩,⟨(R Z3179 u64 64),Z6286,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R Z6374 u108 108),(R u1 Z15 1)⟩,⟨Z567,(R Z4236 u112 112),Z7362,Z567⟩,⟨Z1380,Z4970,Z1380,Z1380⟩,⟨Z2211,(R (R Z5606 u96 96) u126 126),Z2211,Z2211⟩⟩,⟨⟨Z163,Z3615,Z6510,Z163⟩,⟨(R u16 Z788 16),(R Z4530 u96 96),Z7570,(R u16 Z788 16)⟩,⟨Z1500,Z5089,Z1500,Z1500⟩,⟨Z2382,Z5754,Z2382,Z2382⟩⟩,⟨⟨Z329,Z3818,Z6680,Z329⟩,⟨(R u20 Z1006 20),Z4742,(R Z7825 u108 108),(R u20 Z1006 20)⟩,⟨Z1800,(R Z5224 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2602 113),Z6010,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z479,(R Z4042 u126 126),(R Z6952 u108 108),Z479⟩,⟨Z1197,(R (R (R Z4851 u39 39) u96 96) u103 103),Z1197,Z1197⟩,⟨Z1960,(R (R Z5459 u96 96) u112 112),Z1960,Z1960⟩,⟨(R u49 Z2895 49),Z6172,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z35,Z3386,Z6408,Z35⟩,⟨(R u16 Z584 16),(R (R Z4340 u39 39) u103 103),Z7499,(R u16 Z584 16)⟩,⟨Z1407,(R Z4991 u96 96),Z1407,Z1407⟩,⟨Z2251,(R (R Z5645 u112 112) u126 126),Z2251,Z2251⟩⟩,⟨⟨(R u1 Z206 1),Z3671,Z6548,(R u1 Z206 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4564,(R Z7614 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5116 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),(R Z5801 u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z357,Z3868,Z6795,Z357⟩,⟨Z1095,(R Z4763 u112 112),Z1095,Z1095⟩,⟨Z1827,(R Z5256 u126 126),Z1827,Z1827⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6050,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z501,(R (R Z4090 u39 39) u103 103),Z7087,Z501⟩,⟨(R u120 Z1231 120),(R (R (R Z4878 u39 39) u103 103) u112 112),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2052 u39 39),Z5488,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2997 u126 126),Z6210,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,Z6440,(R u65 Z67 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4403 u112 112),Z7517,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1430 20),Z5012,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2310 45),(R (R Z5681 u39 39) u103 103),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z269,Z3722,Z6588,Z269⟩,⟨(R Z932 u84 84),(R (R Z4623 u39 39) u103 103),(R Z7653 u108 108),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5143 u96 96) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R Z5842 u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3973,Z6820,(R u16 Z373 16)⟩,⟨Z1133,Z4800,Z1133,Z1133⟩,⟨Z1851,(R (R Z5286 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u120 Z2763 120),Z6082,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z531,(R Z4148 u96 96),(R Z7152 u108 108),Z531⟩,⟨Z1321,(R (R Z4913 u39 39) u103 103),Z1321,Z1321⟩,⟨(R u109 Z2122 109),(R Z5536 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6260,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z6476,(R u1 Z104 1)⟩,⟨Z750,Z4474,Z7542,Z750⟩,⟨(R u93 Z1484 93),(R Z5037 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z293,Z3762,(R Z6632 u108 108),Z293⟩,⟨(R u20 Z990 20),(R Z4655 u112 112),(R Z7712 u108 108),(R u20 Z990 20)⟩,⟨Z1751,(R (R (R Z5171 u39 39) u103 103) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2555 113),Z5978,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4007 u96 96),Z6850,(R Z404 u80 80)⟩,⟨Z1155,(R Z4827 u96 96),Z1155,Z1155⟩,⟨Z1924,(R Z5432 u96 96),Z1924,Z1924⟩,⟨(R u120 Z2873 120),Z6130,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z548,Z4207,(R Z7241 u108 108),Z548⟩,⟨Z1350,(R Z4936 u127 127),Z1350,Z1350⟩,⟨Z2180,Z5566,Z2180,Z2180⟩,⟨Z3183,Z6351,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z6379,(R u65 Z20 65)⟩,⟨(R u16 Z571 16),Z4314,Z7371,(R u16 Z571 16)⟩,⟨Z1384,(R Z4974 u112 112),Z1384,Z1384⟩,⟨Z2235,Z5610,Z2235,Z2235⟩⟩,⟨⟨Z178,Z3632,Z6518,Z178⟩,⟨(R u16 Z792 16),(R (R Z4546 u96 96) u126 126),Z7576,(R u16 Z792 16)⟩,⟨(R u29 Z1504 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z5767 u39 39) u103 103) u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z340,Z3830,Z6694,Z340⟩,⟨(R u20 Z1010 20),(R Z4746 u112 112),Z7846,(R u20 Z1010 20)⟩,⟨(R Z1814 u103 103),(R Z5234 u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),Z6018,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z485,Z4052,Z6971,Z485⟩,⟨Z1201,(R (R Z4857 u96 96) u126 126),Z1201,Z1201⟩,⟨Z1967,(R (R Z5465 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2946,Z6184,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z6416,(R u1 Z39 1)⟩,⟨Z599,(R Z4351 u112 112),Z7504,Z599⟩,⟨Z1411,Z4996,Z1411,Z1411⟩,⟨Z2260,(R Z5656 u96 96),Z2260,Z2260⟩⟩,⟨⟨(R u65 Z227 65),Z3689,Z6558,(R u65 Z227 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4587 u127 127),Z7634,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5122 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2503 49),(R (R Z5810 u112 112) u127 127),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3876,Z6801,(R u16 Z361 16)⟩,⟨Z1114,Z4770,Z1114,Z1114⟩,⟨Z1831,(R Z5262 u96 96),Z1831,Z1831⟩,⟨(R u113 Z2708 113),Z6058,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z506,Z4095,Z7091,Z506⟩,⟨Z1254,(R Z4888 u127 127),Z1254,Z1254⟩,⟨(R Z2056 u56 56),(R (R Z5501 u112 112) u126 126),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3018,Z6220,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3472,Z6452,(R u65 Z71 65)⟩,⟨(R u16 Z682 16),(R Z4427 u96 96),(R Z7524 u108 108),(R u16 Z682 16)⟩,⟨(R u124 Z1449 124),(R Z5016 u112 112),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2315 109),(R Z5688 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z276,Z3729,(R Z6602 u108 108),Z276⟩,⟨(R u20 Z941 20),(R (R Z4628 u39 39) u103 103),(R Z7667 u108 108),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5149 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z5855 u112 112) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z383,Z3980,Z6826,Z383⟩,⟨Z1138,Z4804,Z1138,Z1138⟩,⟨Z1860,Z5292,Z1860,Z1860⟩,⟨(R u120 Z2776 120),Z6092,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z535,(R (R Z4160 u39 39) u103 103),Z7174,Z535⟩,⟨Z1328,(R Z4919 u126 126),Z1328,Z1328⟩,⟨Z2150,(R (R Z5543 u39 39) u103 103),Z2150,Z2150⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z6268 u108 108),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,Z6484,(R u65 Z118 65)⟩,⟨(R Z774 u80 80),(R Z4494 u112 112),(R Z7547 u108 108),(R Z774 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5050 u112 112) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),(R (R (R (R Z5731 u39 39) u96 96) u103 103) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z297,Z3769,(R Z6644 u108 108),Z297⟩,⟨(R u20 Z994 20),(R Z4686 u126 126),Z7735,(R u20 Z994 20)⟩,⟨Z1759,(R Z5181 u126 126),Z1759,Z1759⟩,⟨Z2574,Z5986,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z434 65),Z4012,Z6869,(R u65 Z434 65)⟩,⟨Z1170,(R Z4833 u112 112),Z1170,Z1170⟩,⟨Z1936,Z5436,Z1936,Z1936⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6138,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z555,Z4214,Z7309,Z555⟩,⟨Z1356,(R Z4955 u96 96),Z1356,Z1356⟩,⟨(R Z2185 u108 108),(R Z5576 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3317,Z6355,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,Z6364,(R u1 Z4 1)⟩,⟨Z560,(R (R Z4222 u39 39) u103 103),Z7314,Z560⟩,⟨Z1364,Z4960,Z1364,Z1364⟩,⟨Z2193,Z5592,Z2193,Z2193⟩⟩,⟨⟨(R u65 Z129 65),Z3591,Z6498,(R u65 Z129 65)⟩,⟨(R u16 Z781 16),(R Z4519 u96 96),Z7554,(R u16 Z781 16)⟩,⟨(R u93 Z1493 93),(R Z5062 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R (R Z5738 u96 96) u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z314,Z3799,Z6660,Z314⟩,⟨(R u20 Z999 20),(R (R Z4730 u126 126) u127 127),(R Z7769 u108 108),(R u20 Z999 20)⟩,⟨Z1765,Z5208,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z5996,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,(R (R Z4019 u39 39) u103 103),Z6918,Z455⟩,⟨Z1184,(R (R Z4841 u39 39) u103 103),Z1184,Z1184⟩,⟨Z1946,(R (R Z5446 u39 39) u103 103),Z1946,Z1946⟩,⟨(R u120 Z2882 120),Z6148,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3375,Z6392,(R u65 Z25 65)⟩,⟨(R u16 Z576 16),(R Z4327 u96 96),Z7491,(R u16 Z576 16)⟩,⟨Z1392,Z4982,Z1392,Z1392⟩,⟨(R Z2240 u108 108),(R (R Z5626 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z189,Z3641,Z6536,Z189⟩,⟨(R u16 Z797 16),Z4554,Z7583,(R u16 Z797 16)⟩,⟨(R u29 Z1509 29),(R Z5104 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u16 Z2442 16),(R (R Z5790 u39 39) u103 103),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R Z350 u103 103),Z3852,Z6725,(R Z350 u103 103)⟩,⟨(R u29 Z1057 29),Z4754,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1820,(R Z5245 u126 126),Z1820,Z1820⟩,⟨(R u113 Z2617 113),Z6032,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z492,Z4070,Z7039,Z492⟩,⟨(R u20 Z1207 20),Z4869,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1974,Z5474,Z1974,Z1974⟩,⟨(R Z2967 u60 60),Z6196,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3430,Z6426,(R u1 Z45 1)⟩,⟨(R Z615 u108 108),(R Z4378 u96 96),Z7509,(R Z615 u108 108)⟩,⟨Z1416,(R Z5003 u96 96),Z1416,Z1416⟩,⟨(R Z2268 u60 60),(R (R Z5664 u39 39) u103 103),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z255,Z3707,(R Z6574 u108 108),Z255⟩,⟨Z900,Z4595,Z7639,Z900⟩,⟨(R u93 Z1590 93),(R Z5133 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z5826 u39 39) u103 103) u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z366,Z3881,Z6810,Z366⟩,⟨Z1120,(R (R Z4776 u39 39) u103 103),Z1120,Z1120⟩,⟨Z1836,(R Z5272 u112 112),Z1836,Z1836⟩,⟨Z2734,Z6068,Z2734,Z2734⟩⟩,⟨⟨Z511,(R Z4119 u127 127),(R Z7111 u108 108),Z511⟩,⟨(R u93 Z1287 93),Z4904,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5524 u39 39) u103 103),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u124 Z3034 124),Z6244,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,Z6462,(R u1 Z91 1)⟩,⟨(R Z718 u80 80),(R (R Z4439 u39 39) u103 103),Z7533,(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5027 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z285,Z3737,Z6612,Z285⟩,⟨Z979,(R (R (R Z4642 u39 39) u103 103) u126 126),Z7680,Z979⟩,⟨Z1730,(R Z5160 u112 112),Z1730,Z1730⟩,⟨(R u49 Z2530 49),Z5958,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z392,Z3990,Z6833,Z392⟩,⟨Z1143,(R Z4815 u96 96),Z1143,Z1143⟩,⟨(R Z1868 u108 108),(R Z5302 u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2820 120),Z6114,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z541,(R Z4187 u127 127),Z7206,Z541⟩,⟨Z1336,(R Z4926 u96 96),Z1336,Z1336⟩,⟨Z2158,(R Z5554 u112 112),Z2158,Z2158⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6278,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3328,Z6370,(R u1 Z9 1)⟩,⟨Z564,Z4231,Z7318,Z564⟩,⟨Z1374,Z4967,Z1374,Z1374⟩,⟨Z2199,(R Z5601 u96 96),Z2199,Z2199⟩⟩,⟨⟨(R u20 Z158 20),Z3596,(R Z6505 u108 108),(R u20 Z158 20)⟩,⟨(R u16 Z785 16),(R (R (R Z4524 u39 39) u96 96) u103 103),Z7567,(R u16 Z785 16)⟩,⟨(R u93 Z1497 93),(R Z5068 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z5746 u96 96) u112 112) u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3813,Z6674,(R Z325 u39 39)⟩,⟨(R u20 Z1003 20),Z4736,(R Z7797 u108 108),(R u20 Z1003 20)⟩,⟨Z1789,Z5216,Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R Z6004 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z471,Z4026,Z6949,Z471⟩,⟨Z1193,(R Z4848 u127 127),Z1193,Z1193⟩,⟨Z1951,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1951,Z1951⟩,⟨(R u128 (R u120 Z2886 120) 128),Z6156,(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,Z6402,(R u65 Z29 65)⟩,⟨Z581,Z4336,Z7495,Z581⟩,⟨Z1400,(R Z4986 u112 112),Z1400,Z1400⟩,⟨Z2246,Z5632,Z2246,Z2246⟩⟩,⟨⟨(R Z193 u84 84),Z3647,(R Z6542 u108 108),(R Z193 u84 84)⟩,⟨(R u16 Z803 16),(R (R Z4560 u39 39) u103 103),Z7606,(R u16 Z803 16)⟩,⟨(R u93 Z1534 93),(R Z5110 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2491 49),Z5796,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z354,Z3857,Z6777,Z354⟩,⟨(R u93 Z1082 93),Z4758,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5251,Z1824,Z1824⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6046,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z498,(R Z4080 u96 96),Z7084,Z498⟩,⟨Z1215,(R Z4875 u127 127),Z1215,Z1215⟩,⟨Z2041,(R (R Z5482 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u124 Z2986 124),Z6204,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,Z6434,(R u65 Z64 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4390 u39 39) u103 103),Z7514,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u20 Z1424 20),(R (R Z5007 u96 96) u112 112),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2302 45),Z5674,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z266,Z3716,Z6582,Z266⟩,⟨Z929,(R Z4603 u112 112),Z7644,Z929⟩,⟨(R u16 Z1623 16),(R Z5139 u96 96),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2514 113),(R (R (R (R Z5837 u39 39) u103 103) u126 126) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3885,Z6815,(R u16 Z370 16)⟩,⟨Z1128,(R Z4782 u126 126),Z1128,Z1128⟩,⟨Z1847,(R Z5280 u112 112),Z1847,Z1847⟩,⟨Z2754,(R Z6076 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z522,Z4134,(R Z7145 u108 108),Z522⟩,⟨Z1307,(R Z4910 u96 96),Z1307,Z1307⟩,⟨(R u109 Z2115 109),(R Z5531 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6252,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3533,Z6470,(R u1 Z101 1)⟩,⟨Z722,(R Z4467 u127 127),(R Z7539 u108 108),Z722⟩,⟨(R u29 Z1478 29),(R (R (R Z5031 u39 39) u103 103) u112 112),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2324 109),(R Z5719 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z289,Z3758,Z6620,Z289⟩,⟨(R Z985 u84 84),Z4649,Z7699,(R Z985 u84 84)⟩,⟨Z1736,(R (R Z5166 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z5968,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3999,Z6842,(R Z401 u80 80)⟩,⟨Z1147,(R Z4821 u112 112),Z1147,Z1147⟩,⟨(R u109 Z1906 109),(R Z5420 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2869 120),Z6124,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z545,Z4198,Z7213,Z545⟩,⟨Z1347,Z4931,Z1347,Z1347⟩,⟨Z2170,(R (R (R Z5561 u39 39) u103 103) u112 112),Z2170,Z2170⟩,⟨(R Z3180 u64 64),Z6288,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R Z6376 u108 108),(R u1 Z16 1)⟩,⟨Z568,(R Z4246 u126 126),(R Z7363 u108 108),Z568⟩,⟨Z1381,(R (R Z4971 u39 39) u103 103),Z1381,Z1381⟩,⟨Z2212,(R (R Z5607 u96 96) u127 127),Z2212,Z2212⟩⟩,⟨⟨Z172,Z3617,Z6512,Z172⟩,⟨(R u16 Z789 16),(R Z4531 u96 96),(R Z7571 u108 108),(R u16 Z789 16)⟩,⟨(R u29 Z1501 29),Z5090,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z331,Z3821,Z6682,Z331⟩,⟨(R u20 Z1007 20),(R (R Z4743 u39 39) u103 103),Z7833,(R u20 Z1007 20)⟩,⟨Z1811,(R (R Z5227 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2603 113),Z6012,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z481,(R Z4046 u127 127),Z6953,Z481⟩,⟨Z1198,(R Z4852 u96 96),Z1198,Z1198⟩,⟨Z1962,(R (R Z5462 u96 96) u126 126),Z1962,Z1962⟩,⟨(R u113 Z2927 113),Z6178,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3390,Z6410,(R u1 Z36 1)⟩,⟨Z585,Z4343,Z7501,Z585⟩,⟨Z1408,Z4992,Z1408,Z1408⟩,⟨Z2253,(R (R Z5646 u112 112) u127 127),Z2253,Z2253⟩⟩,⟨⟨(R u1 Z207 1),Z3672,Z6550,(R u1 Z207 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4566,Z7618,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5118,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),(R Z5802 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3873,Z6798,(R u16 Z358 16)⟩,⟨Z1107,(R Z4766 u126 126),Z1107,Z1107⟩,⟨Z1828,(R Z5259 u96 96),Z1828,Z1828⟩,⟨(R u120 Z2666 120),Z6052,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z502,(R (R Z4091 u39 39) u103 103),(R Z7088 u108 108),Z502⟩,⟨(R u120 Z1237 120),(R (R (R Z4881 u39 39) u103 103) u126 126),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5489 u112 112),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2999,Z6212,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3469,Z6442,(R u65 Z68 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4418 u127 127),Z7520,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1436 u60 60),(R (R Z5013 u39 39) u103 103),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2312 45),(R (R (R Z5682 u39 39) u103 103) u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z270,Z3725,Z6592,Z270⟩,⟨(R Z933 u84 84),(R (R Z4624 u39 39) u103 103),Z7654,(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5146 u96 96) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z5845 u112 112) u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z376,Z3974,Z6821,Z376⟩,⟨Z1134,Z4801,Z1134,Z1134⟩,⟨Z1854,(R (R (R Z5287 u39 39) u103 103) u112 112),Z1854,Z1854⟩,⟨(R u120 Z2764 120),Z6084,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z532,Z4156,(R Z7154 u108 108),Z532⟩,⟨Z1322,Z4914,Z1322,Z1322⟩,⟨(R u109 Z2128 109),(R (R Z5537 u96 96) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6262,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,Z6478,(R u65 Z115 65)⟩,⟨(R Z771 u80 80),(R (R Z4484 u39 39) u103 103),Z7543,(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5042 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R (R (R Z5726 u39 39) u96 96) u103 103),Z2329,Z2329⟩⟩,⟨⟨Z294,Z3763,(R Z6634 u108 108),Z294⟩,⟨(R u20 Z991 20),(R Z4667 u126 126),Z7718,(R u20 Z991 20)⟩,⟨Z1752,(R Z5173 u112 112),Z1752,Z1752⟩,⟨(R u113 Z2556 113),Z5980,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4008 u96 96),(R Z6856 u108 108),(R Z405 u80 80)⟩,⟨Z1158,Z4829,Z1158,Z1158⟩,⟨Z1925,Z5433,Z1925,Z1925⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6132,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z550,(R Z4210 u96 96),Z7285,Z550⟩,⟨Z1353,Z4952,Z1353,Z1353⟩,⟨Z2182,(R Z5567 u112 112),Z2182,Z2182⟩,⟨(R Z3234 u64 64),Z6352,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z6380,(R u65 Z21 65)⟩,⟨(R u16 Z572 16),Z4316,(R Z7377 u108 108),(R u16 Z572 16)⟩,⟨Z1385,(R Z4977 u126 126),Z1385,Z1385⟩,⟨(R Z2236 u108 108),(R Z5612 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z180,Z3633,Z6520,Z180⟩,⟨(R u16 Z793 16),(R (R Z4547 u96 96) u126 126),Z7578,(R u16 Z793 16)⟩,⟨(R u29 Z1505 29),Z5096,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z5768,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z343,Z3843,Z6696,Z343⟩,⟨(R u20 Z1011 20),(R Z4749 u126 126),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1815,(R Z5236 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z6020,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z486,Z4054,Z6974,Z486⟩,⟨(R u20 Z1202 20),(R (R Z4858 u96 96) u127 127),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1969,Z5466,Z1969,Z1969⟩,⟨Z2952,Z6186,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3420,Z6418,(R u1 Z40 1)⟩,⟨Z605,(R Z4352 u112 112),(R Z7505 u108 108),Z605⟩,⟨Z1412,(R Z4997 u112 112),Z1412,Z1412⟩,⟨(R Z2263 u60 60),(R Z5657 u96 96),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3690,Z6560,(R u65 Z232 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4589 u39 39) u103 103),Z7635,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5127 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),(R (R Z5817 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3877,Z6803,(R u16 Z362 16)⟩,⟨Z1116,Z4771,Z1116,Z1116⟩,⟨Z1832,(R (R Z5263 u96 96) u112 112),Z1832,Z1832⟩,⟨(R u113 Z2713 113),Z6060,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z507,Z4096,Z7093,Z507⟩,⟨(R u29 Z1255 29),(R Z4889 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2068 120),(R (R Z5502 u112 112) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3023 u60 60),Z6224,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z87,Z3495,Z6454,Z87⟩,⟨(R u16 Z683 16),Z4430,Z7525,(R u16 Z683 16)⟩,⟨(R u124 Z1455 124),(R Z5020 u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2316 109),(R Z5693 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z277,Z3730,(R Z6604 u108 108),Z277⟩,⟨(R u20 Z942 20),(R (R (R Z4630 u39 39) u103 103) u112 112),(R Z7669 u108 108),(R u20 Z942 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5151,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z5856 u112 112) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z385,Z3981,Z6829,Z385⟩,⟨Z1139,(R (R Z4805 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1863,(R Z5293 u112 112),Z1863,Z1863⟩,⟨(R Z2785 u126 126),Z6096,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z536,Z4164,Z7202,Z536⟩,⟨Z1329,(R Z4920 u127 127),Z1329,Z1329⟩,⟨Z2151,Z5544,Z2151,Z2151⟩,⟨(R u124 Z3093 124),Z6270,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,Z6486,(R u65 Z125 65)⟩,⟨Z776,(R Z4506 u126 126),(R Z7548 u108 108),Z776⟩,⟨(R u93 Z1489 93),(R (R Z5056 u126 126) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),(R Z5732 u96 96),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z298,Z3793,(R Z6648 u108 108),Z298⟩,⟨(R u20 Z995 20),(R Z4691 u127 127),(R Z7741 u108 108),(R u20 Z995 20)⟩,⟨Z1760,(R Z5182 u127 127),Z1760,Z1760⟩,⟨Z2575,Z5988,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),Z4013,Z6876,(R u65 Z440 65)⟩,⟨Z1175,(R Z4836 u126 126),Z1175,Z1175⟩,⟨Z1937,Z5437,Z1937,Z1937⟩,⟨(R u120 Z2878 120),Z6140,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z556,Z4215,Z7310,Z556⟩,⟨Z1357,Z4956,Z1357,Z1357⟩,⟨(R Z2186 u108 108),(R (R Z5579 u112 112) u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3318,Z6356,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,Z6366,(R u1 Z5 1)⟩,⟨Z561,(R (R Z4223 u39 39) u103 103),Z7315,Z561⟩,⟨Z1368,(R Z4961 u112 112),Z1368,Z1368⟩,⟨Z2196,(R Z5593 u112 112),Z2196,Z2196⟩⟩,⟨⟨(R u65 Z130 65),Z3593,Z6500,(R u65 Z130 65)⟩,⟨(R u16 Z782 16),(R Z4520 u96 96),Z7555,(R u16 Z782 16)⟩,⟨(R u93 Z1494 93),Z5064,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R (R Z5741 u96 96) u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z321,Z3800,Z6664,Z321⟩,⟨(R u20 Z1000 20),(R (R Z4731 u126 126) u127 127),Z7770,(R u20 Z1000 20)⟩,⟨(R Z1786 u39 39),(R Z5211 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2586 49),Z5998,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z459,(R (R Z4020 u39 39) u103 103),Z6946,Z459⟩,⟨Z1186,Z4843,Z1186,Z1186⟩,⟨Z1947,Z5448,Z1947,Z1947⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6150,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,Z6394,(R u65 Z26 65)⟩,⟨(R u16 Z577 16),Z4330,Z7492,(R u16 Z577 16)⟩,⟨Z1394,(R (R Z4983 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2241,(R (R (R Z5627 u39 39) u103 103) u112 112),Z2241,Z2241⟩⟩,⟨⟨(R Z190 u84 84),Z3642,Z6538,(R Z190 u84 84)⟩,⟨(R u16 Z798 16),Z4556,Z7585,(R u16 Z798 16)⟩,⟨(R u29 Z1510 29),Z5106,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u16 Z2453 16),(R (R (R Z5791 u39 39) u103 103) u112 112),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z351 u103 103),Z3854,(R Z6741 u108 108),(R Z351 u103 103)⟩,⟨(R u93 Z1070 93),Z4755,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R Z5247 u96 96),Z1821,Z1821⟩,⟨Z2626,Z6034,Z2626,Z2626⟩⟩,⟨⟨Z495,Z4074,Z7054,Z495⟩,⟨Z1209,Z4870,Z1209,Z1209⟩,⟨Z1975,Z5475,Z1975,Z1975⟩,⟨(R Z2970 u60 60),Z6198,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z61,Z3451,Z6428,Z61⟩,⟨(R (R Z616 u80 80) u108 108),(R Z4379 u96 96),Z7510,(R (R Z616 u80 80) u108 108)⟩,⟨(R u20 Z1418 20),(R (R (R Z5004 u39 39) u96 96) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2297 45),Z5666,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z261,Z3708,(R Z6576 u108 108),Z261⟩,⟨Z908,Z4596,Z7640,Z908⟩,⟨(R u93 Z1591 93),(R Z5136 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z5827 u39 39) u103 103) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3882,(R Z6811 u108 108),(R u16 Z367 16)⟩,⟨Z1121,Z4777,Z1121,Z1121⟩,⟨Z1837,(R (R Z5277 u39 39) u103 103),Z1837,Z1837⟩,⟨Z2742,Z6070,Z2742,Z2742⟩⟩,⟨⟨Z512,Z4122,Z7137,Z512⟩,⟨(R u93 Z1292 93),Z4906,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z5525,Z2083,Z2083⟩,⟨(R u124 Z3035 124),Z6246,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,Z6464,(R u1 Z92 1)⟩,⟨(R Z719 u80 80),Z4442,Z7534,(R Z719 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5028 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),(R (R Z5712 u96 96) u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z286,Z3739,Z6614,Z286⟩,⟨Z980,(R (R (R Z4643 u39 39) u103 103) u126 126),Z7688,Z980⟩,⟨Z1733,(R Z5163 u126 126),Z1733,Z1733⟩,⟨(R u49 Z2532 49),Z5962,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z395,Z3991,Z6839,Z395⟩,⟨Z1144,Z4817,Z1144,Z1144⟩,⟨(R Z1869 u108 108),(R (R Z5305 u112 112) u126 126),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6118,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z542,Z4194,Z7207,Z542⟩,⟨Z1341,Z4927,Z1341,Z1341⟩,⟨Z2159,(R Z5558 u127 127),Z2159,Z2159⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6280,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3333,Z6371,(R u1 Z11 1)⟩,⟨Z565,(R Z4234 u112 112),Z7320,Z565⟩,⟨Z1376,(R Z4968 u96 96),Z1376,Z1376⟩,⟨Z2209,(R Z5602 u96 96),Z2209,Z2209⟩⟩,⟨⟨(R u20 Z160 20),Z3613,(R Z6506 u108 108),(R u20 Z160 20)⟩,⟨(R u16 Z786 16),(R Z4526 u96 96),Z7568,(R u16 Z786 16)⟩,⟨(R u93 Z1498 93),(R Z5071 u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z5752 u96 96) u126 126) u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3814,Z6676,(R Z326 u39 39)⟩,⟨(R u20 Z1004 20),Z4739,Z7808,(R u20 Z1004 20)⟩,⟨(R Z1791 u39 39),(R Z5217 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),Z6006,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z475,Z4027,Z6950,Z475⟩,⟨Z1195,(R Z4849 u96 96),Z1195,Z1195⟩,⟨Z1954,(R Z5457 u96 96),Z1954,Z1954⟩,⟨(R u120 Z2889 120),Z6162,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,Z6404,(R u65 Z31 65)⟩,⟨(R u16 Z582 16),(R (R Z4338 u39 39) u103 103),Z7496,(R u16 Z582 16)⟩,⟨Z1403,(R Z4989 u126 126),Z1403,Z1403⟩,⟨Z2247,(R Z5633 u112 112),Z2247,Z2247⟩⟩,⟨⟨Z194,Z3649,(R Z6544 u108 108),Z194⟩,⟨Z830,Z4562,Z7607,Z830⟩,⟨(R (R Z1552 u96 96) u126 126),(R Z5113 u126 126),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u49 Z2492 49),(R Z5797 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3861,Z6793,(R u16 Z355 16)⟩,⟨(R u93 Z1083 93),(R (R Z4760 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5252,Z1825,Z1825⟩,⟨(R u120 Z2660 120),Z6047,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z499,Z4083,Z7085,Z499⟩,⟨(R u20 Z1218 20),(R (R Z4876 u39 39) u103 103),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2045,(R (R (R Z5483 u39 39) u103 103) u112 112),Z2045,Z2045⟩,⟨(R u124 Z2987 124),(R Z6206 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,Z6436,(R u65 Z65 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4392 u39 39) u103 103),(R Z7515 u108 108),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1425,(R (R Z5010 u96 96) u126 126),Z1425,Z1425⟩,⟨(R u45 Z2303 45),(R Z5675 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z267,Z3718,Z6584,Z267⟩,⟨(R Z930 u84 84),(R Z4615 u126 126),(R Z7645 u108 108),(R Z930 u84 84)⟩,⟨(R Z1628 u64 64),(R (R (R Z5140 u39 39) u96 96) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2515 113),(R Z5838 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3886,Z6818,(R u16 Z371 16)⟩,⟨Z1131,(R Z4783 u127 127),Z1131,Z1131⟩,⟨Z1848,(R Z5284 u127 127),Z1848,Z1848⟩,⟨(R Z2755 u56 56),Z6078,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z525,Z4138,Z7146,Z525⟩,⟨Z1315,Z4911,Z1315,Z1315⟩,⟨(R u109 Z2116 109),(R Z5533 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3080 124),Z6256,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3536,Z6472,(R u1 Z102 1)⟩,⟨Z724,(R Z4470 u96 96),Z7540,Z724⟩,⟨(R u29 Z1480 29),(R (R (R Z5034 u39 39) u103 103) u126 126),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2325 109),(R (R Z5720 u96 96) u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z290,Z3759,Z6624,Z290⟩,⟨(R Z986 u84 84),Z4650,Z7706,(R Z986 u84 84)⟩,⟨Z1749,(R (R (R Z5167 u39 39) u103 103) u112 112),Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z5974,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z402,Z4002,Z6848,Z402⟩,⟨Z1148,(R Z4825 u127 127),Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R (R Z5423 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6126,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z546,Z4203,Z7215,Z546⟩,⟨Z1348,(R Z4932 u112 112),Z1348,Z1348⟩,⟨Z2171,(R (R (R Z5564 u39 39) u103 103) u126 126),Z2171,Z2171⟩,⟨(R Z3181 u64 64),Z6349,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z6377,(R u1 Z18 1)⟩,⟨Z569,(R Z4247 u126 126),Z7364,Z569⟩,⟨Z1382,Z4972,Z1382,Z1382⟩,⟨Z2229,Z5608,Z2229,Z2229⟩⟩,⟨⟨Z174,Z3619,Z6514,Z174⟩,⟨(R u16 Z790 16),(R (R Z4534 u96 96) u112 112),Z7572,(R u16 Z790 16)⟩,⟨(R u29 Z1502 29),(R Z5091 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),(R (R (R Z5763 u39 39) u103 103) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z332,Z3823,Z6684,Z332⟩,⟨(R u20 Z1008 20),Z4744,Z7835,(R u20 Z1008 20)⟩,⟨(R Z1812 u103 103),Z5229,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z6014,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z482,(R Z4047 u127 127),Z6959,Z482⟩,⟨Z1199,(R Z4853 u96 96),Z1199,Z1199⟩,⟨Z1963,(R (R Z5463 u96 96) u127 127),Z1963,Z1963⟩,⟨(R u113 Z2933 113),Z6180,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,Z6412,(R u1 Z37 1)⟩,⟨Z593,Z4346,Z7502,Z593⟩,⟨Z1409,Z4993,Z1409,Z1409⟩,⟨Z2255,(R Z5654 u96 96),Z2255,Z2255⟩⟩,⟨⟨(R u65 Z221 65),Z3675,Z6552,(R u65 Z221 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4568,Z7625,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5119 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2498 49),(R Z5806 u127 127),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z359,Z3874,(R Z6799 u108 108),Z359⟩,⟨Z1108,(R Z4767 u127 127),Z1108,Z1108⟩,⟨Z1829,(R (R (R Z5260 u39 39) u96 96) u103 103),Z1829,Z1829⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6054,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z503,(R (R Z4092 u39 39) u103 103),Z7089,Z503⟩,⟨(R u120 Z1243 120),(R (R (R Z4882 u39 39) u103 103) u127 127),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z5494 u112 112),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z3012,Z6214,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3470,Z6444,(R u65 Z69 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4422,Z7522,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1442,Z5014,Z1442,Z1442⟩,⟨(R u109 Z2313 109),(R (R (R Z5685 u39 39) u103 103) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z273,Z3726,Z6594,Z273⟩,⟨Z934,(R (R Z4625 u39 39) u103 103),(R Z7660 u108 108),Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5147 u96 96) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R (R Z5846 u112 112) u127 127),Z2522,Z2522⟩⟩,⟨⟨Z380,Z3975,(R Z6822 u108 108),Z380⟩,⟨Z1135,(R Z4802 u96 96),Z1135,Z1135⟩,⟨Z1856,(R (R (R Z5290 u39 39) u103 103) u126 126),Z1856,Z1856⟩,⟨(R u120 Z2772 120),Z6088,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z533,(R (R Z4158 u39 39) u103 103),Z7158,Z533⟩,⟨Z1323,Z4915,Z1323,Z1323⟩,⟨Z2136,(R (R Z5541 u96 96) u127 127),Z2136,Z2136⟩,⟨(R u124 Z3087 124),Z6264,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,Z6480,(R u65 Z116 65)⟩,⟨(R Z772 u80 80),Z4486,Z7544,(R Z772 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5045 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z295,Z3765,(R Z6636 u108 108),Z295⟩,⟨(R u20 Z992 20),(R Z4671 u127 127),Z7725,(R u20 Z992 20)⟩,⟨Z1753,(R Z5176 u126 126),Z1753,Z1753⟩,⟨(R u113 Z2557 113),Z5982,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z406,Z4010,Z6857,Z406⟩,⟨Z1167,(R (R Z4830 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1927,Z5434,Z1927,Z1927⟩,⟨(R u128 (R u120 Z2875 120) 128),Z6134,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z551,(R Z4211 u96 96),Z7307,Z551⟩,⟨Z1354,Z4953,Z1354,Z1354⟩,⟨(R Z2183 u108 108),(R Z5571 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3235 u64 64),Z6353,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z6382,(R u65 Z22 65)⟩,⟨Z573,Z4318,Z7390,Z573⟩,⟨Z1386,(R Z4978 u127 127),Z1386,Z1386⟩,⟨(R Z2237 u108 108),(R (R Z5617 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z182,Z3635,Z6524,Z182⟩,⟨(R u16 Z794 16),(R (R Z4550 u96 96) u127 127),Z7580,(R u16 Z794 16)⟩,⟨(R u29 Z1506 29),(R Z5097 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2398 45),(R Z5774 u112 112),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z347,Z3847,Z6719,Z347⟩,⟨Z1042,(R Z4750 u127 127),Z1042,Z1042⟩,⟨(R Z1817 u103 103),Z5238,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z6022,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z488,Z4055,Z6987,Z488⟩,⟨Z1203,(R (R Z4860 u39 39) u103 103),Z1203,Z1203⟩,⟨Z1971,Z5467,Z1971,Z1971⟩,⟨Z2953,Z6188,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3422,Z6420,(R u1 Z41 1)⟩,⟨(R Z612 u80 80),(R Z4362 u126 126),Z7506,(R Z612 u80 80)⟩,⟨Z1413,(R Z5000 u126 126),Z1413,Z1413⟩,⟨(R Z2265 u60 60),(R (R Z5658 u96 96) u112 112),(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3691,Z6564,(R u65 Z233 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4590 u39 39) u103 103),(R Z7636 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5129,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z5818 u39 39) u103 103) u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z363,Z3878,Z6806,Z363⟩,⟨Z1117,Z4772,Z1117,Z1117⟩,⟨Z1833,(R (R Z5267 u96 96) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2719 113),Z6062,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z508,(R Z4102 u112 112),(R Z7100 u108 108),Z508⟩,⟨(R u29 Z1261 29),(R (R Z4896 u112 112) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2069,(R (R Z5513 u39 39) u103 103),Z2069,Z2069⟩,⟨(R u124 Z3028 124),Z6238,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z6456,Z88⟩,⟨(R u16 Z684 16),Z4434,Z7529,(R u16 Z684 16)⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z5021 u39 39) u103 103),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u109 Z2317 109),(R Z5697 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z281,Z3732,Z6606,Z281⟩,⟨(R u20 Z943 20),(R (R (R Z4631 u39 39) u103 103) u112 112),Z7673,(R u20 Z943 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5152 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R (R (R Z5868 u112 112) u126 126) u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z386,Z3982,Z6830,Z386⟩,⟨Z1140,(R Z4808 u112 112),Z1140,Z1140⟩,⟨(R Z1865 u108 108),(R Z5296 u126 126),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,Z6102,Z2787,Z2787⟩⟩,⟨⟨Z537,Z4168,Z7203,Z537⟩,⟨Z1330,Z4922,Z1330,Z1330⟩,⟨Z2152,(R (R Z5551 u39 39) u103 103),Z2152,Z2152⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6272,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,Z6488,(R u65 Z126 65)⟩,⟨(R u16 Z778 16),(R Z4507 u126 126),(R Z7549 u108 108),(R u16 Z778 16)⟩,⟨(R u93 Z1490 93),Z5058,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R (R Z5733 u96 96) u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z299,Z3794,Z6654,Z299⟩,⟨(R u20 Z996 20),(R (R Z4702 u112 112) u126 126),Z7742,(R u20 Z996 20)⟩,⟨Z1761,(R (R Z5185 u112 112) u126 126),Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z5990,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4015,Z6887,(R u65 Z441 65)⟩,⟨Z1179,(R Z4837 u127 127),Z1179,Z1179⟩,⟨Z1940,(R Z5438 u112 112),Z1940,Z1940⟩,⟨(R u120 Z2879 120),(R Z6142 u108 108),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z557,Z4218,Z7311,Z557⟩,⟨Z1358,Z4957,Z1358,Z1358⟩,⟨Z2187,(R (R Z5580 u112 112) u127 127),Z2187,Z2187⟩,⟨Z3319,Z6358,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,Z6368,(R u1 Z6 1)⟩,⟨Z562,(R (R Z4224 u39 39) u103 103),Z7316,Z562⟩,⟨Z1369,(R Z4964 u126 126),Z1369,Z1369⟩,⟨Z2197,(R Z5597 u127 127),Z2197,Z2197⟩⟩,⟨⟨Z139,Z3594,Z6502,Z139⟩,⟨(R u16 Z783 16),(R (R (R Z4522 u39 39) u96 96) u103 103),Z7557,(R u16 Z783 16)⟩,⟨(R u93 Z1495 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),(R (R Z5742 u96 96) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3810,Z6666,(R Z322 u39 39)⟩,⟨(R u20 Z1001 20),Z4733,(R Z7776 u108 108),(R u20 Z1001 20)⟩,⟨(R Z1787 u39 39),Z5213,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),Z6000,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z462,Z4023,Z6947,Z462⟩,⟨Z1187,(R Z4844 u112 112),Z1187,Z1187⟩,⟨Z1949,(R Z5449 u112 112),Z1949,Z1949⟩,⟨(R u128 (R u120 Z2884 120) 128),Z6152,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3378,Z6396,(R u65 Z27 65)⟩,⟨(R u16 Z578 16),Z4333,Z7493,(R u16 Z578 16)⟩,⟨Z1395,Z4984,Z1395,Z1395⟩,⟨Z2243,(R (R (R Z5630 u39 39) u103 103) u126 126),Z2243,Z2243⟩⟩,⟨⟨(R Z191 u84 84),Z3644,Z6540,(R Z191 u84 84)⟩,⟨(R u16 Z799 16),(R (R Z4557 u39 39) u103 103),Z7591,(R u16 Z799 16)⟩,⟨(R u93 Z1531 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z5794 u39 39) u103 103) u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z352 u103 103),Z3855,Z6753,(R Z352 u103 103)⟩,⟨(R u93 Z1076 93),Z4756,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5249,Z1822,Z1822⟩,⟨Z2628,Z6036,Z2628,Z2628⟩⟩,⟨⟨Z496,(R Z4078 u96 96),Z7082,Z496⟩,⟨(R u20 Z1212 20),(R Z4871 u112 112),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1976,(R Z5476 u112 112),Z1976,Z1976⟩,⟨(R u124 Z2975 124),Z6200,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,Z6430,(R u65 Z62 65)⟩,⟨(R (R Z617 u80 80) u108 108),Z4382,Z7512,(R (R Z617 u80 80) u108 108)⟩,⟨Z1419,(R Z5005 u96 96),Z1419,Z1419⟩,⟨(R u45 Z2299 45),(R Z5667 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z262,Z3710,Z6578,Z262⟩,⟨Z926,Z4598,Z7641,Z926⟩,⟨(R u93 Z1593 93),(R Z5137 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),(R (R (R (R Z5830 u39 39) u103 103) u112 112) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3883,Z6812,(R u16 Z368 16)⟩,⟨Z1122,Z4778,Z1122,Z1122⟩,⟨Z1838,Z5278,Z1838,Z1838⟩,⟨Z2743,Z6072,Z2743,Z2743⟩⟩,⟨⟨Z513,Z4124,(R Z7138 u108 108),Z513⟩,⟨(R u93 Z1293 93),Z4908,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z5526,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3041,Z6248,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,(R Z6466 u108 108),(R u1 Z99 1)⟩,⟨(R Z720 u80 80),(R Z4450 u112 112),Z7535,(R Z720 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z5029 u39 39) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z287,Z3741,Z6616,Z287⟩,⟨(R Z983 u84 84),(R (R (R Z4647 u39 39) u103 103) u127 127),Z7689,(R Z983 u84 84)⟩,⟨Z1734,(R Z5164 u127 127),Z1734,Z1734⟩,⟨(R u113 Z2549 113),Z5964,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z398,Z3994,Z6840,Z398⟩,⟨Z1145,(R (R Z4818 u39 39) u103 103),Z1145,Z1145⟩,⟨(R Z1870 u108 108),(R (R Z5306 u112 112) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2867 120),Z6120,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z543,Z4195,(R Z7208 u108 108),Z543⟩,⟨Z1344,Z4928,Z1344,Z1344⟩,⟨Z2161,(R (R Z5559 u39 39) u103 103),Z2161,Z2161⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6284,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3334,Z6372,(R u1 Z12 1)⟩,⟨(R u16 Z566 16),(R Z4235 u112 112),Z7337,(R u16 Z566 16)⟩,⟨Z1377,Z4969,Z1377,Z1377⟩,⟨Z2210,(R (R Z5603 u96 96) u112 112),Z2210,Z2210⟩⟩,⟨⟨(R u20 Z161 20),Z3614,(R Z6508 u108 108),(R u20 Z161 20)⟩,⟨(R u16 Z787 16),(R Z4527 u96 96),Z7569,(R u16 Z787 16)⟩,⟨(R u93 Z1499 93),Z5088,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2381 u112 112) u126 126),(R (R Z5753 u39 39) u103 103),(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩⟩,⟨⟨Z328,Z3816,Z6678,Z328⟩,⟨(R u20 Z1005 20),(R Z4740 u96 96),Z7810,(R u20 Z1005 20)⟩,⟨Z1799,Z5223,Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z6008,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z478,(R Z4030 u112 112),Z6951,Z478⟩,⟨Z1196,(R Z4850 u96 96),Z1196,Z1196⟩,⟨Z1956,(R Z5458 u96 96),Z1956,Z1956⟩,⟨Z2893,Z6164,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,Z6406,(R u65 Z34 65)⟩,⟨(R u16 Z583 16),(R (R Z4339 u39 39) u103 103),Z7498,(R u16 Z583 16)⟩,⟨Z1406,(R Z4990 u127 127),Z1406,Z1406⟩,⟨Z2249,(R Z5638 u112 112),Z2249,Z2249⟩⟩,⟨⟨(R u1 Z195 1),Z3651,Z6546,(R u1 Z195 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4563,(R Z7612 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R Z5114 u127 127),Z1553,Z1553⟩,⟨(R u49 Z2493 49),(R Z5800 u126 126),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z356,Z3866,Z6794,Z356⟩,⟨Z1091,Z4761,Z1091,Z1091⟩,⟨Z1826,(R Z5253 u112 112),Z1826,Z1826⟩,⟨(R u124 Z2662 124),Z6048,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z500,Z4088,Z7086,Z500⟩,⟨Z1230,(R (R Z4877 u39 39) u103 103),Z1230,Z1230⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R (R Z5487 u39 39) u103 103) u127 127),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u124 Z2988 124),(R Z6208 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,Z6438,(R u65 Z66 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4402 u112 112),Z7516,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u20 Z1427 20),(R (R Z5011 u96 96) u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2306 45),(R (R Z5680 u39 39) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z268,Z3719,Z6586,Z268⟩,⟨(R Z931 u84 84),(R Z4619 u127 127),Z7646,(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5142 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z5841 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z372,Z3915,Z6819,Z372⟩,⟨Z1132,Z4799,Z1132,Z1132⟩,⟨Z1850,(R (R Z5285 u39 39) u103 103),Z1850,Z1850⟩,⟨(R Z2757 u56 56),Z6080,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z528,(R Z4146 u96 96),Z7147,Z528⟩,⟨Z1316,Z4912,Z1316,Z1316⟩,⟨(R u109 Z2121 109),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3082 124),Z6258,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3538,Z6474,(R u1 Z103 1)⟩,⟨(R u16 Z729 16),(R Z4471 u96 96),Z7541,(R u16 Z729 16)⟩,⟨(R u29 Z1483 29),(R (R (R Z5035 u39 39) u103 103) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R (R Z5724 u96 96) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z291,Z3761,(R Z6630 u108 108),Z291⟩,⟨Z988,Z4652,Z7707,Z988⟩,⟨Z1750,(R (R (R Z5170 u39 39) u103 103) u126 126),Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z5976,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4006 u96 96),(R Z6849 u108 108),(R Z403 u80 80)⟩,⟨Z1154,Z4826,Z1154,Z1154⟩,⟨(R Z1920 u103 103),(R Z5426 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2872 120),Z6128,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z547,Z4206,Z7232,Z547⟩,⟨Z1349,(R Z4935 u126 126),Z1349,Z1349⟩,⟨Z2179,(R (R (R Z5565 u39 39) u103 103) u127 127),Z2179,Z2179⟩,⟨(R Z3182 u64 64),Z6350,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z6378,(R u65 Z19 65)⟩,⟨(R u16 Z570 16),(R Z4251 u127 127),(R Z7370 u108 108),(R u16 Z570 16)⟩,⟨Z1383,Z4973,Z1383,Z1383⟩,⟨Z2232,(R (R Z5609 u39 39) u103 103),Z2232,Z2232⟩⟩,⟨⟨Z176,Z3620,Z6516,Z176⟩,⟨(R u16 Z791 16),(R (R Z4535 u96 96) u112 112),Z7575,(R u16 Z791 16)⟩,⟨(R u29 Z1503 29),Z5093,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R (R (R Z5766 u39 39) u103 103) u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z334,Z3824,Z6692,Z334⟩,⟨(R u20 Z1009 20),Z4745,Z7844,(R u20 Z1009 20)⟩,⟨(R Z1813 u103 103),(R Z5230 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),Z6016,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z483,Z4050,Z6963,Z483⟩,⟨Z1200,(R (R Z4854 u96 96) u112 112),Z1200,Z1200⟩,⟨Z1966,Z5464,Z1966,Z1966⟩,⟨Z2942,Z6182,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,Z6414,(R u1 Z38 1)⟩,⟨Z594,(R Z4350 u112 112),Z7503,Z594⟩,⟨Z1410,(R (R Z4994 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2257,(R (R (R Z5655 u39 39) u96 96) u103 103),Z2257,Z2257⟩⟩,⟨⟨(R u65 Z226 65),Z3677,Z6556,(R u65 Z226 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4586 u127 127),Z7633,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z5120,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2502 49),(R (R Z5809 u112 112) u126 126),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z360,Z3875,Z6800,Z360⟩,⟨Z1111,Z4769,Z1111,Z1111⟩,⟨Z1830,(R Z5261 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2682 49),Z6056,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z504,Z4094,Z7090,Z504⟩,⟨(R (R Z1248 u84 84) u96 96),(R Z4884 u112 112),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z5498 u127 127),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z3017,Z6216,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3471,Z6450,(R u65 Z70 65)⟩,⟨Z671,(R Z4426 u96 96),Z7523,Z671⟩,⟨(R u124 Z1443 124),Z5015,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2314 109),Z5687,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z275,Z3727,Z6596,Z275⟩,⟨Z936,(R (R Z4627 u39 39) u103 103),Z7661,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5148,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z5852 u126 126) u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z382,Z3978,Z6823,Z382⟩,⟨Z1137,Z4803,Z1137,Z1137⟩,⟨Z1857,(R (R (R Z5291 u39 39) u103 103) u127 127),Z1857,Z1857⟩,⟨(R u120 Z2773 120),Z6090,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z534,(R (R Z4159 u39 39) u103 103),Z7165,Z534⟩,⟨Z1327,(R Z4916 u112 112),Z1327,Z1327⟩,⟨Z2138,Z5542,Z2138,Z2138⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6266 u108 108),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,Z6482,(R u65 Z117 65)⟩,⟨(R Z773 u80 80),Z4487,(R Z7546 u108 108),(R Z773 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5049 u112 112) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R (R (R (R Z5730 u39 39) u96 96) u103 103) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z296,Z3767,(R Z6640 u108 108),Z296⟩,⟨(R u20 Z993 20),(R Z4674 u112 112),(R Z7734 u108 108),(R u20 Z993 20)⟩,⟨Z1756,(R Z5178 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z5984,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4011,(R Z6863 u108 108),(R u1 Z408 1)⟩,⟨Z1169,Z4831,Z1169,Z1169⟩,⟨Z1930,(R (R Z5435 u39 39) u103 103),Z1930,Z1930⟩,⟨(R u120 Z2876 120),Z6136,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z554,(R Z4212 u96 96),Z7308,Z554⟩,⟨Z1355,Z4954,Z1355,Z1355⟩,⟨(R Z2184 u108 108),(R Z5572 u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3237,Z6354,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,Z6384,(R u65 Z23 65)⟩,⟨Z574,Z4319,Z7489,Z574⟩,⟨Z1388,Z4979,Z1388,Z1388⟩,⟨(R Z2238 u108 108),(R Z5620 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z185,Z3637,Z6528,Z185⟩,⟨(R u16 Z795 16),(R (R Z4551 u96 96) u127 127),(R Z7581 u108 108),(R u16 Z795 16)⟩,⟨(R u29 Z1507 29),(R Z5100 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),(R (R Z5781 u112 112) u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z348 u103 103),Z3848,Z6720,(R Z348 u103 103)⟩,⟨(R u29 Z1044 29),Z4751,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,(R (R Z5239 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6024,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z489,Z4056,Z7012,Z489⟩,⟨Z1204,Z4862,Z1204,Z1204⟩,⟨Z1972,(R Z5471 u126 126),Z1972,Z1972⟩,⟨Z2964,Z6192,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3424,(R Z6422 u108 108),(R u1 Z42 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R Z4367 u127 127),Z7507,(R (R Z613 u80 80) u108 108)⟩,⟨Z1414,(R Z5001 u127 127),Z1414,Z1414⟩,⟨(R Z2266 u60 60),(R (R Z5661 u96 96) u126 126),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z244,Z3692,Z6570,Z244⟩,⟨Z883,(R (R Z4591 u39 39) u103 103),Z7637,Z883⟩,⟨(R u29 Z1568 29),(R (R Z5130 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z5822 u39 39) u103 103) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3879,Z6807,(R u16 Z364 16)⟩,⟨Z1118,(R Z4773 u96 96),Z1118,Z1118⟩,⟨Z1834,(R (R Z5269 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z6064,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z509,(R Z4103 u112 112),Z7104,Z509⟩,⟨(R u93 Z1281 93),(R (R Z4897 u112 112) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 Z2072 120),(R Z5516 u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z3029 124),Z6240,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,Z6458,(R u1 Z89 1)⟩,⟨Z696,Z4435,Z7531,Z696⟩,⟨(R u29 Z1470 29),Z5022,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R (R Z5700 u112 112) u126 126),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z282,Z3733,Z6608,Z282⟩,⟨Z954,(R (R (R Z4632 u39 39) u103 103) u112 112),Z7675,Z954⟩,⟨Z1712,(R (R Z5157 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z5954,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z389,Z3983,Z6831,Z389⟩,⟨Z1141,(R Z4811 u126 126),Z1141,Z1141⟩,⟨(R Z1866 u108 108),(R Z5298 u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6106,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z538,(R Z4170 u112 112),Z7204,Z538⟩,⟨Z1333,Z4923,Z1333,Z1333⟩,⟨Z2156,Z5552,Z2156,Z2156⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6274,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,Z6494,(R u65 Z127 65)⟩,⟨(R u16 Z779 16),(R Z4515 u96 96),(R Z7550 u108 108),(R u16 Z779 16)⟩,⟨(R u93 Z1491 93),Z5059,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),(R (R Z5736 u96 96) u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z300,Z3795,Z6656,Z300⟩,⟨(R u20 Z997 20),(R (R Z4703 u112 112) u126 126),(R Z7748 u108 108),(R u20 Z997 20)⟩,⟨Z1762,(R (R Z5186 u112 112) u127 127),Z1762,Z1762⟩,⟨(R u49 Z2577 49),Z5992,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4016,Z6893,(R u65 Z446 65)⟩,⟨Z1180,(R Z4838 u96 96),Z1180,Z1180⟩,⟨Z1943,(R Z5441 u126 126),Z1943,Z1943⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z6144 u108 108),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z558,Z4219,Z7312,Z558⟩,⟨Z1359,(R (R Z4958 u39 39) u103 103),Z1359,Z1359⟩,⟨(R Z2188 u108 108),(R (R Z5586 u126 126) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3320,Z6360,Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40929 ok40929)
