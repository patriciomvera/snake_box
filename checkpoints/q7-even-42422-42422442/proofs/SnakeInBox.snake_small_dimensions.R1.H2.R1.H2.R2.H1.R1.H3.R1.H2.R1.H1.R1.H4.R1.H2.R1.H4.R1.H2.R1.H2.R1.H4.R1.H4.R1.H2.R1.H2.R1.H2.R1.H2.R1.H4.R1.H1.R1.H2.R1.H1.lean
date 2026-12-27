import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s21623 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864780748853870616) (lf 90117) (lf 90117)) (node (lf 101165338624136) (lf 738675560167014408) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564735) (lf 738667307118886924) (lf 1564735) (lf 1564735)) (lf 7047274535)) (node (node (lf 79791760533807327459983364) (lf 8264843985735028801552) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 1044920335634071572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 738672804677025814) (lf 57729259986953) (lf 57729259986953)) (lf 134706416615604)) (node (node (lf 10671480971) (lf 864774699795087384) (lf 10671480971) (lf 10671480971)) (node (lf 91277957943850287122169894) (lf 107762541953072) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135043605) (lf 7305658340891777351716) (lf 64327135043605) (lf 64327135043605)) (lf 3211529)) (node (node (lf 99516339658901) (lf 94566456721452) (lf 99516339658901) (lf 99516339658901)) (node (lf 100617327796375) (lf 135250333057104) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 134148203872304) (lf 6510321693) (lf 6510321693)) (lf 3195205))) (node (node (node (lf 1089541) (lf 900806791725080606) (lf 1089541) (lf 1089541)) (node (lf 990895282651873428) (lf 1130531058946473992) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543153) (lf 6051198666989325418510) (lf 4362543153) (lf 4362543153)) (lf 860263)) (node (node (lf 11476787339) (lf 8264961079325340647440) (lf 11476787339) (lf 11476787339)) (node (lf 7046897703) (lf 10402267168) (lf 7046897703) (lf 7046897703)) (node (lf 110514207752328) (lf 747680004737122326) (lf 110514207752328) (lf 110514207752328)) (lf 974965)) (node (node (lf 18143082815497) (lf 7895981168451274506268) (lf 18143082815497) (lf 18143082815497)) (node (lf 3288702993) (lf 882806692436803640) (lf 3288702993) (lf 3288702993)) (node (lf 135804116066455) (lf 7231952429390097743908) (lf 135804116066455) (lf 135804116066455)) (lf 3211543)) (node (node (lf 30238650343447) (lf 95665968349230) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543157) (lf 1130538762238869612) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 9076843028238220197958) (lf 1843423) (lf 1843423)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 1008918479804039244) (lf 13221601413) (lf 13221601413)) (node (lf 18144022437905) (lf 882790748511567884) (lf 18144022437905) (lf 18144022437905)) (node (lf 97926681115941660810297348) (lf 738668409583337486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1067481769849749676)) (node (node (lf 95118293049483) (lf 7896161305839299887120) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154468875) (lf 891802896575283236) (lf 3154468875) (lf 3154468875)) (node (lf 1062962225558880396) (lf 828752495148040224) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 860217)) (node (node (lf 79724123619464) (lf 85770363699228) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568007182266614972436) (lf 138001863278660) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510288981) (lf 9076689887159191650340) (lf 6510288981) (lf 6510288981)) (lf 3490079)) (node (node (lf 118209782145171) (lf 100064014860342) (lf 118209782145171) (lf 118209782145171)) (node (lf 417835) (lf 738665108900970504) (lf 417835) (lf 417835)) (lf 843877) (lf 3342701))) (node (node (node (lf 9597689991) (lf 5756068777307456864272) (lf 9597689991) (lf 9597689991)) (node (lf 87046201075363972919787536) (lf 137998239399950) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736550504384708614) (lf 9076861011850404134926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7986913395)) (node (node (lf 1171471) (lf 8264852997332330070040) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 891803996086911014) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750363153) (lf 130849266073632) (lf 53331750363153) (lf 53331750363153)) (lf 1024097)) (node (node (lf 46731190509587) (lf 1008893186271871006) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 1130531063107223622) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 91265371078694) (lf 2056413) (lf 2056413)) (lf 3391797)) (node (node (lf 48929945346057) (lf 8265105227498765598796) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056347) (lf 891787498379329544) (lf 2056347) (lf 2056347)) (lf 7315693605) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870333587488792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 137997836484616) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 1107962482066194444) (lf 4228309023) (lf 4228309023)) (lf 6912794663)) (node (node (lf 110510650499205) (lf 7084261372214724771856) (lf 110510650499205) (lf 110510650499205)) (node (lf 819750800901554310) (lf 85222217744406) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745221) (lf 82468741054486) (lf 57730333745221) (lf 57730333745221)) (lf 2023543)) (node (node (lf 11745353871) (lf 918817895189413912) (lf 11745353871) (lf 11745353871)) (node (lf 131404458746023) (lf 10402529328) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098999269653364932) (lf 8707610890496253411364) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244301)) (node (node (lf 117110136316053) (lf 819750798149206062) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 138004547862616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369885) (lf 1108015258624950320) (lf 8389369885) (lf 8389369885)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 918828892922937388) (lf 4630585349) (lf 4630585349)) (node (lf 86440483642843358226989070) (lf 1130537656016338952) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 106115624304824) (lf 8781325797102559870990) (lf 106115624304824) (lf 106115624304824)) (lf 128108541542600)) (node (node (lf 24740957888523) (lf 8265006115321614434320) (lf 24740957888523) (lf 24740957888523)) (node (lf 7046832165) (lf 10402529312) (lf 7046832165) (lf 7046832165)) (node (lf 13758980235) (lf 1098960780235505686) (lf 13758980235) (lf 13758980235)) (lf 974937)) (node (node (lf 44532435656717) (lf 783712105391308828) (lf 44532435656717) (lf 44532435656717)) (node (lf 7717953587) (lf 138001057972280) (lf 7717953587) (lf 7717953587)) (node (lf 1108003719927611542) (lf 8560118002699601379364) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3408153)) (node (node (lf 84022336846697872777953286) (lf 8265096207105371308084) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532537) (lf 630578717843881992) (lf 532537) (lf 532537)) (node (lf 1826975) (lf 1108015258624950352) (lf 1826975) (lf 1826975)) (lf 3277145))) (node (node (node (lf 7231862348606289805445) (lf 1008923975214694486) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53330676293663) (lf 137998105182220) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111478853765) (lf 9076536752677232869390) (lf 117111478853765) (lf 117111478853765)) (lf 1958123)) (node (node (lf 95118293082253) (lf 1008885489690476560) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772000427) (lf 90170356072484) (lf 15772000427) (lf 15772000427)) (node (lf 13624729743) (lf 90165859352608) (lf 13624729743) (lf 13624729743)) (lf 1040507)) (node (node (lf 9731932296) (lf 6715425577628246376478) (lf 9731932296) (lf 9731932296)) (node (lf 103916265447589) (lf 1130531062973005892) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288969) (lf 1071946878650286116) (lf 6510288969) (lf 6510288969)) (lf 3227943)) (node (node (lf 7895918115861830975622) (lf 1008911877969543232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 747672308155727880) (lf 1548459) (lf 1548459)) (lf 1892581) (lf 3342703))) (node (node (node (lf 10134610055) (lf 7084234350616960499728) (lf 10134610055) (lf 10134610055)) (node (lf 1368227) (lf 85222083526676) (lf 1368227) (lf 1368227)) (node (lf 14430036103) (lf 81367081943060) (lf 14430036103) (lf 14430036103)) (lf 16577880243)) (node (node (lf 9961448974183116652550) (lf 7895981166252251250712) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130303739076749) (lf 91269867700262) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513262256791060496) (lf 1107986671322202144) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 3187075)) (node (node (lf 29139004465157) (lf 8264925065921484406828) (lf 29139004465157) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 1130537660177088582) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056415) (lf 8560172046994641551398) (lf 2056415) (lf 2056415)) (lf 3408183)) (node (node (lf 48930482233353) (lf 8265105231896812109908) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094074925) (lf 1044909887320621064) (lf 4094074925) (lf 4094074925)) (lf 16443580645) (lf 878287698908119056)))) (node (node (node (node (lf 1335429) (lf 878307490923020316) (lf 1335429) (lf 1335429)) (node (lf 18143888187405) (lf 1130511267736879112) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341855) (lf 738667310608580620) (lf 8523341855) (lf 8523341855)) (lf 15638257831)) (node (node (lf 7379382255801213173892) (lf 8264852992934283558928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 85222217875478) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 738672805482364950) (lf 48933703852041) (lf 48933703852041)) (lf 7986667575)) (node (node (lf 26939175854093) (lf 8265105198911463276568) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071952929991475342) (lf 127553751547952) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002017000365523092) (lf 891802890870849572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260687)) (node (node (lf 6641530511650192507012) (lf 7896107279136445759534) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 1062977065811017832) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832803997) (lf 891820484265033796) (lf 14832803997) (lf 14832803997)) (lf 3260743))) (node (node (node (lf 4630683653) (lf 1008911880586788928) (lf 4630683653) (lf 4630683653)) (node (lf 855771350710796430) (lf 698140415009931276) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 78070694543374) (lf 565315) (lf 565315)) (lf 1941613)) (node (node (lf 42334217707533) (lf 8265042144118633463824) (lf 42334217707533) (lf 42334217707533)) (node (lf 7046897713) (lf 130852286480416) (lf 7046897713) (lf 7046897713)) (node (lf 59928820162629) (lf 8560181045397803286550) (lf 59928820162629) (lf 59928820162629)) (lf 7986683961)) (node (node (lf 44533509398537) (lf 7527172387765978988572) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282388627) (lf 1130531062167699512) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 882795692287361060) (lf 5973401685) (lf 5973401685)) (lf 3391773)) (node (node (lf 100615582834835) (lf 98964503232564) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 9076437670186895654920) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288929) (lf 9076861061328427384936) (lf 6510288929) (lf 6510288929)) (lf 3408225))) (node (node (node (lf 2617319431) (lf 123153624596547) (lf 2617319431) (lf 2617319431)) (node (lf 35736342732817) (lf 1062934733606715404) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412634141899923931268) (lf 828740402667782158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1958063)) (node (node (lf 112710479093893) (lf 6420169582758764707864) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131685) (lf 1107975678689460260) (lf 26941055131685) (lf 26941055131685)) (node (lf 130856783528134) (lf 1107975676205760544) (lf 130856783528134) (lf 130856783528134)) (lf 114852565098911132447113276)) (node (node (lf 10134659219) (lf 819742002056183838) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 1098986071620747332) (lf 134702591025301) (lf 134702591025301)) (node (lf 103971162662587912732344344) (lf 1062939679261392932) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3457321)) (node (node (lf 7896026205551422750854) (lf 918844283602698312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 74772159791112) (lf 1564843) (lf 1564843)) (lf 1990887) (lf 3187075))) (node (node (node (lf 13355901063) (lf 7895891089861657165840) (lf 13355901063) (lf 13355901063)) (node (lf 3557138469) (lf 85222083657748) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 7305649324896429572116) (lf 48933166964805) (lf 48933166964805)) (lf 7852679221)) (node (node (lf 9731956875) (lf 8264925054926368129048) (lf 9731956875) (lf 9731956875)) (node (lf 1062952877763674252) (lf 1062940781927301158) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309199059) (lf 134148203937824) (lf 16309199059) (lf 16309199059)) (lf 3260675)) (node (node (lf 83418980840616371656237060) (lf 7896107278036934131756) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123407757334) (lf 127553751547984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 1044926379995103270) (lf 1728667) (lf 1728667)) (lf 3359035)) (node (node (lf 84628054252200188107194376) (lf 1008923972597448790) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 9076897037348888281096) (lf 8389107757) (lf 8389107757)) (lf 15906676933) (lf 774698305241579536)))) (node (node (node (node (lf 1335431) (lf 1008913529384468508) (lf 1335431) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 137997836746760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 1107962482066325516) (lf 12819292335) (lf 12819292335)) (lf 16577781959)) (node (node (lf 900803498022609028) (lf 7084333429808762830864) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3825606695) (lf 1044920335768289302) (lf 3825606695) (lf 3825606695)) (node (lf 110514274869385) (lf 738672807629848598) (lf 110514274869385) (lf 110514274869385)) (lf 135805928259766)) (node (node (lf 44531361898505) (lf 7084261378811794538524) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622125) (lf 138004682096688) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 1062939679261065252) (lf 48934106488855) (lf 48934106488855)) (lf 3457297)) (node (node (lf 7822230220957885309060) (lf 8265105211006091182126) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825655833) (lf 1130537662458789992) (lf 3825655833) (lf 3825655833)) (node (lf 8523620447) (lf 9076861041537218084932) (lf 8523620447) (lf 8523620447)) (lf 3211601))) (node (node (node (lf 11074084997) (lf 918844280247222307) (lf 11074084997) (lf 11074084997)) (node (lf 18144022470681) (lf 1130494775330652172) (lf 18144022470681) (lf 18144022470681)) (node (lf 1613893) (lf 738668407435853838) (lf 1613893) (lf 1613893)) (lf 15906726061)) (node (node (lf 81000834017446539126980612) (lf 7896125277042280857616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10920940896786848202788) (lf 90170355744804) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 112713566560397) (lf 9076843001849941131286) (lf 112713566560397) (lf 112713566560397)) (lf 7852597337)) (node (node (lf 82209907429036952849072136) (lf 8265096193911231774748) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64324987412517) (lf 1130538758749208632) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348761) (lf 891802891542118436) (lf 53332287348761) (lf 53332287348761)) (lf 3359007)) (node (node (lf 118208171548823) (lf 918834387998048310) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565532897432) (lf 891787497707929608) (lf 105565532897432) (lf 105565532897432)) (lf 15101313244) (lf 3342691))) (node (node (node (lf 4764852231) (lf 123158389571680) (lf 4764852231) (lf 4764852231)) (node (lf 53328528744465) (lf 738675560569667598) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736550504451858498) (lf 1107963581578215438) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15973843176)) (node (node (lf 7527046280383705464964) (lf 702645113209454616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926672416781) (lf 828753601303609382) (lf 59926672416781) (lf 59926672416781)) (node (lf 130856783495310) (lf 1071947978161569824) (lf 130856783495310) (lf 130856783495310)) (lf 8523849825)) (node (node (lf 14161436819) (lf 8265042151815214858270) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 138001997496390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1007699) (lf 9076843009546522525732) (lf 1007699) (lf 1007699)) (lf 3457325)) (node (node (lf 48929945346069) (lf 1008916276016054344) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466523) (lf 1107960283043069960) (lf 1466523) (lf 1466523)) (lf 8929278100447367282850) (lf 3416479))) (node (node (node (lf 1140924423) (lf 5829873768000938803216) (lf 1140924423) (lf 1140924423)) (node (lf 810742502000967812) (lf 891797948303196180) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 8560036929110215540756) (lf 57729796874311) (lf 57729796874311)) (lf 7852433461)) (node (node (lf 96217938927759) (lf 8264952076524132401176) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060967) (lf 1098969578946330662) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 1108019656671526944) (lf 1744981) (lf 1744981)) (lf 3449251)) (node (node (lf 99516339626131) (lf 7896161321232462676012) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505339063) (lf 130852286480464) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810525) (lf 1044942872669356080) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 101715094446217) (lf 698134917183275016) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 639588118269378572) (lf 12953559197) (lf 12953559197)) (lf 15369543845) (lf 963849490866135056))))) (node (node (node (node (node (lf 155653) (lf 900803493190197272) (lf 155653) (lf 155653)) (node (lf 237595) (lf 747682759421771784) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 747674506507845644) (lf 4362592303) (lf 4362592303)) (lf 7986864231)) (node (node (lf 84122371432583) (lf 702640715162943504) (lf 84122371432583) (lf 84122371432583)) (node (lf 3691372583) (lf 1130531059751780372) (lf 3691372583) (lf 3691372583)) (node (lf 48933703852101) (lf 747680004065984534) (lf 48933703852101) (lf 48933703852101)) (lf 134706416484532)) (node (node (lf 11745222795) (lf 7822320290746845429784) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 138001863180336) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632852) (lf 747687703466000420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227913)) (node (node (lf 117108525703317) (lf 7527091332868290822190) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 138005219033168) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 135247849717808) (lf 6241820701) (lf 6241820701)) (lf 3227973))) (node (node (node (lf 872488965) (lf 918841536971112478) (lf 872488965) (lf 872488965)) (node (lf 990895282651873420) (lf 1062934733338279944) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 96716463925156082222497824) (lf 6051207674188580175886) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 860233)) (node (node (lf 13624270987) (lf 7379562399781945344016) (lf 13624270987) (lf 13624270987)) (node (lf 7046750217) (lf 101165472088096) (lf 7046750217) (lf 7046750217)) (node (lf 1044945627757707400) (lf 8781397859094644441110) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7986913385)) (node (node (lf 26939175837705) (lf 8264916049926136627228) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416605713) (lf 1130511270958104632) (lf 35737416605713) (lf 35737416605713)) (node (lf 1108007568553951430) (lf 7305739405685070168100) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3277079)) (node (node (lf 47830836387863) (lf 8264961099116549947444) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 1130538762775740532) (lf 3825639449) (lf 3825639449)) (node (lf 15101321375) (lf 9076861042636729712710) (lf 15101321375) (lf 15101321375)) (lf 3424599))) (node (node (node (lf 11074183301) (lf 112163273277516) (lf 11074183301) (lf 11074183301)) (node (lf 53328528793625) (lf 891797947766325260) (lf 53328528793625) (lf 53328528793625)) (node (lf 97926681115943859833552900) (lf 738668410120208398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1957999)) (node (node (lf 112710479093899) (lf 8265096187314162008080) (lf 112710479093899) (lf 112710479093899)) (node (lf 7181033515) (lf 1130512369127571492) (lf 7181033515) (lf 7181033515)) (node (lf 1062970472097464460) (lf 882795691481792544) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 729145)) (node (node (lf 79724123619464) (lf 8264916051025648255006) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593222676) (lf 107762542116932) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385289) (lf 90165859713060) (lf 5973385289) (lf 5973385289)) (lf 3178785)) (node (node (lf 100615985488007) (lf 8265042170506912530496) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 738665111048454152) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 876645) (lf 3162479))) (node (node (node (lf 10134560903) (lf 5829855753602429288464) (lf 10134560903) (lf 10134560903)) (node (lf 303139) (lf 1044920335231418382) (lf 303139) (lf 303139)) (node (lf 14430052551) (lf 9076897040647423164430) (lf 14430052551) (lf 14430052551)) (lf 16577896691)) (node (node (lf 25840603766799) (lf 711652312329994264) (lf 25840603766799) (lf 25840603766799)) (node (lf 90673421238057828838834188) (lf 1130512369261789222) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1513262256791060552) (lf 134148203610144) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1024065)) (node (node (lf 29139004497941) (lf 1008893186406088734) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 1062958374113345606) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810587) (lf 1044926379994775590) (lf 1810587) (lf 1810587)) (lf 3424565)) (node (node (lf 48930482233365) (lf 1008918475039309900) (lf 48930482233365) (lf 48930482233365)) (node (lf 9224227824150015983770) (lf 891787498916200456) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7852564549) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 1008895936929988632) (lf 1106053) (lf 1106053)) (node (lf 1269907) (lf 828747552714588168) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 738667307924226060) (lf 8523341879) (lf 8523341879)) (lf 16040927463)) (node (node (lf 110511187370117) (lf 7379409277394614468624) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981531652258) (lf 82471626735638) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166948361) (lf 82469277925398) (lf 48933166948361) (lf 48933166948361)) (lf 8523800663)) (node (node (lf 6420178585566483398790) (lf 7896161310237346398232) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 16844980272) (lf 131403384938639) (lf 131403384938639)) (node (lf 990909030104334484) (lf 8781397866791225835556) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162383)) (node (node (lf 99516339626117) (lf 8265006131814288850990) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 138005084799064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1108019656671526960) (lf 15101305045) (lf 15101305045)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 918841537910636588) (lf 1409392645) (lf 1409392645)) (node (lf 86441664369572614550798358) (lf 1107970729612066824) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953567420) (lf 738668406630514702) (lf 12953567420) (lf 12953567420)) (lf 7449976939)) (node (node (lf 42333143932939) (lf 864770301748576272) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825508361) (lf 10402594848) (lf 3825508361) (lf 3825508361)) (node (lf 1925323) (lf 1107967979624464406) (lf 1925323) (lf 1925323)) (lf 974905)) (node (node (lf 44533509398541) (lf 8264952078723155656732) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282405043) (lf 101165472350264) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553853078) (lf 8707691955289546227748) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3424537)) (node (node (lf 84023517438318590189256710) (lf 8265105214304626065460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 466969) (lf 630578719991365640) (lf 466969) (lf 466969)) (node (lf 1843297) (lf 1099005860212703320) (lf 1843297) (lf 1843297)) (lf 3342681))) (node (node (node (lf 1105927) (lf 1008923977362178134) (lf 1105927) (lf 1105927)) (node (lf 18143888220177) (lf 85221547114508) (lf 18143888220177) (lf 18143888220177)) (node (lf 125908377247941) (lf 6789149494732342476814) (lf 125908377247941) (lf 125908377247941)) (lf 16040943791)) (node (node (lf 112710479126669) (lf 1008885489824694288) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452171) (lf 1044925283906158628) (lf 11745452171) (lf 11745452171)) (node (lf 16040681615) (lf 1044925280483049504) (lf 16040681615) (lf 16040681615)) (lf 2056435)) (node (node (lf 1204243) (lf 8264952079822667284510) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 1062957274601717828) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287234073) (lf 1098968476817162276) (lf 53332287234073) (lf 53332287234073)) (lf 3309863)) (node (node (lf 7896026205551489900690) (lf 1008911878103760960) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548443) (lf 747672310303211528) (lf 1548443) (lf 1548443)) (lf 1990885) (lf 3482023))) (node (node (node (lf 11208351879) (lf 7379382255796850196496) (lf 11208351879) (lf 11208351879)) (node (lf 1400995) (lf 738675560972320788) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 81369229426708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16309182643)) (node (node (lf 9961448981879765196806) (lf 8264916047727113371672) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 846771849111306380) (lf 137999850078246) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513262256791027728) (lf 1107993268392067104) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3195139)) (node (node (lf 46732801187861) (lf 7896017206044386557996) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1130538759688732742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 9002893904764476096550) (lf 1826971) (lf 1826971)) (lf 3424567)) (node (node (lf 84626873552489231146975240) (lf 1008922873085821012) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094074909) (lf 1107960283043332104) (lf 4094074909) (lf 4094074909)) (lf 15638241477) (lf 711647908310794256)))) (node (node (node (node (lf 1597573) (lf 918841536836894748) (lf 1597573) (lf 1597573)) (node (lf 85835946946058649289785356) (lf 891797947497889800) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953575607) (lf 8560036924712169029644) (lf 12953575607) (lf 12953575607)) (lf 16577847527)) (node (node (lf 900799099506311300) (lf 7379472327789397770256) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288653861) (lf 882790749182656534) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874249) (lf 6789140491931134230550) (lf 57729796874249) (lf 57729796874249)) (lf 69826975031351)) (node (node (lf 44531361898509) (lf 1008889887736987672) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176664260750) (lf 138004279394352) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653250196) (lf 90165322580004) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326223)) (node (node (lf 7822122132367603810436) (lf 7822338317239982850094) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825655861) (lf 1130533264412213352) (lf 3825655861) (lf 3825655861)) (node (lf 14832738461) (lf 8560181070686570725444) (lf 14832738461) (lf 14832738461)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 1008913531800387648) (lf 4630814725) (lf 4630814725)) (node (lf 999886538786652302) (lf 85221546655756) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 1071934784021987342) (lf 581699) (lf 581699)) (lf 68726792233005)) (node (node (lf 42334217805837) (lf 900799098633388048) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046832137) (lf 135250333057056) (lf 7046832137) (lf 7046832137)) (node (lf 44535388872717) (lf 1044917583902081046) (lf 44535388872717) (lf 44535388872717)) (lf 958569)) (node (node (lf 44533509529617) (lf 7822338307344378200092) (lf 44533509529617) (lf 44533509529617)) (node (lf 16308920467) (lf 1062950677531951160) (lf 16308920467) (lf 16308920467)) (node (lf 48934106603545) (lf 882795692824231972) (lf 48934106603545) (lf 48934106603545)) (lf 3440925)) (node (node (lf 118207768879251) (lf 8265006136212335362102) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 675614713043927048) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510223393) (lf 9076870070726705397868) (lf 6510223393) (lf 6510223393)) (lf 3473761))) (node (node (node (lf 4764803079) (lf 123158389555296) (lf 4764803079) (lf 4764803079)) (node (lf 53328528777233) (lf 1071941932861472780) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670170696942895236) (lf 8560117990604973473806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911023)) (node (node (lf 112711552966797) (lf 6715317487938654404632) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416811) (lf 91269867372582) (lf 59926672416811) (lf 59926672416811)) (node (lf 122059348295822) (lf 91262686642208) (lf 122059348295822) (lf 122059348295822)) (lf 8523800687)) (node (node (lf 12013707411) (lf 8265006123018195828766) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 1130537660042870852) (lf 134702859460757) (lf 134702859460757)) (node (lf 778333) (lf 1071946878650351652) (lf 778333) (lf 778333)) (lf 3375405)) (node (node (lf 1253401) (lf 7896161336625625464904) (lf 1253401) (lf 1253401)) (node (lf 1564827) (lf 74772696662024) (lf 1564827) (lf 1564827)) (lf 1892547) (lf 3219847))) (node (node (node (lf 13356032135) (lf 8264825971336519286800) (lf 13356032135) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 137998641790996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 738671708118220820) (lf 57729259987013) (lf 57729259987013)) (lf 8389566549)) (node (node (lf 87420906365063) (lf 783709906368053272) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062952877763625100) (lf 1130533259983028262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 135247849783328) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 86321931657363) (lf 7822338316140471222316) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 138004279394384) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 1098969576328855590) (lf 2056395) (lf 2056395)) (lf 3391803)) (node (node (lf 84122774184073) (lf 1008923972731666518) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107741) (lf 639588115048153100) (lf 8389107741) (lf 8389107741)) (lf 15906676901) (lf 878307490117713936)))) (node (node (node (node (lf 1597575) (lf 864780749256523806) (lf 1597575) (lf 1597575)) (node (lf 103914386137229) (lf 85221278679048) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 8560172032700990390284) (lf 12819292319) (lf 12819292319)) (lf 16577781927)) (node (node (lf 1006739467) (lf 7527055287578597376016) (lf 1006739467) (lf 1006739467)) (node (lf 3288653833) (lf 1107970730551590934) (lf 3288653833) (lf 3288653833)) (node (lf 128106595147913) (lf 738672808166719510) (lf 128106595147913) (lf 128106595147913)) (lf 135805928128694)) (node (node (lf 26940249612303) (lf 8264852999531353325596) (lf 26940249612303) (lf 26940249612303)) (node (lf 26941189365777) (lf 138005084799024) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426915254295) (lf 1071946878650023972) (lf 65426915254295) (lf 65426915254295)) (lf 3195157)) (node (node (lf 1237015) (lf 963865986225324078) (lf 1237015) (lf 1237015)) (node (lf 466999) (lf 1130538761970434152) (lf 466999) (lf 466999)) (node (lf 6510338079) (lf 108857557385286) (lf 6510338079) (lf 6510338079)) (lf 3244369))) (node (node (node (lf 13221568645) (lf 918844288233209928) (lf 13221568645) (lf 13221568645)) (node (lf 18144022470673) (lf 85221546786828) (lf 18144022470673) (lf 18144022470673)) (node (lf 97926681115943860034904130) (lf 6789140487533087719438) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15906676941)) (node (node (lf 86321394720907) (lf 8265060158517142978576) (lf 86321394720907) (lf 86321394720907)) (node (lf 10920940896786177097736) (lf 137999715532836) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 130305886822541) (lf 9076861016248450646038) (lf 130305886822541) (lf 130305886822541)) (lf 7852597305)) (node (node (lf 82209907429036952849055752) (lf 8265105201110486532124) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93089501971846011145191444) (lf 891820488761327684) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401673) (lf 891802892078989348) (lf 5973401673) (lf 5973401673)) (lf 3408159)) (node (node (lf 118207768879239) (lf 8265105215404137693238) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532881048) (lf 74772159660040) (lf 105565532881048) (lf 105565532881048)) (lf 15101313244) (lf 3178861))) (node (node (node (lf 2617434119) (lf 10939777148) (lf 2617434119) (lf 2617434119)) (node (lf 53330676293657) (lf 1130493675953225742) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027664485213765386246) (lf 1044913185855569934) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1949932)) (node (node (lf 7527046286980976582794) (lf 7084261376612771282968) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59926403915789) (lf 1130504672680280102) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770662473870) (lf 1107976775717404704) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 8523849793)) (node (node (lf 7748434236364146507923) (lf 8265096195010743402526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 108862053744710) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 9076861023945032040484) (lf 1827037) (lf 1827037)) (lf 3359023)) (node (node (lf 31338296188951) (lf 1008916276150272072) (lf 31338296188951) (lf 31338296188951)) (node (lf 2056371) (lf 7305793433487435923464) (lf 2056371) (lf 2056371)) (lf 1876069) (lf 3441021))) (node (node (node (lf 1677860873) (lf 6420169578360718196752) (lf 1677860873) (lf 1677860873)) (node (lf 1026919682631049378) (lf 85222083919892) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453641) (lf 8560172037099036901396) (lf 44535120453641) (lf 44535120453641)) (lf 134706483601589)) (node (node (lf 10671497359) (lf 7379517368183718068248) (lf 10671497359) (lf 10671497359)) (node (lf 61026184060943) (lf 1130537658029604902) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327403610181) (lf 747687701318516772) (lf 64327403610181) (lf 64327403610181)) (lf 3482023)) (node (node (lf 117108525670547) (lf 8265105209906579554348) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 138004682096720) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 1098986069003108400) (lf 6510321749) (lf 6510321749)) (lf 3375425)) (node (node (lf 828746454143238280) (lf 698136016694919176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 666609712812425228) (lf 12685058221) (lf 12685058221)) (lf 9003074085041038983332) (lf 1008895936393117712))))) (node (node (node (node (node (lf 90119) (lf 918841536568459288) (lf 90119) (lf 90119)) (node (lf 253979) (lf 1130494775062216712) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 76969035431948) (lf 4362592287) (lf 4362592287)) (lf 7449927751)) (node (node (lf 110511187370119) (lf 6420178585559972954128) (lf 110511187370119) (lf 110511187370119)) (node (lf 88859811120685952352403462) (lf 1071941933398343700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 82466593570838) (lf 57729796874309) (lf 57729796874309)) (lf 1103514964915290292)) (node (node (lf 96217938911367) (lf 7896107267041817853976) (lf 96217938911367) (lf 96217938911367)) (node (lf 96218744414351) (lf 108862053597232) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 747687704002871332) (lf 134704470319301) (lf 134704470319301)) (lf 3326217)) (node (node (lf 99516071190661) (lf 7896026214343152943150) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 127553751547992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369933) (lf 127550328864816) (lf 8389369933) (lf 8389369933)) (lf 3260741))) (node (node (node (lf 1409359877) (lf 1008895937332641822) (lf 1409359877) (lf 1409359877)) (node (lf 1302559) (lf 1130533257969762312) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 6124994650483552600078) (lf 106115624304824) (lf 106115624304824)) (lf 15638257865)) (node (node (lf 7453250302387237781643) (lf 7527136352371890192400) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825606693) (lf 107762541953056) (lf 3825606693) (lf 3825606693)) (node (lf 127556839325832) (lf 9076545764274534137878) (lf 127556839325832) (lf 127556839325832)) (lf 7986913369)) (node (node (lf 44531361882121) (lf 774704906136551452) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 1130512370469748792) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 828752496758816804) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326231)) (node (node (lf 47832447000599) (lf 8265006135112823734324) (lf 47832447000599) (lf 47832447000599)) (node (lf 466997) (lf 630578716770140168) (lf 466997) (lf 466997)) (node (lf 1827031) (lf 127550328864848) (lf 1827031) (lf 1827031)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 112163273293900) (lf 13221666949) (lf 13221666949)) (node (lf 35736342749201) (lf 1130512367516958732) (lf 35736342749201) (lf 35736342749201)) (node (lf 117111747322053) (lf 8560027918612425900046) (lf 117111747322053) (lf 117111747322053)) (lf 13503584176538450182190)) (node (node (lf 95117487743109) (lf 8265105194513416765456) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745468587) (lf 90170356006948) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 891802890870751264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7047159865)) (node (node (lf 9731948684) (lf 774706005648179230) (lf 9731948684) (lf 9731948684)) (node (lf 101716973740197) (lf 138001863344196) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972287513) (lf 1044925280483409956) (lf 48933972287513) (lf 48933972287513)) (lf 3277089)) (node (node (lf 118209782210711) (lf 8265060184905422045248) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 738665111585325064) (lf 1564861) (lf 1564861)) (lf 843811) (lf 3244399))) (node (node (node (lf 11208302727) (lf 6346364587667236257808) (lf 11208302727) (lf 11208302727)) (node (lf 319523) (lf 1062934733740933134) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 6051207677487115059220) (lf 127008023060679) (lf 127008023060679)) (lf 16443662515)) (node (node (lf 81604190059559036492267526) (lf 711652312464211992) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739125925) (lf 91269867634726) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632368042000) (lf 135247849455648) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 794689)) (node (node (lf 46731190542357) (lf 86869875327006) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 1130533262130511942) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827027) (lf 1107976775717486630) (lf 1827027) (lf 1827027)) (lf 3473717)) (node (node (lf 31337759285257) (lf 1008918475173527628) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575925) (lf 8560181037701221892104) (lf 4362575925) (lf 4362575925)) (lf 6778560549) (lf 684626310546522128)))) (node (node (node (node (lf 1138821) (lf 878288799225069596) (lf 1138821) (lf 1138821)) (node (lf 1269899) (lf 1130504670667014152) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 7305649320498383061004) (lf 4228243487) (lf 4228243487)) (lf 16577798375)) (node (node (lf 110511187435657) (lf 7526983229984559317008) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035923583015338118) (lf 738675561106538518) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 1107967979624333334) (lf 57729259970569) (lf 57729259970569)) (lf 8523800631)) (node (node (lf 1187857) (lf 8265096191712208519192) (lf 1187857) (lf 1187857)) (node (lf 855780147877691534) (lf 10402594864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653364884) (lf 828752495148138532) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211535)) (node (node (lf 117108525670533) (lf 7527172397661583638574) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 135250333057112) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 1107986671322464312) (lf 15101304989) (lf 15101304989)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 954870335063883822) (lf 2483134469) (lf 2483134469)) (node (lf 86441664369572614550798350) (lf 698136016963354636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953567416) (lf 747675606019473422) (lf 12953567416) (lf 12953567416)) (lf 16040960235)) (node (node (lf 24740957921293) (lf 7822320286348798918672) (lf 24740957921293) (lf 24740957921293)) (node (lf 7046733833) (lf 127553751547936) (lf 7046733833) (lf 7046733833)) (node (lf 1663115) (lf 9076626829067826954262) (lf 1663115) (lf 1663115)) (lf 7986815065)) (node (node (lf 26940249612297) (lf 8265006121918684200988) (lf 26940249612297) (lf 26940249612297)) (node (lf 12148170899) (lf 138001058037816) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 9076626836764408348708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490073)) (node (node (lf 84023517546404981246148614) (lf 1008905280899776564) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 8559919828922833928200) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288977) (lf 1108013059601662040) (lf 6510288977) (lf 6510288977)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 123153624596515) (lf 1006706695) (lf 1006706695)) (node (lf 35736342732825) (lf 1044920335097200652) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289221) (lf 78070694674446) (lf 117111747289221) (lf 117111747289221)) (lf 1958119)) (node (node (lf 112711552868493) (lf 79173293932560) (lf 112711552868493) (lf 112711552868493)) (node (lf 15772016811) (lf 1062939682415673380) (lf 15772016811) (lf 15772016811)) (node (lf 14966907023) (lf 1071946878649925664) (lf 14966907023) (lf 14966907023)) (lf 2056427)) (node (node (lf 1543675923) (lf 810734802667208734) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1130533261996294212) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288921) (lf 1107975676206120996) (lf 6510288921) (lf 6510288921)) (lf 3326247)) (node (node (lf 7896026202252887867526) (lf 105561572999232) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056381) (lf 747672310840082440) (lf 2056381) (lf 2056381)) (lf 1876163) (lf 3252619))) (node (node (node (lf 13355835527) (lf 7526956208386795044880) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 747682760227078164) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 1107966880112705556) (lf 1646665) (lf 1646665)) (lf 9224480056519836713138)) (node (node (lf 87420906365067) (lf 7379481339386699038744) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062952877763674276) (lf 1044926383417786406) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 1107994367903711264) (lf 5839167571) (lf 5839167571)) (lf 3219847)) (node (node (lf 83418980732527781374738436) (lf 8265006130714777223212) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 10402594896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 8560181054193896308774) (lf 1728715) (lf 1728715)) (lf 3473719)) (node (node (lf 84628054252200188107210772) (lf 1008922873220038740) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107765) (lf 1044909887320686600) (lf 8389107765) (lf 8389107765)) (lf 15638241445) (lf 711647910458277904)))) (node (node (node (node (lf 1138823) (lf 954870333855924252) (lf 1138823) (lf 1138823)) (node (lf 85837127663781805736280084) (lf 1130512367248523272) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953575599) (lf 76971183046668) (lf 12953575599) (lf 12953575599)) (lf 16040911047)) (node (node (lf 900803497552822404) (lf 7527046280379342618640) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 2617548809) (lf 85222218137622) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745161) (lf 7231862349700968775702) (lf 57730333745161) (lf 57730333745161)) (lf 135805995245751)) (node (node (lf 18143082831881) (lf 1008889887871205400) (lf 18143082831881) (lf 18143082831881)) (node (lf 1071961176664227982) (lf 129752774836272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 90165859450916) (lf 1761367) (lf 1761367)) (lf 3375377)) (node (node (lf 7822230220957885309074) (lf 7896125293534955274286) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543159) (lf 1071984265065775208) (lf 4362543159) (lf 4362543159)) (node (lf 1008927826794610844) (lf 1044942872669519940) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 107215269625920) (lf 9463472261) (lf 9463472261)) (node (lf 999903581552459926) (lf 738675560435449868) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 1107963581577822222) (lf 1614019) (lf 1614019)) (lf 13429720636300764741676)) (node (node (lf 80999653353768227677749252) (lf 900799098767605776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046897673) (lf 138005219033120) (lf 7046897673) (lf 7046897673)) (node (lf 59928820162573) (lf 1098960780235833366) (lf 59928820162573) (lf 59928820162573)) (lf 958553)) (node (node (lf 82208726765350394861289480) (lf 8265060165114212745244) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8929043885775664726162) (lf 1130533261190987832) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348809) (lf 8560172045895129923620) (lf 53332287348809) (lf 53332287348809)) (lf 3473693)) (node (node (lf 87421443301511) (lf 7896107283534492270646) (lf 87421443301511) (lf 87421443301511)) (node (lf 105565532897460) (lf 747672307484590088) (lf 105565532897460) (lf 105565532897460)) (node (lf 106389051217826615441096736) (lf 9076897092324469669996) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3514795))) (node (node (node (lf 1543626759) (lf 123156242088032) (lf 1543626759) (lf 1543626759)) (node (lf 53330676293661) (lf 1107970729880502284) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 9002839848374808018958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040960233)) (node (node (lf 6346382602072256233604) (lf 7379400274593406222360) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 91267719888934) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855441318030) (lf 91264834125856) (lf 130855441318030) (lf 130855441318030)) (lf 115457101795695841518534718)) (node (node (lf 14161191059) (lf 7822320294045380313118) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 1107993270875504708) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 1098968476817227812) (lf 761939) (lf 761939)) (lf 3391789)) (node (node (lf 18143619768341) (lf 8265096218100487585864) (lf 18143619768341) (lf 18143619768341)) (node (lf 2056383) (lf 1044909887320358920) (lf 2056383) (lf 2056383)) (lf 1892515) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 684626316519211024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 828747553519894548) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 738671708655091732) (lf 40136939708425) (lf 40136939708425)) (lf 8389566517)) (node (node (lf 96216999387271) (lf 783709906502271000) (lf 96216999387271) (lf 96216999387271)) (node (lf 1433647) (lf 1071947981182058534) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1108013059601661984) (lf 16309215443) (lf 16309215443)) (lf 3326211)) (node (node (lf 99516071190675) (lf 7896125292435443646508) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091751) (lf 129752774836304) (lf 105015777091751) (lf 105015777091751)) (node (lf 1663131) (lf 9076861025044543668262) (lf 1663131) (lf 1663131)) (lf 3440955)) (node (node (lf 101715094462613) (lf 117656200904790) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559221) (lf 6051171644292049518604) (lf 12953559221) (lf 12953559221)) (lf 16443547845) (lf 918813493921341456)))) (node (node (node (node (lf 1204363) (lf 878307491057238046) (lf 1204363) (lf 1204363)) (node (lf 846763051944411276) (lf 137997836812296) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 9076861010750892507148) (lf 12819226783) (lf 12819226783)) (lf 15503777959)) (node (node (lf 9597722763) (lf 7895990169053459496976) (lf 9597722763) (lf 9597722763)) (node (lf 7046832167) (lf 90170355646496) (lf 7046832167) (lf 7046832167)) (node (lf 128106595131529) (lf 8560027923010472411158) (lf 128106595131529) (lf 128106595131529)) (lf 1112522164304265398)) (node (node (lf 44532435656719) (lf 711654511487467548) (lf 44532435656719) (lf 44532435656719)) (node (lf 3288719377) (lf 135250333057072) (lf 3288719377) (lf 3288719377)) (node (lf 65426780905495) (lf 1098968476816900132) (lf 65426780905495) (lf 65426780905495)) (lf 3277077)) (node (node (lf 17044108140563) (lf 1008901982364893230) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825655833) (lf 1130537662727225452) (lf 3825655833) (lf 3825655833)) (node (lf 6376054815) (lf 1044943972181082182) (lf 6376054815) (lf 6376054815)) (lf 3342673))) (node (node (node (lf 10000375941) (lf 963880277192015939) (lf 10000375941) (lf 10000375941)) (node (lf 35736342749213) (lf 137998104920076) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926090784102505085681668) (lf 7231862345302922264590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906676909)) (node (node (lf 95117487743115) (lf 918813497142902800) (lf 95117487743115) (lf 95117487743115)) (node (lf 1400875) (lf 828752501791981604) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 747687700647411744) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7852466233)) (node (node (lf 79724190736521) (lf 1008892086760243228) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 1130512371275055172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106505241) (lf 8560181053094384680996) (lf 48934106505241) (lf 48934106505241)) (lf 3440927)) (node (node (lf 118209782161559) (lf 1008906380411404342) (lf 118209782161559) (lf 118209782161559)) (node (lf 499763) (lf 1044909887320227848) (lf 499763) (lf 499763)) (lf 1843422) (lf 3244397))) (node (node (node (lf 4764917767) (lf 8456732739) (lf 4764917767) (lf 4764917767)) (node (lf 53330676293649) (lf 85221681004558) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736542807803314182) (lf 1098956382189322254) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1949928)) (node (node (lf 7527046286980775231620) (lf 7379409281792660979736) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90671650296583557193433100) (lf 882796796832153638) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750395977) (lf 5369102368) (lf 53331750395977) (lf 53331750395977)) (lf 1040481)) (node (node (lf 1220629) (lf 8265105202209998159902) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 138001997561926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 828753594659766310) (lf 1810643) (lf 1810643)) (lf 3408175)) (node (node (lf 48930482233367) (lf 109959619510344) (lf 48930482233367) (lf 48930482233367)) (node (lf 1400987) (lf 882780299661443080) (lf 1400987) (lf 1400987)) (lf 7047258181) (lf 3539325))) (node (node (node (lf 40133852274697) (lf 7084252365015470014480) (lf 40133852274697) (lf 40133852274697)) (node (lf 1026915284114751620) (lf 137998642053140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 1098959680724205588) (lf 57730333745223) (lf 57730333745223)) (lf 134705544077493)) (node (node (lf 11745239183) (lf 8264961083723387158552) (lf 11745239183) (lf 11745239183)) (node (lf 61026049777679) (lf 101165472088112) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972254741) (lf 6789149506826970382372) (lf 48933972254741) (lf 48933972254741)) (lf 3383707)) (node (node (lf 117110136283283) (lf 1008900882853265452) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 134150821412944) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 1044943972181000240) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 84122707067016) (lf 698140414741495816) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058205) (lf 6051198665889813790732) (lf 12685058205) (lf 12685058205)) (lf 1892455) (lf 734172511369134104))))) (node (node (node (node (node (lf 155659) (lf 954852741401444376) (lf 155659) (lf 155659)) (node (lf 1286299) (lf 85221278351368) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 76971182915596) (lf 4228309039) (lf 4228309039)) (lf 7986798663)) (node (node (lf 84122371432581) (lf 6715326490739862650896) (lf 84122371432581) (lf 84122371432581)) (node (lf 100617059360903) (lf 1107970730417373204) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 891795194289324054) (lf 44535120437257) (lf 44535120437257)) (lf 134705476960436)) (node (node (lf 10671480967) (lf 8265042148516679974936) (lf 10671480967) (lf 10671480967)) (node (lf 131403384971431) (lf 138001997414448) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206549) (lf 8560036937906308562980) (lf 134705007206549) (lf 134705007206549)) (lf 3195149)) (node (node (lf 117108257235077) (lf 8264961095818015064110) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 138004279394392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 134148203937840) (lf 6241755165) (lf 6241755165)) (lf 3293509))) (node (node (node (lf 2483101701) (lf 1008913529518686238) (lf 2483101701) (lf 2483101701)) (node (lf 18144022421519) (lf 1071941932593037320) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115624304824) (lf 675618012652552206) (lf 106115624304824) (lf 106115624304824)) (lf 15638241481)) (node (node (lf 1155085) (lf 7896071233846752313360) (lf 1155085) (lf 1155085)) (node (lf 3288637449) (lf 108862053597216) (lf 3288637449) (lf 3288637449)) (node (lf 1679563) (lf 1071939182068629526) (lf 1679563) (lf 1679563)) (lf 974953)) (node (node (lf 26940249612301) (lf 774704906270769180) (lf 26940249612301) (lf 26940249612301)) (node (lf 3691421747) (lf 101165472284728) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 828752497295687716) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375385)) (node (node (lf 47832447049751) (lf 7527172400960118521908) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 6124949611188743929864) (lf 3825639449) (lf 3825639449)) (node (lf 14967038111) (lf 1099008059235991632) (lf 14967038111) (lf 14967038111)) (lf 3178841))) (node (node (node (lf 13221798021) (lf 116561319788628) (lf 13221798021) (lf 13221798021)) (node (lf 53328528793617) (lf 85221547048972) (lf 53328528793617) (lf 53328528793617)) (node (lf 125908377215173) (lf 9002749776382260445198) (lf 125908377215173) (lf 125908377215173)) (lf 1648378493627318318)) (node (node (lf 112709673787525) (lf 963849493550907408) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234443) (lf 137999715794980) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097415308) (lf 90165322481696) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1024123)) (node (node (lf 9731948680) (lf 8264925058224903012382) (lf 9731948680) (lf 9731948680)) (node (lf 101716973740181) (lf 1044942876092203076) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385241) (lf 1062939679261327396) (lf 5973385241) (lf 5973385241)) (lf 3326245)) (node (node (lf 6715326495144419672198) (lf 8265096213702441074752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548467) (lf 9076536749378697986056) (lf 1548467) (lf 1548467)) (lf 106994141370981130044981282) (lf 3285391))) (node (node (node (lf 13355786375) (lf 6420151563962208682000) (lf 13355786375) (lf 13355786375)) (node (lf 1351843) (lf 698140415546802196) (lf 1351843) (lf 1351843)) (node (lf 15503909063) (lf 738671705165398036) (lf 15503909063) (lf 15503909063)) (lf 16577880275)) (node (node (lf 9961376916589078724614) (lf 7527046284777389129752) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130304812884133) (lf 137999850012710) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513254010118275088) (lf 1098979471933243424) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3162371)) (node (node (lf 46732801155093) (lf 7527055302971760164908) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 1130534361642156102) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 9076626837863919976486) (lf 1827019) (lf 1827019)) (lf 3359031)) (node (node (lf 48929945329673) (lf 112158642765900) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575917) (lf 74772696924168) (lf 4362575917) (lf 4362575917)) (lf 15906709733) (lf 684626312694005776)))) (node (node (node (node (lf 1204357) (lf 864780749122306076) (lf 1204357) (lf 1204357)) (node (lf 1286173) (lf 882790748243132424) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 738667310071709708) (lf 8523341871) (lf 8523341871)) (lf 15638257863)) (node (node (lf 684626317392527492) (lf 7822131135164449013776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 747682760361295894) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333810761) (lf 6125057705276382412822) (lf 57730333810761) (lf 57730333810761)) (lf 7986798679)) (node (node (lf 18143082831885) (lf 954846692342661144) (lf 18143082831885) (lf 18143082831885)) (node (lf 1071961176664260774) (lf 16845045808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098995421161226388) (lf 882795691481890852) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244303)) (node (node (lf 117110136348821) (lf 7822320302841473335342) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655861) (lf 138005219033176) (lf 3825655861) (lf 3825655861)) (node (lf 14832804045) (lf 9076861034940148318264) (lf 14832804045) (lf 14832804045)) (lf 3227975))) (node (node (node (lf 4630618117) (lf 918841539252813888) (lf 4630618117) (lf 4630618117)) (node (lf 86441664369572064459407374) (lf 698139315498287116) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953551032) (lf 78068547059726) (lf 12953551032) (lf 12953551032)) (lf 9224444023324234301610)) (node (node (lf 42333143965709) (lf 7896107262643771342864) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825606665) (lf 138004279394336) (lf 3825606665) (lf 3825606665)) (node (lf 1679437) (lf 8560172038198548529174) (lf 1679437) (lf 1679437)) (lf 7986815033)) (node (node (lf 44532435656713) (lf 864776898818342940) (lf 44532435656713) (lf 44532435656713)) (node (lf 16308936883) (lf 1044936279022436408) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348821) (lf 7305793448880598712356) (lf 53332287348821) (lf 53332287348821)) (lf 3375389)) (node (node (lf 87421443301523) (lf 1008905281033994292) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107974297) (lf 639585916024897544) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287299617) (lf 1108015258624950360) (lf 53332287299617) (lf 53332287299617)) (lf 3375457))) (node (node (node (lf 1543577607) (lf 123156242071648) (lf 1543577607) (lf 1543577607)) (node (lf 53328528777241) (lf 1130531059214909452) (lf 53328528777241) (lf 53328528777241)) (node (lf 7822338331541218279556) (lf 1098956382188994574) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911023)) (node (node (lf 95118293049477) (lf 5829873772398985314328) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 1071946881670430756) (lf 1417261) (lf 1417261)) (node (lf 16040648847) (lf 1098968476816801824) (lf 16040648847) (lf 16040648847)) (lf 8389566573)) (node (node (lf 3422740499) (lf 7379517371482252951582) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 1071964473856475204) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973286937) (lf 1044925280483475492) (lf 5973286937) (lf 5973286937)) (lf 3424553)) (node (node (lf 7896026205551489900678) (lf 918844283468480584) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564851) (lf 8560036922513145774088) (lf 1564851) (lf 1564851)) (lf 1925351) (lf 3449251))) (node (node (node (lf 11208417415) (lf 7822104113566684741648) (lf 11208417415) (lf 11208417415)) (node (lf 1351717) (lf 1130494775867523092) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 738671705970737172) (lf 44535120453701) (lf 44535120453701)) (lf 2007157)) (node (node (lf 96216999387275) (lf 7527055291976643887128) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062944631225090188) (lf 1130531060959739942) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 135247849717792) (lf 14430150867) (lf 14430150867)) (lf 3227907)) (node (node (lf 83418980840614172431630340) (lf 7527172396562072010796) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104703966975552176150) (lf 16845045840) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 1044926379995037734) (lf 2056403) (lf 2056403)) (lf 3506487)) (node (node (lf 84628054252200188107210760) (lf 116556689277012) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 9076861008551869251592) (lf 4094009373) (lf 4094009373)) (lf 16443613413) (lf 878288798419763216)))) (node (node (node (node (lf 1204359) (lf 1008895937198424092) (lf 1204359) (lf 1204359)) (node (lf 85837127663781805736280076) (lf 85221278613512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953575583) (lf 1098955282677366796) (lf 12953575583) (lf 12953575583)) (lf 16040911015)) (node (node (lf 900803498022609030) (lf 7895981161854204739600) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7046750245) (lf 85222218203158) (lf 7046750245) (lf 7046750245)) (node (lf 128106595147973) (lf 7305649325995941199894) (lf 128106595147973) (lf 128106595147973)) (lf 135805928259798)) (node (node (lf 26939175854089) (lf 83571340443672) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719405) (lf 138004547862576) (lf 3288719405) (lf 3288719405)) (node (lf 65426915254343) (lf 1044925280483147812) (lf 65426915254343) (lf 65426915254343)) (lf 3408145)) (node (node (lf 7822230218758660702340) (lf 918829989951537198) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543159) (lf 1130534363923857512) (lf 4362543159) (lf 4362543159)) (node (lf 6510338135) (lf 9076843027138708570180) (lf 6510338135) (lf 6510338135)) (lf 3178833))) (node (node (node (lf 10000343173) (lf 107215269642304) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552459918) (lf 747682759690207244) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 6125057700878335901710) (lf 1630403) (lf 1630403)) (lf 15906726093)) (node (node (lf 81000833945388945089052676) (lf 7822338300747308433424) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10920724719606016802824) (lf 747687708499165220) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 59928551661581) (lf 1107967979624792086) (lf 59928551661581) (lf 59928551661581)) (lf 958521)) (node (node (lf 82209907429036952849072140) (lf 918820094212669468) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1482805) (lf 1071957876786708536) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 9002893903664964468772) (lf 6510288983) (lf 6510288983)) (lf 3522845)) (node (node (lf 100615985504407) (lf 8265042165009354391606) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717040857240) (lf 74770012176392) (lf 101717040857240) (lf 101717040857240)) (lf 15101313244) (lf 3162467))) (node (node (node (lf 2617368583) (lf 123153758814275) (lf 2617368583) (lf 2617368583)) (node (lf 35736342700049) (lf 85221680873486) (lf 35736342700049) (lf 35736342700049)) (node (lf 1630279) (lf 9076626824669780443150) (lf 1630279) (lf 1630279)) (lf 15973843176)) (node (node (lf 7526974222789667537028) (lf 8264843990133075312664) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59926672416805) (lf 137999849750566) (lf 59926672416805) (lf 59926672416805)) (node (lf 130856783528078) (lf 1044926379994693664) (lf 130856783528078) (lf 130856783528078)) (lf 1040509)) (node (node (lf 14161207443) (lf 7896107270340352737310) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1130538759554515012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007711) (lf 1107975676206186532) (lf 1007711) (lf 1007711)) (lf 3440941)) (node (node (lf 13745439023113) (lf 8265105225299742343240) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 1098953083654111240) (lf 1466539) (lf 1466539)) (lf 1990891) (lf 3391869))) (node (node (node (lf 1122313) (lf 684626316653428752) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 882790749048438804) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 8560027921910960783380) (lf 48933703852103) (lf 48933703852103)) (lf 7852564533)) (node (node (lf 9731956871) (lf 7896017195049270280216) (lf 9731956871) (lf 9731956871)) (node (lf 26941189316623) (lf 1130534359494672422) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 1108015258624950304) (lf 14430134419) (lf 14430134419)) (lf 3350935)) (node (node (lf 117108257235091) (lf 8265060173910305767468) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091735) (lf 138004547862608) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956932425629850) (lf 9076897053841562697766) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473723)) (node (node (lf 101715094462601) (lf 123153759043680) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 639588116121894924) (lf 12953559213) (lf 12953559213)) (lf 16443547813) (lf 918841536031588368)))) (node (node (node (node (lf 7158066364012550996100) (lf 900806791724818462) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 990878240020267148) (lf 1044920334828765192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953509409) (lf 9076897039547911536652) (lf 35737953509409) (lf 35737953509409)) (lf 1908841)) (node (node (lf 11476770955) (lf 8264952072126085890064) (lf 11476770955) (lf 11476770955)) (node (lf 3825524745) (lf 91269867290656) (lf 3825524745) (lf 3825524745)) (node (lf 127556839325892) (lf 9076536757075279380502) (lf 127556839325892) (lf 127556839325892)) (lf 135805122822326)) (node (node (lf 44533509398543) (lf 7527046286976412385308) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622097) (lf 138005219033136) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038939215151126) (lf 1107975676205858852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162391)) (node (node (lf 47830433718291) (lf 1008901982499110958) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362543157) (lf 1108015261108060268) (lf 4362543157) (lf 4362543157)) (node (lf 8523603999) (lf 1044943972181147718) (lf 8523603999) (lf 8523603999)) (lf 3539285))) (node (node (node (lf 11074117765) (lf 954875284275494988) (lf 11074117765) (lf 11074117765)) (node (lf 53328528793629) (lf 828747552983023628) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681079912863791333380) (lf 7305649321597894688782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906480301)) (node (node (lf 112709673787531) (lf 918813497277120528) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154485291) (lf 882795697320525860) (lf 3154485291) (lf 3154485291)) (node (lf 990904631520952460) (lf 90163174998048) (lf 990904631520952460) (lf 990904631520952460)) (lf 860249)) (node (node (lf 79724123619464) (lf 1008892086894460956) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 107762542051396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401625) (lf 9002902910864219226148) (lf 5973401625) (lf 5973401625)) (lf 3473695)) (node (node (lf 100615985488019) (lf 1008906380545622070) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 1107960283042938888) (lf 516147) (lf 516147)) (lf 1843420) (lf 3309933))) (node (node (node (lf 4765048839) (lf 13087260796) (lf 4765048839) (lf 4765048839)) (node (lf 87046200935750735069642768) (lf 828747553117241358) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821732469624815622) (lf 1107963581578280974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1933544)) (node (node (lf 7527046286980976582788) (lf 7895918115857467949080) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 90673421238059478307651620) (lf 1130511269750145062) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395921) (lf 127550328537120) (lf 53331750395921) (lf 53331750395921)) (lf 1040449)) (node (node (lf 29139004465171) (lf 963857190132301854) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 1044943975603830854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 91264834207782) (lf 1810635) (lf 1810635)) (lf 3457327)) (node (node (lf 31337759301641) (lf 8265096220299510841420) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 8560172030501967134728) (lf 2056363) (lf 2056363)) (lf 7315693637) (lf 3359103))) (node (node (node (lf 4899151881) (lf 7379400270195359711248) (lf 4899151881) (lf 4899151881)) (node (lf 1026919682161262724) (lf 85222083985428) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964745) (lf 9076861015148939018260) (lf 48933166964745) (lf 48933166964745)) (lf 134706416615636)) (node (node (lf 96217938911371) (lf 8265006119719660945432) (lf 96217938911371) (lf 96217938911371)) (node (lf 91276186993368266130636814) (lf 138001057775664) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327403610133) (lf 7231871364596804927524) (lf 64327403610133) (lf 64327403610133)) (lf 3178761)) (node (node (lf 86321931657349) (lf 1008900882987483180) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669463) (lf 138005084799056) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 127550328799280) (lf 8389402717) (lf 8389402717)) (lf 3178821)) (node (node (lf 101165338640532) (lf 85221278220296) (lf 101165338640532) (lf 101165338640532)) (node (lf 12684992669) (lf 6051207673089068548108) (lf 12684992669) (lf 12684992669)) (lf 7047274567) (lf 734173610880778264))))))
set_option maxRecDepth 524288 in
private def p21623 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35143428e9d0bb617042e182690c220a34147862905ea0d847518d4d1d1e34947068c99009e3aa469885df0052351c32a8d490da6350c32281e10f8a02043e687029d53125c6a180031a713a8e3088269051e0df47478d249d23014c73e46858d0a3512001c1e10c0e000a743c269051d1a167488d430d0a3a1a737c6a51a951a167538d310052350c7518d0300a20a7c69286850f021f4c3808e6f01013a8e30782691d460a3a753c60f092e3a962f586289d470df474f4ea19c56020274fce811a493a4669c8e8f1a4a3a4474ecd031d370a6c6894e9986fe3a1a001c0530866146422f878b0f221f443e386ff0e46000a74bcd4b0d42353204fc09f003d3a563c087d31d271e347194e9180a610cc13486111c1a0a3c64c836106fa353472f851d0f161e443e887c70dfe1c8c6a181e10007020400181ac9d1f0abc6894e8d86fa0a3a745c5150a32326462dc1f518b53a2634c86630d6a352a342c4310052110470f84fd0d0a352c1a88c729d0f1aa46a64e858e621cea715ce2b0f013a0e0148e1e8d0b00a42208e1f09f2352c2f486849d031b0c6a14e7f8c22383273ec4330c0e145c22f4e7b9bc21e3273cc7790f2939de3538d4c9ceb074c0fc8d4318e614640a68e629ce7159c25e4e7186fe3532737c1e9198d39b6663812d1a2539ae2eb867e9c3f10c42f184fb088114ae21b84991c3d14a629485650a5539a627785269ccf13f42204e619cbe39840d64e6581e20512731c43308be06ac730c35f0f21397e303851d08bd0e2e30c806708d50e261c483cf0715397601a813d1b95396e02a8227035539662f486289caf1f343874ddf801e002c0e3435f8f8e1c8a1adc35f078e0d6a0e7c0731bbd072e0e7801703953956133803f04f1394e25384d28d0f05440c846838d0e172c34147598f961d62051c4d909a2028c0854303857e0c0a728c5f90501393e04e80d49c9b198c3404e4b8202007a148c41b083a0a42724c419070931360a881c8982b15a42694bf9882e10a25fbcbf7182a2fe40938c4c9c8f02740854e458b4a15da6e5c09d01b11a7e6e583e30cd20cd2342c6630d091a6e34d85d10d3d236e20b842a82af08240ab857682f705ec46d4e438c360a42720c4151be916fe4e586d7139106660cc8e408b7b16fc2ad85bc8ed71f3c3b54e419c82235c11d88e09c830904125891a91b716446dc425784ae390412e824711b5390612b88e1048a23fa12bc24104b2095c4a94109883a0422111c2070445305608d810f182938fe04e80d69c7b083410380d69c7713c43364bf7823a04a40998bf69c7309ac163801e91330bdc44c4e37882a109271ac0190bb138ce304845d88661172718c56b09a51e4e219805f08bd1d2e13486170bb11bce3a586f30f261182717c61700ca0a32716c061014138ae3e987009c5338743cb4e278f161f4437f4b1f8d462c7a712c6a31705388e24984791429388603084d29c3f00ec22946678bb21b2c3338576887f10c421f44598866116270ec7d10f15386e70d8e1d19ae0a4c6654e1d85520a7465e4e1b997e337c14b8cd29c33158c2ba84be9c2f30640948d829c2b0484097812d1829384e0308e1180ce134a707c06b18bf01cc2694c5795662aac3568aac98ab10c42ee8485087d314e0f184fd121931462d085b881430b14050810a97e72fcc095811118612fce5f9811f180d037e0a8819281b7036c00680de826f137c12381368f6f106c3db48cf8b1e111425f46f9840a10240d0822a846b082411a442f8df21cf20ccc25904a6091c4674195832a003c0cc442d84ce00e42fb834f04fd026621783c50859025e04c800b012d1bb600486ed0dd51cae3e7872a8d77187c30e8c5318aa317c628852107061a7435d866318b9315630e86c50d72315c62a8e0b8a42382a706c26906f60a3a705c3830e8d382630c8e078cc60dfc34e4e058b1e130a62dc1510399314e6298c5b0d5e3142629c6b10d5a314a701c43504ce011c00f4e018b1e15da3e1c7d30e351eb63e887c28f5317e402384508f0f1eb43c347478cc61a7237bc6f70e8d029610680a48f471f1c3d447398f461ce26ffc4a7097d1ebe3d787389bfb186c1474dfb84d20a426fcc151038d37de1ff81828f5f1f843d7418d831a05ec00f418782ee061c00f4df5858a0c4a0c1c591030537ce2c7850a821316a41048109046d37761038ddc9be309a430e82909bdf0fe42154ded8f061c263e687089bd7081c6ed4de98f0a379e3e3871c8f7b1f343de4de58cc619fa6f1c63f12f937863e987809bbf187414747d58e621ec23aac7d90ea91e8e3f087d48df31be43d147a58f4a1ed43b74ddd8b26376e1fc82229b930fdc6e440d38b26034a6ecc7630f9e1cca3edc7630f9e1f6a6ebc2c5061d37562e486989ba7184c34c4dd187ee10926e7c3b30e2d373606882229b9709ac13683e29b930b1417846fb8df61c6409b47318fb21cc20abc15704691d863ec87609b8f0cac16283fb07c53716101858904291e861fe81811b711bf637e87a10a3d370e193836c8f6f08240db82348dd31ba43db85c68ebf1f2c3af475b8fc21d6a6e0c151003d36fe10482368faf1f643eb4dbd8ef636ee3f087388e831ed43a047df8fc21f7a38bc3f50849034e10380d307fe088a110c7310fb21c5a0c1c207030608826dcc207044136de31783dd0aed) (ReplayFast.packedGroup 6 0x191a38ecd450e3a184474e471d8e3a34e2379c46d0c511a1e379828489b3129c2bb44d589aa159c26c464b9a7210cc001846d1a8a192c6a1847f08e21a1c5e18d311a0600ec756805f0c12025430681d303ee07e46a68c9918e6145c0a68367035a1c8c3e3879108c11c2e3e8870a8e3f0b642ef84b71d1d1c7600184751a6235142368ea48c97192c69c470f806e0252325c70f0c951c6e00381a88e1f1a1c6a146eb81fa025a343c0031a8a11fc2388bc31d5e34c2055c7e10ee20f0a001c0ab0006019c5e180731d39000e0558d390006019468180611882344c17b860900c63264663811b1a86170e0ee8eb8868f183431485cb0d3108de46e85c311d9000e6a280030155006633186968007000c6818e9b1785000e5e18e9f003201bc035868700de32646a1806b18823a7c3088d39009600646a3851903c22b1c56286eb046e00046398003076e0ee414583470696105417a83e3060e3524759864480070d841be80031a991bae2198ac7158a020438287790f2a397c3228d4d1a920df41db83b905160fd420a830707c60d1c1978c730d3a145411b468798822f0c69c8d4719322f0c6208d4303a6184466381470d0e0d8414582f51d72181c7448d4c8d0f32646208cc7044e2b140018d4d06fa0a2c44385c3883a08c211bc025046e0202287c7790e49116e1b081a88683170422e42378e0a1de43ca81978866116a0a7c5e91bc902ae6a285c31786053c08680ab0c1e126c11b8e59012e024c6a581d303ee07e401d80351932350c6398cc71a62303c0cb8de9068102ae0a7810d0b862f0c055850f011d02ae6a285c31786053c74f810d03a607dc3438093093a02aa343c5c31786053c74f81f703a6043401d80ab815634c2287c035181e331c0938d12829f170c5e18d450a1e053a289c269039d143e3078437093611ac28785211a86353472c8e6e8a1f183c21b849b08d6145464c82371cb23a9c3148d310bb6143c04a8037006a31cc6a181d911a9143e69884311a96074c0fc8d4318e605c466384fb029a00c445684410efe1e143e887c70e3e1c7472d8341188204f460742379a4a183c24d86290bd2352c35e8d42832f008401d8e1f1a6105c6287855d0a25053e69c85c31786351474f817103a61bac64c8e7f1a061c6c24e8d431a62053c04780370e1e31ca0a7c60900be074c2198ac50112331c0f18c7302a2053c22f878d0fa61e0411b8c0f005e387c6a583510d0e0eec0cb85911bb508de02f8ac5027a344c62082f71cf20ee411b81c68e37074c04a803718e6350c387c1e3198d1bae6a181dd198d141e75b878e82e335142e18bc31d3e34e474b849d1a8634c40b880ab03ee023c007803718e613f4437814f10e213bc285858b10ea1b84439414f8a2a145c73881cc8157350c2e18bc31a7210cc64c805d0a32053c132860908be1e343e987810dd61c6c283808f004200dc01a8c73181e053427e800902da02ac21e45078a3210cc02e845f0f161f443d3878d0fa61c6c0fc8e7518e6331c0a6803109fa05b411f8550829f34e46a18c990a3201746a285c3178610cc681814f04d2184414781f906c20df46398d4d029a39820b8cd450b862f0c69c8e9f1d2e12746988d43011a1c3c2838e7f1a06182402f8c0f005e10cc0a28e99076e0ee419b83f502e20d447458d4b08be39ec70f4171998e182402f8c0f005e10cc5628c73043a13f4108817111a61c7414187c711a21e4407c845f0a2a072a283cd450b862f0c69c8e9f1d2e1274698870f181e00bc044808d1a8610cc5628c9900ba14640a7860908be1e343c887d30f8e1e0438d87231c3e352c663834118e60d441db83bb06c206b40a581970322141c6ed4341805e053427e821102d9053e69c8d431932146402e8d450b860e342198d0304d21844147836106fa35342948e5f0f220aec35287c70ea2352c39187cb035a1d940a7814d068231cc1a888f68e1f34e474f8e97011a12746988d43158a04f46898cc71882016475a8d030c120bdc75c8c991d2a39e41db83b9066e1c3c63981511bf208de0e685a7082e08da387c059086600c427e8e1f1a963af422f878d0f161e3c3e987d10f9a1c6c3d3870f02de05c42a88007047e039275ec5150a2e353475dc60d0e8d39e6304826506c20dfc1428d4d0e9a39e473e4e959882016474a4eb980b210cc28c822708be398c3c780071d6f1f3438780e49d6b31046638d431a722b1413486111c1a0a3c64c837d06ea146411385290462237a74bcac51d2e024c01d8037006a34c46398c0f1a86331c27e8211115a3ac443f4e979d2e32640fb8095007600dc01a8eb89d2f3a5c681860900be3ad46078eb7012a00ec01b8eb99a6223566398c0f158a331c1088d4311aa13f410f859112053ade21981f9010e350c6398cc70a320534015821108be1e343e9871b02da13e427f84fd1a9634c42f48453886a114a75ac035027a02546638c41044e39d274bc2690c220a3c72c837d1d2d3ace0748e570f1d3ac62c8821e8c97340c7588d24859b1764166864b06253ac614c8d129d271e043e9805f1d253abe3088ead893a3a92755c03109fa053422081ad0efe39b63e8871e8b8739b42e14ea98ada148a342c43500821a12751c4a709ad3a3e31586348bab0d440ca45d38ba6175400f4d47822a331a342c4bb08a11916302845c8b87)) (q (ReplayFast.packedGroup 6 0x534015809b0dd922c645788b11d623a544454eb192923a6411385af19353a6666485191901351673a8d451cc3324c6608d231cc2349a73acc8f1a0234147308cbc9a8b35141508c9d199634f4730c5af0a32275a728c5f110e9252669d85af198921fe7288e6083ff000c10f8e9b00ce0e2c3e88e8b066a172401d8451094e114c26b85a90b4237a40ff8145111622c40fc8d3910fe252411f8c809293089c73a41ff83fe0e2473181891d322522752c0670f993a6e75280671d363aae26a860b1d593a9674d87cd007617ac22984510b1e135432a88749d3f348c23b8d269d3b326c23b8c969d37000c74d80670fa53a6e01d814501252b0e5608ac30aed25261cd89489d33270c74c8d4c92930e944a44e9985423a5e64e822719953a562d482329d23326c2478c9c98eb31dc2478c749a9b323c1138cbc9387324c1138cc08fc312cc21f4341868210fa10fc7e11d22018c6a687cd138600dc01a803b043e000a748c0631a9a1f344e1803b1a8e000a746cd011a460a646884e7f8dce1dfa6a6cd4d0fc3018c4e1800f0fc1390e69e8d01053a34426a6ce430006270c007803b006a353401b821f810e087c6f4cde91856044c600421f915e23dc71987cb043e142c458887f115a14bc6088cc9042231d2721c9c3001e018c3f080631d161f4429080031386003c01d80351a9a07dc0438e8d1786398c7218de91cfd35360318e791a9a1f443f08e8d83ee35166938d451a9d35366a68d3d090a34ba73cc48f090634d24e1c9c300c6000c73c87cd0126025408681f70f96349c6918cc10b5e11dc4eb85171a5a1f146e88cfc9d17185419a4e89988a11e461f4e799386018c0018e790fa6024c04a810d03ee30ec6938cc11a52348c02c85af1d0317fc6e6845c9cff16bc4584e799386018c2908e631cef07dc04a4e75999633243568cd09ce3332c2478cc89cdf310c2478c449ccf34142478d069cc7349c730cd2d0d5a34a272fc4b318a9353623c846f1a69270e6a6838d00c6000c6648e430f9a38bc3e58cbf013216b421089c286a70d4c2844e518d621b146ac4e43999238ee3628cca9c6715942b684d29c5f332423b8cc49bfb054462681cd0836168c6df4c4788a617d46234df18b1a087a6f4c11d02522fd23e9c7d31a7611e46a74d4d80c6024c0868d4d0fa2379e26a8ddb8c2e19441464d4d800635343e58db71b8e0e342d78ddb19f6107c04c89c29bb70a646888dd1998e37363c7877509d536de6db8dc79a0a0a6468a4db788ee344414c8d009a9b1f346a5cd4b05420ac467d4bc398a216845e14d4b9a2e0a646834d498c2e0a326a3cd471a7611bc6994d47890611dc6974d45854234126a1c58b18a131061b081ca91db379c00447e18392073420d87d98b5236fa3e9c48f08ee34f23e8c61d06691f3e08e813318711f3630783348f9731442d088ec8f8f1abc6ab47b983b23aaa3dac06f1881118602b84608f370174731429184120a423bec6cd1b6d1de62198e5e842b080c10a4229840a08a2116c20504591dde2c98dcc8da31b1c368427384c609ca10bc203042d086610182188427080c109443b886210ea21ec4310879110e2188442845f0814117422b840a08aa142c2650509117e219845e8dab1b2436a45dd8912177239bc77d0e6d1cb63da872c8deb1de437a47138ef21c4a382c7790e091d463e587508e331f2c38c47638f9e1d8a3a7c7cf0e9d1bc63ec86f08ecf1f843b347458f8e1d123bac7cd0f351c1e3e987068dcf1f4437345c78f72171a1e1c77507851dce3bb83c28de31dcc1e140098de20022377c6ef00111b9e37380088deb1bd40044d39840e3ac2322c0590c890e2e21b838a9a6311fc7484d2584ce3942689c2691c5d340e3658e3a998f017c719466d882a37420adc20b02b518be365866c851b09a4146428b84d20a2a10ec2070439087e103821e8503099c140427f84ce09fa13dc26704f509f6133827c851309a4144444f886a113a22ac43508a911ae366862e866b10dc235426d84da0cd213cc26704f108ce1048232846308241184451886a11423e2c06f0f89148630c8520993301bc73f4c7380e637c23d4c4350f51310613481cb01f20a22607c1af003d0bce385877e81db03b400f42ef85de0f241794bc38abe135a563c6510cb12b160ae81fe8bbb00c42ee47498322007406a40039a26000c3a4829d1a051d263a480031d0234944698e7691ef156c476c55f09a51a162f8868491ab10646e3428f80ca09a47178617060e0c2414748d380ca1c723a6c7790e992346113809b01cd0a3e147888786e60f8a43ac4a7098521ce3c78e5701d51f1613483831bf90a46134829104611e2e2d285268f0309a41be861b05151dc625384d08e3b09a438e45dd886217747334441886211023b2c06f04d20e0c72147498e92344a0e7c26906f6073a3a4cbc30566000a392c3f508551c7630d8e8c8c9705340ec81ac80073514001846d0c96183c72c8d4b0d6a350a387c1f90e1d133626685768a4310dc038852108d51a1e2c7850c8c97192c0258d390866351438e8bc300c601940308c991a06310413286090e4a182c3068d491a9a0bf428e83670d0d1c9638e8bc31a8a000c69c8ead1a6211c46a14723844e03aa230c2f70c12099421987230f8a1f243e687790f1e1d243898461050a069c07547238c56) (q (ReplayFast.packedGroup 6 0xc6978c0d096631346fe8c5b06ee0dfc6df8d410ab6159c25f89e50d1627824abc22712ab3a543e588909043341c4108d04929f16cc27540e79a0a001e02c846d198e1e3c3c88e5706be074c6648c9b023a089c07380eb000e0a0c0d4490598aa0d8e1b184e691f707dc470cd4f0d82349a46ec0b7011a000c35f8ccb1d2e047445881f9103d22c60018ccb0b5e31dc27e8e951122350c447479b9d2a237a300c4570c021afc3cd48ad800622b4275479b993a3a5c63b8519029a1e6a456c5ad000521ce35f8d06907b16bc27548218d8a33f240fc6c31a51200e05b84990d7e34f23e9ccc709cb38a4272469d998a325c11381dd1d2a1f2c470446186a21422179c6c31a4508de3618d0c83ff1f3c61540b7816e01940ff8097012a00d40a2421f9c52139a0bec17d02b507560178e5e816f075405b8ea5043e308c23081ff185608dc0ee8c42846f0bcc61f41d588c207fc10f8237191e353465e81d503ba341211bc237000607fc10f84610d3a331c3ca874d0c1201644018e950fa60d8414282f7197e077468a45e38bc61102401c90503aa069c113828505ee32fa34ec097021a1a7211bc0b71d4a340410f81ff08c2325c5608cc5044e08dc0ee8d3a8fa71f4c4ab81a113691f4e0d281a3129d02de05b8c37188a0a7461c42f3920a146462140b7843e118405b88b103fe025c0868e431c360bcc11381dd1a0a0154663878f1cae03ac17b8d14846f237411b82310506106c47d42f3920a075428c82271991075674a88dc816f11840ff821f0006019c7458097012a0434010803b006a00dc05b419f9a9e146c6ac40b79d2a02dc02a87d31006255c410819f05e6026c60081d517f9200e02a8e97044e35340ce81a31802330c132883d0136207a3e9c055100623741138d4d18023334758809b05fa1c3407440b7993a32545ff8eb5013612cc05b479d807617ac2284713823a047c65f46018c02182469e446183fe000c38984611cde310c7528477187d1c4e6a3803b00ca0252342c60d0c5111860ff8003043e21cc3e98097021a351c01d85eb08a212bc74e8e2f12ba0514342871308ee34146a884611aa6182c3144713844e01540018d0112920bdc274c0eb09d21c4c3ce48739a8e00ec03380948a1f08c420d841d051112e61fc8db88717105c11841ff871607fc61f821f1846310c28c84b91d850de60188e1e83ff07fc1c584b9043e22b404183790c220a3432884d486f3087c25c838b115a04340ff8003136e07e41bc80590d3a143c6648d051a2a089c66382f710e5143e001851909aa23dc3e58e950a1e182c4ac89d31cb2319c27f8cce8d3b320464d8c8f0bbb16bc6e84379992e31c466285dd044e183472c8ead0c5205c469f8d2f0b96140434e895506f208c24dbc9b71b8e349a4dbc003136e1f2c74a8e751cc2256414c8cbe936f324c64782991921264664d8517193d177664b8d3b198a25241c4822713ae3af44ab41ff83fe0e2c0328de683ff0e2c25c81ff006a074c10f8003136e07e44c88c23184230ac6228c37188630fc300805f0a3216bc22f878d0f2237843d185dd188e30f24c8c38b0972087c4c848b19162323a4c8c0030f963a5473a88b113222fd65fa8d4e9323256470d48b1993a0a7464848ad800613543e58e951162319408e80e3115a19444c849b7871612e410f89b698cb222c4ab811d115926de00187cb1a8922b674c8cc48717087c25c88ad00ce3a2c3e887cd0716000c5e18e95136e386c4ac8d4f1a0a2fd614e8d14936f326c64e86ad193d22b64568c428973000c6a38003097226dc7558e88936f019c3e68e6e92bb345423b8d1091a3019404945a18c1a006225cc4b90b4207e400187d31d3e3abc6db45a1897207fc01a80030fa617ac22984510b1e143e26a8e330c16396428644b983fe1a1401a821f0006019c1c587cd0fa23a2c19a8e950bfa172422884b909ae168428781f90f91143e0e9850e8f93352c6948cfd053a3432287cc751ce23a44733814d044e143c6a78d590b5e146c4ae450f80aa123c6a88d571aa618ac1b382fd0c8e06a428787c8816f02dc72f481f9cfe397a179c0e7103e395c37741ff83fe087c0018d4705e62fd461e8c23188622b461f805d0a32234462280031a8e3b12468c02f0bfe397c73d845e915b019c3e68ebf18890bce00182f303fe351c75c47c789fa22b2179c0031bd20bcc0ff8d471d6d0e2628c851b1a810d8e3ba878285e7000c0ff8d47043e019c1c587d11d16000c6f48bc31d2a0bcc0fc83891cc60d8c46887c71a9d23464ac8e3a86c7320464d8c9f191e16bc1b189b685e7319402a8e791a66353c6088cc911a200bc1798e5e9cf301544ac8ccb18ce330c6008cbd0bba053401584310136099473f4959844e16bc4ac4c6597fe326c64e8c651d6a325404d85dd005612cc05bcded016d351e6a380670f9a39e469984851a9d07fe10f81ff1d36000c6218ec1188a3b16621821f18463a9461f85191d87000c61585af0f96275a760cc230076074c75f8c3f00ba14642ff845f0f221e8c62385af1855311e2a886b909f2311a75fc38b0d5a31220ffc1ff1d363ae60018de91d4a3ade10f87cb1d6d3ad65ff8eb5190107fe0ff87cb1d713af62d182329d73000c6f48e9b043e3ade0a288b09d6b084463248d19822234464d4eb180ae09946338c011902) (ReplayFast.packedGroup 6 0x2d60e98d890222026c65d8055014e05340158ac519ee08440b68d5b05de098c16a87f1016a1c24377416d997605346d78039085a024c6da806709fe368c294816d086614643fc88ec89d317e413e44e580c607dc04744c7807209e2260c5a51d4510ee03383b98936024a1c4c5af023a089c0cd845712a90dde2d482348697120c6d4434183020ff42c98db8851f356c6c7842d0d7236d20ffc76906d906b6260855f098d03b630e80fd0519039e18586171bf502de0a880ed1899015e1858d488003000402b81ff0005000602b8001016e11b41a08c3f01ce0ddc611805d188614641c488d318921de43c8835f09aa296c52c80650c2e0a3c74383610c96308401b834b011e30ac0a281dd043606b40a581908713015c62186c318750dde02b8341187e000405b8003188630ac23687c51892145c2d786071b9a1162073c0571886015c0738c23185602dc0468341187e000c2d7851913690d9e1d8842481cf015c61580b7011a0d0461f800100061f1462180e718910d061a0800100ca187402b80b7093631141bb8c23051a19446218c2b03ba000c2d78bc306ce24421bbc1cf0d750d0600080650c3a02dc146808d00ae126c6228341184619440018c43185616bc5e188c506cf146c62486c50e3a30ea1a0c1f70d750bce2098426843f00bc259821e85230b8c3ac8772843f139c3cc87971bc238741a041db80b2191417d8eb281d70c4c1eb82cb003e056c04fc5650ada135a02bc001013e234c02b8cd10d52332202bc001013e234c02b8059000602dc23681db193203ac3c7845d032e1a3c4c885191aad03ae0328611051a0bd408e8e570eea20f407541db8006047404f805700b2000405b846d03b6353c68a85ff08ba1e3c72b80eb05ea0bec6898d5281d70d9c0758c9b044a07dc1bd81ca83b7000c08e8001013e234c02b8059016e11b42d78e811041027e04f8cc10d86332204fc00300ae000403280b708da04740ed8611093a0a3417a821f0f8a067c32a82911a66326c6a883670962027a148c11d00b216bc3618d211a56270c25884e8843f02dc236805703b61274001811d00b20a4432a82f31a66355c6a886070962087c22e42f38caa16bc3618d2d1a4234ac73e84b109c9076e02b800100ca076c05b4291833e015a0edc003023a11b4470887f0b5e186c3e2828d05ea0a446948d17083e076a148c5ff0d8a170c64942618ad615d426941db993a3a5c0ed836704c21d14388419f88ae1352073c5170b5e26d202bc0b700ae039c00086c11a4e234c3538d5680af015c00086bf033e34f41bb82f30c2233140328c9911a60a421bbc0010d7e015c05b819f1a7a02343618d23193218020cfc001016e126c1bb881f00ca187414681091996073c4698c9d1d2e067c0ee88de86ef0004001811f016e126c24c8d35011a207c0e781f91d2e22c2148cc970522089c0ee838911bd0d9e02a872281cf34ec24d8d4e80af345405b80011a22126c68b86c50d5a34344698d1e800f075425983628003000c00081ff0002310c00180b708da000461b8007187e177461540079872126c14e8c448003015c02c8003016e11b43898001197a001c683849d1a0a33fc2d784eb0f321e5c6f08e1d08ba19140cb85c11a1614c432a843b09623422003ccbd00b211b42ff845d0f1e1dd427585af1a090006001871300ae016400380b708da1824663878f0f2a395c3a68377093a0ee417b80eb01ce1a740008cc9044e326a000c059198e1e543a6860905ee0a141b0878f1cae039c07480010eea1e346f08e1f09d616bc640836712b91a76661822719290ee666387950e9a1e3c72b8713197e345468785af0fa612c468c83b9192214640ee82270f350ee6304805901ce0bf432a8d1a86ef02dc23680570006331c3ca874d0f1e395c304871300b2001c1bb82f701d6039c14e8e9686ef02dc236805700061c4c65f8cc70f1e1dd44a740e781ce03aa0f1c5df013600bc16c80b91bda10fa04fc70b0f2e139a02bc0b700ae3404682849b10e5015e00380b70006015c24d89491a761a7405b800700ae126c7468d1105ee34ec66280031292127403183b90a7e078c638803706ee37f462681511092212c4cc841d013d0ee60018949077237f4626810911e10ee66978d3b198a000c4a48c710f9626dc629409f813e0c3202bcbf500ae000c38980b708da0ee470d85af0d7e345c74b82f701d61c2c3cb84ea87731f247218007100622b40e583b9082e1f62456c37f10431aa46ac4803853a1ab435c8d1f1c123472073c22518820a12003c0b7011a000c3898007197a039c24d8d051a0216bc4e940e7800e000c38980b708da341c40180590bfe11743c78775115a23ec0734803800e02dc6808d050932208467f81f711b9001e0018713016e0234236805717fa07dc0fc8007093612743008cc70f1e395c4f08cc70f1e1dd4460460180061c4c64b894912ae3312003cbfd03f207dc05b81d308da000c4018601000d200e4018bf497ff0a746a7480397fa07dc46e88031a6a0a746874bfd80061c4c05b846d0f92126c7468cc70f1e1dd45fe8bff0b5e345414c8d2697ff32fc14c8cc097fb13ac00149e19a2a332464d82f70e45275e2c984b893a726d428c8c8f03ee1b0c67e48c1800613ac29b8541118226de47b8e330a1526d63e588c492bb334475d8cce86ef)))) (q (q (ReplayFast.packedGroup 6 0x2fbc6308d890b8236c46d485c31b1e009c0ef82a71ab5077e5d08b9f051e185c7438373051a0c2418383e31b5200245f78c611b12045c2f683190a0e0d2401f8d99035a09ec60e814307ee12cc45f88bd0db62292013c5c31b1e326465d802700122fbc08b804d001601cc6d1847b054e356c0ef85ed0a1e09fc0408c7f066e0d3c3808703029a36d43e1877502de139c27c8501095e11546cc45c380120abc5f745c180120acc5f74453808e114a283c047063113362f5850689931324266453d8eea1c0a013c00917de008401380251ab631fc287c5ed08b70d3413f441f8bca1f821dcc32b070d0de630784971cb10a3e0048bef051e116c6d883790772307401f841e8773116c6d8802100122fbc6c4829b055e0a9c0918d751b1e356c64c8047008632ec6cc8c7f009e075c04087030eea36a40048bef024612cc273437986f2356c2f6846d00122fbc6c4829b1aea1844314437980120de45f741df80122fbc5d08b9f0bda09fc0ef8cbb077201bc18c41df80122fbc0ef81d71b1e0d3463f4507892e114222dc00908b62fba22fc61d0519116e1598d8884bf18140298023024a097c22e428f80122fbc147841f9ab60de61538d88851f00245f783791b1e0a3c1dccd7507130a6c6c4437980122fbc1578d88851f36cc6c48da900122fbc5d08b9f02620acc6d885ed0632326413f804b00e601ac65d834d1b46318463f847b004a075c322825f9c4e0202003c12b000d07762fb827e80b7184472c402b8ab6149a004c00900ce00ac32c86151b623624563828d00b500ae004802b1ab607562f6849b00ab183c314400980aa368c6d781d5001236a20b6c0631ced00265cf8ba10056356c0728d751b4600240868daf0bba33da072c03900ca0c6205ac5ed04f9015605a8db0805736240728055093a00aa02ac00900aa36a4072813d04de0bbc6c48c1d05aa097c0ee816c84bf00ec24c84cf0cb217ac3ce81a908a501566c4805502db05b465d420f89de391202acc6101ca00ec004810d1b5e066c02a8da919ee16bc107825f1b6217ac3ce84530b1e0a3c23b8da31d4a0d2e277878a851f066c74a8c5112b1097e1548d88841f11b424c849d1b463a046d841dd833636bc6d185290a3211dc4b841a98b1e21d2072c1a9197636bc6cc8cf703ba36241498d7500ca0aa46d886111d0e0d8414682f5054a363c01985e504de00246d4848301ca318409e8c1d05de06b414782d5096602344b740e59b5e16bc24181dd0012043411380e50e861dfc12f81ab0882387c1078c7f09f236d40fc85d481cb01543858e6d0e360392147cd9904de362460e82ef035a0b5425988e6835305b46c44009835200220eac4771b5106ae27e84408353018c6c48ba1173e05b46ad803909ca363c158829908b505b61548293054a36c46ba8c991b1d00ae1548db08013002460e80350056368c03380b5077236c205ac16d1b5d016e14e8d74805700ac6d78cbb18c236a41c48cf68057002460e8035197636bc6c480610126023c236802b1aea016c05a8da30a32182422f878d1bc20a646c781f918fe0a4c0b68d5b1b6210b424e8db506f2366205acd8909360a746d8402b80c2002460e80350126015c0158da309361962015c06100ae36cc0048c1d006a024c236809d197636bc5d08b9f00ba1464302845f0f1a37840158db1093a0c643088d991ab60a342f28033087e0c1425780d91c7e0ffc176402b8c3e1962004cdaf0012318405a8061014e3624049803b007236646ad82ef05aa0d2c0158892816b002463080611b1202d46d1849b1b62196414e80571ae902d66d78cbb016a115c28c8529035205b46d841a9814e12746cc8da9035a12cc45c416d9b120ac4154828e816b3624015c12719ed002665d8daf1b12026c08880b508da05b41128009035200dc015808e835301546c4806700ca368c6ba85190c120bdc283845e805703846c4808503f233dc28782311b1e107c6ba841d082e2262004c2251b12044404d8cbb18fe05340ec802b03aa01543f287e700121bbc1af8e57035206ac07283610a320bd417b8da318e635d20eacc7f1b12044407080a7010a33dc2878231042235d41e2841d05ee087443d416d816a32ec6d7816d0116021429e8c7f029a00ac0ea453d9b122e845cf81f91b1e0a9415882991ab6116e6d883191ae9075604281d31b12044404d8055014e075463f8cf7044e08443f587ed10f200246f88d3906be2244447852f1cb50c6630885ed1d0e0a3413f88d504f907560e980551b1207e467b8d8f044e1fac3f682b105321bb46d88d750e42184422d8e8682db02d46c48111013632ec02a8daf02da368c294851910e2077467b419d8bf209fa0b6c0a70932126c6cc8db11b5206b4218802f096607543fa888d10da1dfc0ce86e6816b362408880e1014e32ec6d780b502da0c642948067012200e401b8d5b05de31fc16a81d910c90c6665d83190a9e14ec4384319915e21ac0d1888a82db36bc0b68319115e14fc43543199b1208c41e283d1083a105c17885c10a7a225c4538319113917064338869063221920b6ccbb1b5e14a42d380670a4e0244277803b006e366463f84fd03b221ba05acd890222038465d8daf016a31fc0fc8cf71b1e107c113816d01322222131c3f7084a0f44178416d846208cc75e84170b4e228c4548535114d) (q (ReplayFast.packedGroup 6 0x17841878273054e0acc157863506f22b3c5ca8603166d18d61ec8571146a293451f86038bda184438e860286f3158c2ba88290ad615c43be83dd07a617841878273054e0acc1578379098a0c4c1e582f1024623b416c80fd1129180e2ec844384f618ba1bcc01100260f642b88047008a28d45658abd14d618442f5871d0e3e17643178e5906f211b4560825f000509ce1ee83d30bc20c3c2b1856b0aea15c43be88290022004c1ec8273088610e44a482a9054a287c50586110bd61c742ec862f06f21342221c27313f20b641e583dd05e20f4c2f083130aea158c2628a0f096e03f44a7889484e70f741e985e1062603f441480391056158c2ba803b098a0f2c1ee82f107a617841878919040e15ac2b882731292290415482a5168e2c844698c9916aa2a4c5a185270a3624844ba80af112d09ce1ee83d30bc220a401c882b0ac615d401d84c5006e0c3c17a802107960bc41398a35096e2254095800284e70a9447685df0c56081c48f86350f761efc3e087ad0f0e1bdc323844304e617f4301816b1d0e29d41be8a86923315d4103856314a6289c16c803b006e13145a78a85096e24624a7c9f90256285a4a4c949008e00ec5004949941e00e455f48fb8262048c52348d586f6377a38fc20b0412074c0f281d7157a2a341bd81c68bc31c7c2f088d51402237c159828d0c222b2a46ac5e10e3e237c15382a9051a184450f45e18e3e178451a82a9052629344628a368bc3158c2ba8829007613141e583dd05e21c7c47d882b0076178455f84b712ce0be446a8ab68bc300ec15482930bc212dc5a388c515b9178614985e1006e18ac010820712ce247c31a831d0f82225437b808711aa09cc473816314d923ee56782a9052623ea38fc82907960f7417885750416081c2b1820d1c06010c262871f169e294c54284b705b2246648f8211156123ee57a8b95118b1844146471f8ac615d4106820b1c061314414803900420f2c1ee82f10e3e27e414d8a37051a18441598a4c8e3f0b6446284b70bbe1c7c4b387bf05f21e1c21f88d51406121c57248d5851a184432c48c5941e0a6c56e828d0c220acc5a348c189262cfa415c82b11822942415c2d505b22b32414c3cb07ba0bc42ba856310562c5451d88c509862ae416d8829096a2c22462c3cb07ba0bc42e6c20b041a1732415c8d507960f7417888c50aea158c261882b146e0a4c14e8a35016a2932415c20b041a0b6441488ed096a380c57282930005173613e82670b9a007a414c20b041a20a4415801e91db23b425a84b1148123b652384b7167d238646e849d11bf237c14982a71405237e55b829b1401237646e82a9053a2ada46ecacb05262bb246ac3cb07ba0bc4462820b041a2bc446a801f04ce0a4c56648d587960f741788a510aea158c21a84c51696237446a8acc91bb173413e48c58aea082c2b1820d04d2007c21a85cd098a231452888dd04fa2b3246ec4351696235616a882b09662dd2462c5630aea10d426288c50ac615d421a84c505ae20ac46a8a410962291a46ac43511a923162e68435118a0b6441588d5896e12d459f48c584fa28d2460c2d71469202e12e880a84f70d3c13d48b18166085a31bc6370c761762457c26b04d20c32456c5810e21229e277850a914b0b2c189413b864201ec09d41c58836169c0e2823491471604129888e913b106c0db82308467169c0dc82329133169c0dc82349127106c0e18230911f0fbc0568216911b202c43ec87d047e2222405c253048e24623ffc7ff0492202a445c0f708d2135218ac3c910fd0c4618a83d1062120861fe882090ff03f4328831290f70c5c15f82e08b1b16342dd487581c208ba3a1c5bd0e8521ce1d880988e871d0c438c6dd0dc22772437c61b051521b60b9886b89ee056a433c4691ca521961fc8366909701ac14448498a26135241ec76306790d0e1f48271074a0d0a256c4ad014920860c0821c85a30b4419d475386f601bc6fc47438e86276a16fc0ab0ea60b7a40fc06f0511200e2f9827a8ff30a0c17f47db8fb60cf23fac67506851fc61e0833c8fdb0c9c1c9833c88530fe421440cb819637722c2c6330b0a1b423f2c4ad0fc90a1e1438e488fd718f431c85d88fcf0ecc04c40c5818a02f400f47e581e202923f0c56709851f663b5873c8fa7185c14547cb80d60c4a3e4c2951ac51e7e39b879e8f37032410e82f105d605fc3c5479785d61e2e2f9827e8ef30fdc215477387ee1bba3a2c4ef0a490dae141836a8e871b5c4ec472380d6007a390c469037614a238dc41308551c5e31f80cd05e11c4e2c68c508e23058c10a43d786ba0f5c176470b884a0f44176418f831e36e2377c41508550ce619380aa85c70ce4171421982d6086234ec611051507ae34e81ea8dcf17dc13d46bb8192088a34ec7310e511a3e20983ad0e2d191602182788c0b17b413d436788260d9a09bc0b101c60c6c11681370c031c6439f45e383e631322eec5ed0bab00e413e45c389363a921c4c0691b81054e0a9826c81cf01ac073428f8ebe1dca013c5010bc50026013828f00ae00246ba405780d6015a004c00907122fba0d5c025091606aa2e0c03f04f9114e2fc84528a1f1e9428f40279b1200245f78027053635d21b9c0430a1d0d56005827e863301bc7064309808617dc1aa827e860f010422741df8bf2011c22a40278012) (ReplayFast.packedGroup 6 0xbc273821f0f32001438380b8800f0114008800701da02a40f0c5750ad6058632a84d0815315d410582070ac608341048a4d143e2dc45af802311f611ec219805303c214f416a8acb04ce380c25f84a3168e24c441c883b0152007c0218a8102c21c04040829b055e074c0eb8aed0ba62cba0b0cde10dda058421e453d949a287c5b88b5f11f60784029847b004615d410582070ac608341538acb04ce380c25f84a3168e24c44b7883b003e010c13a8a81134e058c0b580811c5610f20f0c20b041a12cc29e8b4681db001c022820b041a03b450f81e10a7b380c230c2a715950786022800701da2dc450f88fb149a0834105843708c209a400f8021168e121c25982a71596010c540853d03c22a6229ec1cf0bad078602781d70a7903b60088655041a082c21b846104d2007c01080450aea0f742b583d30ac615c475384bf0a8a073c22f871d0626149c3e680ed0b6e23ec0f08b7916da2a543238b8083c315ac2b8852703c22d3c5a18b550c8e2a4a0f0c56b0ae2149c0f08a4b171a12cc31a41e188da192c52a8a9b0966013c0f0853d89ce14f4040464b8c6a12cc5298a310c8f146c36988c68c6b22e434588be8b6f15ac2b885270aea158c25f89f9142e283c4fe894f143628ac259851b11711516753804507960f4c2a284270b6e0abc51f45b78aea158c25f82af0ac615ac2db8b2716422cac25985ad13ca1b7c4e245458a8a286a2f0c6850a4d11862f0857507ba15ac1e9820d0412180c187846109ad180e32a80108bc3001c0228a1f05362bb22ebc2af165d174e46a8a988b9f0a9c1578abc8a8b1b0c5054007800e082c10685451c06173c24688c08b9f285c2428a0e8a8b0114159837888c305240854007808a0acc0228461141e27e40038a16896f15d42b584d083b7026c08881da88c30114105820d1c060de61548a0086bf082c2b18571041a2c040c98a710a1613f40ec8809100e007a0c9c20b040e158c2b8819308c20642022cb0d008a1afc58842db80a601440278b0515a6073c54842d9856a0ab457e845b15710b3655c829715a5011651d85750416158c1068045059a007c21a8b01161212fc2598b0d161215ac2b185b70b5a2102166cb0d0796081c2b583d30ac608242db8b090b5a205c550842b104a08f4418427b841608342e94045808a2c0451d8b091c3212cc5848b0d0ad6158c2db85ad03c7279436b89e283571b4c4e8405b8aea15ac305860f09a101362e78640808b011c01d80451572281c538856b0ae20aac14a8afd15a61c7464c86111d0e2c745488361009e2c34293851b0c960d7c3c88d31160a125c3e6401187ba0f2c178882900222c5451d804d160200ec503804514e22c340f3804715720b6c103856b0ae20ab4155829500b62c4457e8ad30e3a32643088b1d0a4e2a44743851b124223a44bc816b075e25aa02dc03b140e011c55c80450ac615c4224850d055a0a54588805b15a501360088a3b162a20a40108575040e158c2b884390bbe12dc26281e305b62ae401c8043140e29c4586850b0916079c0d584fd0f1224cc38280ad010222dc0298051009a2c1456980ed14b9078e2b18575087213140088a3b162a12dc41483cb07ba0bc40f1804314e210e42b1857104f62c320f1c5630aea10e4262801114762c5425b882900420f2c1ee82f11572078c5038049059a281c55c82ab15f90b3625b85df059a074c0fa8b0d15222a84245804f02423a8421f42cd896e0824473829515a61d4c54881e11619078e103891f006e29c41088aa0802320a41e583dd05e215d42b181e314a20b642628b4b0022288c01c882b059a0de40448b75088704ac259889486f32d8c5ba84b308de25ba166c1e3105200445118039159a15ac2b88293054a0aa45788b331722073c46985270b8500460f183cb07ba0bc4414801100260b341598b90859b0a9c56685ed0aea0f741e9829b055e2bc45998611051a0de42ec846b00ae0b3216cc04700762b34139c2a71445078e41483cb07ba0bc42ba856304e6078c2eb82d9088600ec26285450112178459f88ed025622522f0c2d9096e225418e865112cd15162b88563007600dc2858575098a175c16c8545096e25bc4b985e114fe120c53d45e1840e247c27e8211155515162b88563007600dc28582d916862cfc476812b12de25cc44a8545010e239a221c3cb07ba0bc441481e30886175a25ac09b022202e2221c2d907960f7417885750ac6130c50b84b50256110a2ebc5750ac627e401d8039006e131441588ed145e29042b18571149609ee28584fd12e5078e0f1827304f60acc526860b149a20a4008801307960f7417883d305360a9c1578a37146a18d414685ed0bad09ee14d8057146d078e2ba85630986078c09182d900ee0f2c1ee82f104f6110e0a4889484f712d41598b7083c70a9c0f1807711be0b6441483cb07ba0bc42ba820b0ac615c41068e03008617b426282af088609ec288829b15ba29b457c84b70a0225ca221c29b15b1078e15782730c16048c16c88290022004c1e583dd05e20f4c02b828d088617b40f185d78bae0b32221c05700ee0f2c1ee82f10aea158c2618143000612d444a41e380ae182c009820b041a380c2f6874b06f2297c59084b70de6078a1bcc3d90ae21c7422142739052004400983cb07ba0bc42ba856b07a6158c1ec85710efa))) (q (ReplayFast.packedGroup 6 0xf4c01083cb084a15d42b584370392064c05441d983b208f4124881883b3204411f88328393081c10482728327064c26941618126064c27340b9840e082440e880d04aa209a02dc20b040e15ac2b1820d041202342dc805b0392076400f81e1104d01160228a9f00ca00845508007005e16da022c02115460a6455040218ad615c401081f709ae02e4134871d0a7a149c0b0827b0fa201143a1427b84d21c741058207041a0824046808b04f6007c74383b118ae02a4139c1e1103a094440641e18476091440841c9840e0824405805a82c315ac0fb85710e3a149c2ba85c302c102e601081f70ad615c40e480b90bce126c2f085c28173135c0e4843701720b320ecc20704121fec40b823b1049072626b820b041a07840e48e030599072626b82610326078424f80930e8600ec0224193827a001a010c5750ad600840c9806100ca019c0318a8f15220a7413941938042082c1048007006a025413d802f06be12740c984430392071c1bf81d8888715c42b1850b0ad616e45448a9515262a5c53385af18a50d7e1668319151a2a441548a98805f0ba401742739532195426d41d98ad615c424d8522804300840058035000d008626b844304e6066c2b58571012a023c003813d00420b3424d852503260764000829306be2c32010c575041615ac10682690041110e13984d7012a14f4134844289af15d42b58e12859b23741664443893a2384166c2cd162109ce2ba856b0be609f41748e13000d07662b885630a1615ac0cd852515d22b8456e8a6d0a3213f40ec890a81bb0f741e58207041a035c06d803f05d9035623a845c802315d42b5827309a6004452880d5008210d42218acd01ba2bc41498b1481bb082c106826900e6007a06ac4430ac615d425e82730022294406a814707ba0f2c103820d006a0bb406e40d58886004452883dd07960bb406a4273962a110c566801114a20f741e582ed01aa04f413940d58aea081c2b1820d01b6035402084bc8887004452885750416158c106803f08862bc426b8e03097a38f458a85cd027a15122e6c01114a2083401f85750416135c133801f086e38c226bc4d70aea15ac2698b1500c2288c221829b15e1151614d8a2289af019c5118545088715d42b58e0f0022294401f82670aea082c2b5820d003e10dc269801114a2083401f85750416099c00f84370ad6015c2684011814e004453285cd0886135c511416f8cea05ba2e6caf100d6001a221c01114ca029c22140b98416083405c40118b9a288c0708575014e15ac2698067002117360708575014e15ac2a28c5f000d151657884d785362c5225bc59f0459110e030801080b7081c1048443040e082402d421f822222a436f88ca82231b7437288aa80db044410f800700da12da126cb1109022c12044c20b041a1d0c044808d003e081c104824d101e1ff412d8816849b093440082391035093612687fe88bf01cc22f41118222087e10f8655000e15d42b584d701da317c09044d78aea15ac7084443888621e412488808887095411e8890843f1954003806b00c203b4090c12115a60acc576412185360a8c58841118aea15ac26b40ed800e002c1ee83cb140e03b44fd806b0222048417880b511bd0486088800701da27ec03681e08223001c07689fb00d6280c503829d143d03b600380ed142601c44fe8a0700e6280c17b83d301c20f74186811081db0384076411181c2043c104813f13fe089c442410f8222001c10f8a3b0242043c503806114b9087e0968127023627e40308a2c8223001c5508a330222048c52b806113fd02a610382090fd21fbc11e87f280b72234454404580b60114239848916b5016e59d8b4708fa2d0a022cb5f08e22e12003c05b1bb6001a010c01f086e134a003c545000e016c1348045041608340108b71096e10dc00f80390552000a010c00700b609a42ba820b0ad60834010803901510086022800700b6151401085750ac609a429e84bf07ba0f2c1e982eb096e117c1898603043e03f4221421f968e0aa455f40a9803e10dc2684021859e00bc01085d2805f00e42e6402184d214f410f8021090a293416a8aca804309a429e821f0416083401780a9086e007c010860302560b5425989051595180e51a82a9149915162ba800700b600442b585e70c22151426845d3948e0b54001421f843e2902002c4b3000916de54e82a5154502a62ba856b0ac615c452182d51585016e054804511ba180c0088045000e02a446e805b0bce12dc2a2c49b0c5114f6105820d086a00ec00f44e78caa135a10fc2d5157d03b62ba84571c6102a6054820d0416380c2ba8563097e099c0038039003e03b40228011043e28dc106820b04ce00e400f84370aea15ac268829d0caa293210fc20d0416099c01c801f1c0617cc10f8add0072081c2b18571154a139c2168b5104fe0d3453b85110422205427f8b4289cf0a64590421f8256081c2b18571041212cc23787f71026208c41d808d100a08e454f829d05322ab455183730a162aac53484fd107d03b621b80070796081c1e9820914862cec259881310462a9c1088239047a29e4402882f03f2109205cc2670072007a054cae5148e001c022820b040e158c2b8820d053a0a4c14c8b7100062c9c1338e0300720dcc216801f167e29ec5be85110a0220541088aa8805f115c25b400588de) (q (ReplayFast.packedGroup 6 0xafc23083f1026a1fea412c54713d1208e49f891502ca27b240ec73d0b831cac0f64357903217041ab481b928e267c4788647130d20661ab85f706b11c560538ddc826b038c3f982290e2a01ec09a44618fe625844fb846101c6206217fc961070a173c17f481980f615c2402c6d713c9180640289128ae3180409a42e18ae20b8240bc069038d205615f82dc9027026440648118dbe272236dc6db12c5203e4b6897d0db625fa406c5d70b7d202620b8dbe900f163c25e48058dae2452400c6d7127d1ffe203840f137d1ff62d487b6845336ec1148461137d147e34884ed0a62069c28f47fb8dae258a3fbc57105b91e464be86d712fd1cde39b87908fe7103420789628fe325f4056893c8fdf24fc056897e8fd31e1c4ce47e18ade158428547dd8e6a02b415f875905b91f4618e832112d113662c187d089af391c0058e3e895f26cc4c584d709b212bc071828912a61f260da8e948f3b1e7468b87c917a91e763ce82a3055a33ea3e8c1650429194e3298e8706191f2e1d483ab11fd1e765e082971791110e1cd83ab11f90dc62eb8371088610543ce47c187e602a23dfc1071d291eee1f98dc48887175c3ce8371082617fc221837108261eec25787868f771b5c4df47ad8c7e196a235c7eb08d617623cec9cb0dae110a37bc68b13750dc637b84430dae0dc23ccc31d05062f223c8c7dd0da11e1e36b899e8f0308d40348dbe83170fec0c580cf04391df60478767006e08723bbccd3185e0bf46704767806a023a3adc2b5141a0ac451042b594122bfc15a8b128ea7018c0e3473995fe2b5c14f8a088e47028472382f08e3f0a0c1cd8d5c8e231694268470d826230c2048c035012114f62d2853c8df7018437d808e8e0f018404986fb801a042a110c0b9044204d20f5c3f303d637122f1c7670e5d0a360db828d01d10e1e2d482350bc636fa146c3870c360a3403582308da7018c0e644438bae272436983b3075a244c03d86fb082a110a37dc5d713921bde1fd842a888726742e7831d08851bce34486d48ddb019474346d38bae02644e446bb869a0baa17fc73f01c61d7c17f464b8dbe27da324c1a106d917fe3e985fe8c8f167c37c46038f02180a31ace330a4918b6437860398e60a2403785288bff31cc42584d48bf71b8c4ce4385922626744b083851379173e2e789bc8baf1b7c2eb45e3835e041a2f0c63f05dd14f629e85248aaf118c25042299b76038c11485570459175e37189f68ba718fc17645cf850626722e6c46309a913162ae856d098917162ad87e0845308146dd875b045202aa230c59f08c116ee0da8c0e8b6f018404945858e721b422bac6fb0e7d041e0838e4a895710341164105820a12aa1e9c0e3081a0f4a2b8c7590e6915ae13a8e3e8ac719fc1ac454582f2062c00f4405880610144a344ab81fe007a235c4ab08d50d960c789c684530bfc1b282288a7b15b426844fd861e136c18944e9807e02d2273c06b0e39136e0358e8689b3262c18e8c2f09af262c4d9884b095f0a0c18e8cd282272fcc6028cdd022630ba092c12518091186071822c888f111c33e85fa88bb36f42114443976e334c219c0650511107e2228170868b0d141f1418d8b2206321ecc6e313490f4e2ce822c870b038c1bcc1a104510dc64fb86e31395063e1fe818e86df069c2ce822a86bf192432685d8864702c409d4137881a04da0c9c4a70325008612080208633093c45642f587d61c4212fc47b04bd00b6016841e83b30fbc0ec40b987e602e2174c48b1d05009e018802685b7018c2f142d987e21612166c3ff0d75063e2c8818e8557081c3bb428187f2060a04dc5f3013509ee02384e884e712743ce424d808e3492104c417113107863f882dc83b3161c458418d9b72088c04e818c83930f9c19184228153161c05441939ca212fa0b0c0c9104104e61168601027105362ce81a3045504862d480ed81f636fa074c1b708360e1206ac30f0626027439140b98b12085a054c0af042d026e01f82e9050102261b883bf06dd01b62e185a5093617ac295879d0b1e13bc26c40238b1e129c10740218472090c440401b803638d2008c01100da00840908089005e001c039806d004202240178007024201ac011408981122c441568ab881130acc2304023804215d42b5802309b50086036802101da281c50f802f06f1008e316806d07b215c4090861701120c6405482b3054e2d7c5318a99159610cc02981170be600bc0038a4d0036002c011809b0e9609fc13e834d069e0b3c540862f03ae05343c082f501d21c3472b87070dda1e3c38184b50b8a035404084af168e11b43d440a980da02241268a91160a2c4416d82ad0bfe2ae422e85f3005e1e54003810f14761c14005802301020b640eb8a708113022415a82b315f902262eb8b1080db0224036802f807e00ba044c021011202a45038a01054a282c32a80b914561aa450d40a9804202240548ab90b9e195405c8ad10d522b22054c2ab054e2bf432a80a901730f741e987810f961c72054cb1d0d522c32044c8df15a62ae414a8a0680b700f40a0404583e6023a010c4d7004100be2f982e904f9008602283d300420f2c212856b0ac6001c01a802f012a023c23685bb040e02240ec80b8805f001c01a802f008a0f4c01083cb084a15d4105856b041a02a400f8269059a016c0b040a9808a) (ReplayFast.packedGroup 6 0x2872490ca05053a28223a6c92108721212142c74d0509248648f8b7309062e1a48fc2670bda1d2208cc6cd0d9610dc08c491b8d960d3c40b491996c211ec5b947498d9a1b2c21b8748912326143458988890b22445a2848516dd2246244848f168109265c186af165108f61248251112222a411e8880920b2414596490b8d9a1b2c13384350bf21762483c6c50d5a2ce2482c6af171d23f61fc821c80b700dc02d48fb82ca170426c481d83421be41c8881c91e3129c70041dd869e07723c9c4970a4115b6304879284470fe4111455f8ada157c28448b98b1e1422385c3f70e1522be17a8e850299220e36e8882842b0fac10a435580d62312145c28b051217241aa451f8b3a147a089cbf702250f7620488b886330fe45fc426b87d60c62081c10304d50f2e1ee80110c620f2c17840eb915e03aa06ac22901a907861f481e08f370ffc3cd40b780d202da3dcc4310f7123a615482931add239e47388e891bb169446e48ed87de085a14acbd1052a357a2ccc5990b36165c4af470d825e04745d8411597d6045462c462f865e19ec31744ab81c612aa235c5a50a49046630e85d8822f046408b870d175d0b262ec82c908d511ce2468bdd08e62fb245fc56d0abe14323adc293054e2f2a2b5c3fb05da15ac17843458f3a0d145898a0905462b5a15ac75b056922d62b4857309a100862d5802082fb13cc0be4879976e337c1518cd282170cbc085475b8eb60abc1598b30891b12346ca84751b3d11ce2398be2891b12042468d908c8317cc320486388a606b2430c8bf09ba22d2424c5ef1cd619020ccc691196d04960b281ec8043066401085ab0332218c12788788043008411f88608247048c4248e15025204cc5d4412382460492474cd151ac20a545e948e791ce2f341498bc491cf0a9c14d8d04818f031c00f432d894e201c75384d082fb0cb40be45d58be61752026c5c90099045e08c8117023e2eea470c57f0b0215f449b410b8cf6340a006c00d0016042a46fcd9b1b4a12045f343d787f60f5a46ecea909a123561e783c506b9231e196835c869315341a4488980ce00e4049487d8f5e08aa08ccc2f023233721a4c537118d0d161a4834490d306140ba8106824721a46038123177521a609581311749049666e8125176d0956196817502b50926405887d04aa092443c481989c2273a331c2fb05ee33621b5c40706d5096e2d582570cc6090c12d88888cc7218c12488688ac70d6433188190ac5231e2a0890a9183164416648b98b3a069c11748b7894e033470248b1881a0532180c31706011e2e17880430f150c0615f8300915b0edc04c48ab84f6200c72a81ac912f05ac31a8736905719e441548958a7e068c40e814c9077102c41d40ed8b52105c076488d864e20ca413c2451295191672a8645043919262048648902f17dc34046738ce6209c4d646738cea19ca111c5910445005e00b8816910b033c0bf821c909338545d5812717a1007601c808e802f007400b810a9083345435f8d168baf10242eb421987d6160c10c483f851210cc03781fa907b080c102891a84a320f41288245123520f6496823b12a5059e0b181668ce719cc4d4409181b202423e4c1070f92007a333c6190ccd20ee41d86468c931cf43b5864890771cf43b5868d0c9120e62048411137d20ce15f83e90de120c61fc88da8c930c9c1c886488da30fb4368433f8ec20cfa417c391067d20ae1f588050e6d20a61c8836c904f19e44f54339880e0ce2332c6650d01208e6ec82f490370fac0b1863505e9204e193833c8def1a3437b480f803a003c06b416782ce24e2402c16b0b7d200601a80d68fff105c3bc47fb834607b21e1c83d07851fc62ce89f28fdf198c34c47d98dbe26ba338c6710cee171a3a4c60f0bb1108e1d084228cd318c432b45c18b821cca1cfc669073d1bd601e8748884b0f2421241698dae26ba0afc15f02d21bd23e8c5f30f2300e413f42ef8bda0bba1a5c1bd06951e06328865a8efb184426d473787d6160c0b582148db700dc0c8436f88120dba329c5c90d010676023819c8c6b1ccc3b1833a8baf069c2ce836d0fb208aa1cfc00f04d90e561ca89a3073e26ca1cac38f072a26922dfcdd9067d153e0078017011d13962c483f30e6e02e225bc2f105da077601f81dc895f12b437b89be895b1a3434889f288c33a140ec411982322eda202c6551c35036600a800b01b10f9e20884b686af0ff40c0835710410e161c2854f0a8e27521c2c90d0a86241a01dc80d07ea1bbc01d437787ea38da1b8c6511d450c46231830d8b4a18d217fc84906210a1e2228df28387070c143426b859612b2114c26b04d20c3a110c7d906d1078e0e4806f061907263298312826b185c743403b902600ec1d6880c807700ec1fa880c807720340e4837110261f441d98135082e1e4401d855b0f0236fc070822101620bfc2c981e284430a24114810d174a300c3be85cf0442200201dc22300760bfe1c287f0807708a40868ba508660ddc60184e500c6173c0078037007607345fd88a70dae208a09ac81307660dc43e881350f221fa405882bf0ffe0bfc4028ddd070b1b5c3f741c9901a029c46d81c8845301ec30041c986e2204c3e8838d026a11842df8405101e0f9c0e4877b1b76206c1c282bf04521b6a230c5d7095d04d61b888130fa20ecc3f487910c02))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c5c3829915de186c3588b9a83b7004c22987a9003a17e42b7842d08b61a1a08cce21012902d600984390932252200ec013003a097c05a89390026242c5b08611160e0a6c57140b584be007405a8013033a097c13385f90232187c0ed425f8026067412f834f003a2854514891f0542288212fc01d002617e4133825f142a247c08c89211441097e00e801304be24e458382af1649097e30f82b4803b115c3668013086a1b2c2fc874b0036004c485827d0546007458b8b13005e182c51e8b1904be1ce41b98a7303ce2c3a00ec013121609f4151832d0c160072196c01b05362bbc5798af7005e0abc51c8adb04be0dcc53781e715d50a8e22b87e1144109f6490861f0026076c0ce42658c2622d200dc6310026242c00d801312161f8400985f9086a1b2c133835f0cb1092622d850c83b701dc1ef83e107aa0ad41598344835717e421a86cb04ce0d7a00dc91f0c2a1962009c267002606ac08c85db0036247c13281db065a09245a48b13005212c421f813106c509261338013035604642fb8513123e099403b82b316360ad41be8b1e83570994009891f126e0a8c1598ad6803b0a6c577401b8036004c48f826504ce2c4c58b82a30be6046456b401b8026247c21b82650e9a1b2c13382b305362e4c577801d0c3a1faa009c2650036004c5b080b585662c1a009c26500362cf401481db0e9a0cb413385ed03562d942ef84b1087e1e0c3de8013059e3a3c13e8b668027006c59e81db03562d94258826500520cb42ef843f0efe17b421886cd0d96099c30280b500261764308824915c62da414f834f164909960ed874d0036099c13285ed123e2cf40d58b65096222d413ec6cd0d96182c13e85d88357006c48f8b3d0bda076c3a6832d0d9a1b2c133802f0caa29145b384b304fa1764306862503562daa132c26500362d84583842109a622d2210c29d15c509961328421086e1d343658267090a117c35c86ad173a2e8c00e86190fd5117e21b86cd0ae60f842b4856104ce2e245c585f30d4624c2210c265086e076c3a6832d0d9a0f7c36583d50ac215bc1338b931692288401785f3149e04642ec8b1309662bbc30a812b172e0c3c17c898d113611940468299170e26544778b310a66246c284899284cb10dc0ed874d0d9a1b2c2b0856f04ce09942108b49172e12c430a85d90bee2e645c3850909f62e1c2b48561155e16e42d789de8843108431886590ca2117a210c631086e1b3436582670cb218542ec85f708422bec35c8aea88430a7458d86b9161d0a8635c8a1c84cb190c33442498bfa182c306861116ce2dac571862b0cc20994374404580c601120edc01b16b2247c5b982a100362d6448f8b73086e1b342b983e10ad2158413385f70cce246c124401d8d9a190200dc01b003a2dcc0ed82a196fe2c2c15982b1053a28645948ae711a638920edcb0b05660ac450c842d165100762f6847500360cb4150865516f62c2c0178a4903b629845bf801d0d56139c3508b82803b006c5bf82a10caa2dec585801d065a0f7c1ea85610ade2b9c18782f905322ca41b98a7d0a2214044c7882d0d6d0a8622b88b500362ddc2f686cd07be1b2c1e683d504ce182c2ec8013016a2c2c17882a11652109c21088350dae20da150c01b003a15842b7837303ba29f42888b7f0a021b3c423401b803a1d3436686cb04ce1a5c15085ed0c16006c2ec8013016a09fc32a83df079a0bc424084b104f912060098561162e1c7402b8af30536289409e87670f4238fa150c65f0be61a5c2b5856d05420a8c49942a18ada0a8414e8481144115b657786b30d822bec48d8ada89030cb414e8299166210b422d8b9909022a0c2b68b9a85432c4c56b8a0905421acc57f842d163515ae22b84d38ae615a4269427d908a1b5c421401d88ae1abc5a4801d0d4e2d3200ec6970e3a18c43578b490bda1b341ef86cb079a099c30585d9002609f417886af169217b413386cb0d9a182c2ec801304fe09f402b8adf00361d341ef856116060a6c508813d003a1e842b5471d88ae15cc60a46af96060ac4159829d1646284456f80650e3a1aba269c05709a51abe3578b568fc3182c45a474b8e9622d2004cb930b42002235bc6cd0d96099c2f686250bb11aae35b8b288d4f195445a469788ae22d22b6cb49004e1dfc70e856d0c36331c577456d8d961a5c34c851506fa15b4577467f9d26009a242c5f708e9116e021845a89031a9c3508b9888eb1b2c18487e10cfd0cb6355846d065a1ea4240848508f611d45a04485943211bc50844818d5611b419687a9090a285459e848716b10cb6240846d0ad21d3413d890b08a6182c31f832c8e9b15cc2b084bf005e12f2240c4810d56121448c8a20890312143558e23143212045ac46ab8d5601842b484850ae6134a355c46d0072024c24283df079a251c355874d16ba11bc5b7474d890611c45ac46ab967a2d0423b8b44890b11b43a686ab125a2524242846d0d5624b444483df079a251a4a4c889123e0f7c1e68b49128f09ec38b87a89273247c13385f9023224de577893385362c4a355c933123e1d345a48569086e099c2b086cd0ae60f842fc8667173606745c386ab0d4a2e62355c34f0d562cc2499c74d092a2d143538569086e099c2b086cd0ae60f842fc89318cce2e3a357c6af0d462c8c48d8b52925b247c5108a19091e) (q (ReplayFast.packedGroup 6 0x9e6778bbf02623392009c005177e3264646804f008e33ac2438013006631b401880810e0237840138cf9005a30240ee8298805b011c67584b3005a10f466884f9069e1a0a009c005177e00cc63681e503ae33a464c8c8c800b011c675803318da00c455980e519a2004c0028ce5186a3024677804719d612cc16a84b50e121e0c016848319e500160098c09156603946688065118a1844376803318da339467782d5008e33ac095800519da170c24d86eb069603f467984830f8d004e0238ceb1566039466885e500ca231430886ed08320d840198c6d006a00dc02b8305027a035421d88d1011e33b423681b119e6323402e8012806f00d403288c50c221bb420c8033006e1944075401380261ee201bcab301ca334464c807280671844134804715662ad40198515054a2efc03286ed006e170c67988c50832004c0a881f3008a0b6c1c0801f016e36fc16585650ab6159c1f180a50436016c1a980de8067079c1b98cd100662314032817d177d00ce0238ceb03ce0dcc66885e50066326464682a5177e04640fc8cf308da126c676805d032e1e346f084411c3e13e467c8351077600740ca42a583ce0dcc14cc17d19a1079e0f3819f177d079e55980e519a201ce67482a519c9011e0398bbf03ce33d40238eaf19b5011e672804703ce33d41498cd106e60a620f3c1e719a20aa467241e7808e01ac1844073808e01cc67a817d19a20dcc0cfcce9055e33920bec2a719c9047e3098cd080e70acc672406b8d7233ca02cc61319b5011e672804719ea01ac679807319a20164216811e80b3016467a411f8d7233e2035c06b177d01ce02382a919e901ae02382b319e901662fe8cf2808f2acc55a8ce500b233b40368bbf0b6e2ad4559806d177e01cc02382a719a10166677806b186a016467285eb18da047c0be860b0c52115c559846d093a2efc67980250536079c66d80810dfe38740cb801300de32642838ce9054a33420bec19f00d705f4030806b177e0a8e1518cda82fb05f46724047808e125c3e684cd0046114a0bec61519a205f45df8ab30a0e16de14d8cda82fb2acc2838cdb008e177424e82730bb216dc2298ce507f60a640b6817d090a1c5a14cc29919d118563098cdb19ca3abc1538bbe8c270a4c672446f99d611bc6774309861233e22fec6c519d117e627888f08bc30ec434d41cd801e002c0e645df841603141e542e5833a06b20b0c1610f35002600482e4849311fc12441378b3604da283c0090a0d011601b80448bb717a472640e5801203922ecc5ed0f210f6e1e683da8b7f002455d42c986be0b2209bc247026d0946405825084c3008c130820d041611a405d801f089a38622ddc4ef0a010dc62d283708b7303342f0445f87fe117a232c4650eee30cc17c8c2c8aeb15bc07185748b5f07dc29345838b361be22b9c0e10285151e2a388fa8adf166c12384aa8adb1b7442d456b8dae215221bc4370f3915a65ff8d048ac3357c14b8d7e8a8b16fc3dd43138d2608a61938828820b09245ed40d7862608a40824015802a002c06b45338b4a118c729452b8b821eea288c1a707261a442048dc28a1303ec74a4503883a03e411842e1815a0b84451450188c611aa179c58302d60bca173c37b08650b9617282e707c500f604e803d03bd04563868114849b06b412680028713166c43e85b483bf077c1c4401b83be006a164c1df0591139e0ef886889b3077c2a244d383be1f22258c1df0b7512660ef87be86bf077c1af438783be0e1a083c1df020d04160ef810481ab077c06a448d83be1faa0c3c1df030d12260ef8636818b077c06240eb83be03aa05bc1df016d12160ef8e3883d7077c2ec401f83be007a0c8c6cb0ac215bc34086830bea142a0abc6110dd905560ae81ea818f05540ab83c51b7102ee0ef80bf018d016e0ef805b003e02ec0c843b990f20ee45de829b19ad0ee6159829d17690ebe20d81b7075e0ee2240c0f9083a37d20d5c5a703551196070846488eb10546eb44658cc61dda22fc0c905d510fe1f784d887bf10440a643db87be0f6a14ac0030eb60a5221bc2a705260aa45e7442199ba335414d8bba83bf10842de81de886b0fd446d4431864209c460541ab81f206aa210c6dd0dc2217a1edc00905d90eb60468146850b0a143ca43758b02093c2da87d504d50d8e3d785b486b3163c2884345881a22ba196c16303d90bce39b879f0a050ad61d682f285470a6c67242a1864e0e4c34885d684fb0e6c1418d6684cf094c2da426585520a4c6b8425f891a11fc24a848b1b250926238847d17bd077e42986d710b1076e2448be4835710746df418d86ea221a08cc0650e1d02d60fb86d2803b0fe4377401b87f20632009c013190e146c67640138a32145c646400980122dbc009890b033a0074594834f16fe1ae4352801a803b1ac4362801b970618345b940098026242c004861904c90026004801b120e0024482801b8036007400985f90ac215bc21682488037004c2fc801d0a5622d40d580128013007400d80130bf209ec2b0856f001212745c980b5085a116c286863f03bd02d600e80130012127458980b50bf210d436686cb16620a643a58aee8013007405a801b0026242c0ce827b008e1ea422981db0ae615a40048189023100261e6856907b615bc1ac825f0c1a148c31f8009166a1ac45c4425f9662) (ReplayFast.packedGroup 6 0x197c02f88db0359017e02b80170c7e197c3138097095a0fdc08384f500be082428080690e45017e00b84ad00ae118c04b863f0cbe0d5423683f701be159c03d84d302021c8c5db8bb5177201a418e86090a46068402f4057895a025c27380170c7e1eb4326865f00ae18a42f6829509c221c204bc0170a6612b425a80170c7e025c2d2830d1ca622243854017895a0fdc2158413082e026430181b9002e1bec0eb84df021d005e09184ad07ee10ac2d28417002e028a0ebc1b9095a02641fb842b0826180c20b80df0df610820dcc0170b9a048e25683f70856105c06f8453020214ec36e86e113ba26842a4836282271b2c03283da821f152c03d86dd13721e644cb40e78cba196c26a85e708c6119c31440a189b214a2047c1dd0a01005e08984ad07ee005c104800d011e01847168e47014212c43f3827e811f12b408980170412003426783f7011e12942ab86550c4e115439181bb0b75023e2568113002e08241fb808f0c16195431482ef0bda0bb426b83d11bdd023e2568113002e0fdc1b380e701be0ee200bc113095a0fdc00b8061011e236c006403d91d2158200bc4ad06a6026406f84ad0226132c087803d00ae133c2d283f70b561934215812307a2105c05380170b76128c32a862705da116c0dc84df0a4604042a581a100f60d2c4c141b9977606e464481d718d5128e251865f0c7a019422a86cb09ea00342bb88310b2900f62568099095a0fdc38d80df0226015c01e8655077100f61db864d099e197c3148e590b960bbc2f683d71ba600f429443118dc2279a050c0a11c8e0baa089c113095a12d404c830d83ee0c4418645678dc21b7448b454b8dc22422089c0df0226045c04b876700c60c4229dc57f0afa1b744f343818dba0e02007c00f07a90a5e16283f7052d043e008810f01bb18c406e45239766321414d8c8285df179c177450b8ab639ca283c5cb1ba90d2e18e834a861b044c01a809300c6019c18644e78e0e082404b44db82f6033a26cc4f50d31079603180670e8907062d281e48027070400944538dba0eea14bcdc908a60bb20c3c1871a2a358414b8d8489a71ffc25641ad893a018472381ac899b0b141fb87971b9112d606f8116837312d40dc831d0ae90d8e2cd83630add12d647a86d911e50a765d6829d174d12c617885f305d512b62d5819e89331f6c368448d864e058c41744898a960e22083c5a5020e121e05b84670ee1111e13b8627088d01c6277852300e239a223ac5a509de148c233862f020d11be36e89ee88a700fc71f444180d237e221ece330a5910ee03b81f08147118c05143d584da1744743402b8aba00aa1e6c4c908d50eee27084df13a10e1e06081dd83760772067c0c1019d0e062a0854d121d0dce0dd852500ce07f21b5c2c505d50d7e1cd836a84bb1b7448e41dd8366007a0dcc8e50db2238a06fc0df0202091c088c6dd0dc22332080c6dd0dc22592051c0a3037614f206fc7ff0222037c12e82590dba240206fc35f05e622641e782330372040406f81dd10d50d7e1af837304ba094c36e892e86e704441afc20906be220c12783618dba21da1afc25304b21b7446c435388261de21a5c56f01c615c21a4c349104a2442067c0cf003d0cc619383931055085e1f5821686130a144f842f387fe2212061c0c31bb90b6e3418ce285ab266c346889082ff05fc06788fc82b7056c00f41df83be19c20afc1df02bd04e60ef85c680fb01f409c42c987ea1bba0c6c5bd0545015631880110bce0fdc33682c51c8211d431c861109b60154365818c8563162417a42af864e0daa152c9bb0d3612b400242a3853227c436b89f285331b84142c6dd13e909ee425828900de0e2a134c6490df100c613c86e7006107962c781e4841f118c253871081a313bc29984a7050e00f446740c38186034400f420d88d211aa105c08d029101ae080806a83bf082c36e81de8417077c2de86d710a1077e42e86e1041d008e011812b041a082c55280f703bd0996079889284c3104c6f7421b85060222107c5bd10ad07ae11c814c83cf14ec3a141e5894e083c277820d041607940dd84690e89079602e801f089a142a0efc44d003d07760b980de83ab19e417941cd8d36010a0d8c07b074607c20cfc80d0dca203437086dd1399061e132856882fb00ec464411f9032278a063c2f50bc608a2035c5a9094e164c03580c707aa0f3411a811f1b71031e10380c70aed05b60e6816c80bf017c1428cc6806f04f43b3402d806e00b2098c0370bbd04ae01b8260807b00dc01e40bb806e02ea08fc03703bd006e01b801a823300dc3a44107806e0b22075c03709cd039601b84d881bf00dc26940d5806e12c2062c037093102de01b835e80e700dc1c3406b806e041a032c0370919017601b818680b700dc2444059806e031202ac03703d5007e00f80378b7a00da023c227195101162d1858c80871a440024037806e15b442740378dc215aa019c3270de100c613d804302e100b60c38df8800b001467a8ce505660aa41588bbf19a233a42168cf9000a01ac67a4013866221aa002c00519b6047c679802d177e07546768013000a336c0238ceb00660dcc216803118d900ce3618ce8806319fc67c401388da004c66885ed006201546764031808e11ba016c0050545009e3b4822880270164002c005177e33bc0138013033d))) (q (ReplayFast.packedGroup 6 0xd541c08303052a190c107887086070c6c181407d89c201f220dc3c102010c36043830c878b0afc18b87f8852b138414a43bb87a20f1438b81228417033410583ba88230eec091440f8b4a219a200c7d511450f7e2e8865287bb020c079814687830f0412d42ab8cd609b2035c5a907f20aac035880887b70e743b843c18b5610d40cf41078636041a1dec53310e1034606885ba8777033431f88630b710b5634d800511221a4416a439d8c9a129c0d680b700b6112c4034399806a393a083c2bf020d0b96066863f05ca16e20ffc327080e20cc0ff4389879202520ecc3e90b0e07641e0881a853b0a7414d82b318250df61fc864482b7021c0fc815a86df200c3028656849b000c401824c84430c9c141836f034e08821bacbe911be11f45f04363928609c44a5433d909610cc0a0405f8b3e017a146c1d305190b7607788a485a309c416e42a58c3e2102132c6f10ed20d7a0f6c3e90ec20b4437841bf8836099411881bf0289075e0b181ed03ae0372134c99f050626fa021c2a504d21a6c02189be83af075c39341bf837e02ea134c69b0dee00120efc6f904d2207439d86a503bd0ca63548d1e86470e742a3428d8a7e0d220efc761037106d622684be835f167c3f8408188da020207dc3bd0bad035606a808701f5057e28f842f07b904fe20d828c8273057c09c81df06520cf2090c0f7003d0356090850907a206bc0da80d500b21f9207dc50901f606bc0da8059027d0c46348839b034e147c3d2821a84330fac10c867910090c3e15e830e861b020c00f42c782ea061400f4285858e1f920eac4ed0a62075212ec5bd0c0102ae15f80aa83b302cc3fb81d8845736546cb851b195d0416239825f020907ae1c880dd81ba0bd20f1c1e305e9075e2aa86fc806700cc0eb41e382c60e9c2e0414d87321cf43b5821a824b09ac06ec1630b81022618b881480eb09c41418cbc806701d401085ab033e0a6429c80330b2e20c404440a384ba1b641b140898b56067c20b87250b56067c36e836307760dd426f822a80670a6429c85ab033e040412181a300661a3c044403386aa0a642cc80a30dba0eec1f481010532068c12182050b56067c6f7801d0802104c09b814d03960fbc15f873b151600ca051c101048616ac0cf80a307ea037415a812481bb090c36c83df08c20972051c2430a7216ac0cf857d01460d8c09283bb05ea058c20980dd06ea1ccc09b84df0e5604440f1887f071a1092051c6d908220974051825a80eb134c03a40898396322a03ac0210b56067c370808904ba0074370808904ba040414281a30a72090c2d58075033d022637085ab033e15f43b98101050a068c29c82430b56067c09b840d01ba07ac39e872b0ed6096c34781cb0d361b744e08691073a32ac0f7829b0111096e36e83ba80eb15f409b840d029a0e2439e84df0e5601d408841e38a72090c3fd409581f2078c281407580ea1a6c0e58005191606940d1868b12a101d606488fd02ba104c214838d08760522010c6dd062201d4084856700ea0254186825b003a0082186c101061a025400b835509be166c2be83230e321ecc2a685b486ab1b741be430d812a0442180c64f06190b8e07e82fe81eb03bc07a801e812b01d407e8651028e0514171888b006a0252171c0fd0b99097636e89408277101c09d42598486093c12e413b85060c0203ac567095a01d409d8259045703b4088413b80ea159c121810080eb01d409bc6e10dba268203ac53b0dba0c4403a86dd095a04dc00b81110ace0df4080813b10620d8a09dc0b109be076439a8719027504de36e8075002e044409b837c80eb01d40ebc6dd062102ae1f886330d8e0764059872f0e6a1394055875905c501d6256807501da040204bc6e1128901d625686dd00ea025c1f78317050618b466941258b360fbc1b184610df1025e206859b08261a3c6f7856707760d8c1aa83e903b202cc1c0872f0e6a0dd46dd875909ba08b4115887101c2066c23185cd012e1a5405b86270cbe18c443d40758ace12b436e807507b60fd41be81d7024a0d2e6f780c907a2026435d88fc824b166c1b183ef07021be40d0873d0e561b841ce812513dd075e206859b07de1be40d0873d06961dac43881d7073a11d4344821a87b701d41dd837d07b60e0420783631bde0f441a2440f8b36058c40e83ef8dc227021edc8c106ab0d8c1aa83ba80eb10342cd84130d1e37bc2b3836307760d5417a816307020654397873306ea004c6dd872b09ba08b4115887101c2066c231809700ea0df6370898080eb104c1fb8427071a07c403b837d00e90eee37089b086c71b844a04355881a166c17a872f1b7608ac0cd85bb0a9a21c426e837486971374244434587f2032422f878b11f90cb626e84df11650c4e1cc821a8287103c364888c80eb050c03a8058861b189432e42ef874e0cb2170c54d0a921504481400f87762182005c00b001d0a56123836282db07dc0b6426787fe136a0ebc63d088d06e61f5848c835b1b2c2fc410f8816043a091c017031900de0308036821f069418940d7883a035a083c3ef05c1037e2c0826681bb08e41a240a3847222ba02fc41100bd025e2d2843c80bf118c2d28dbb0fbe08b411580e10336173471986430de614b202bc01101ba0f2a00bc017022100f601e8002802f12b43b984ad07ee005c04b80570c7e) (q (ReplayFast.packedGroup 6 0x20c40804017801e005c08882530145003e2d5819f002e003c091835504e204441908033066e19441b78cbe801f003c03e8033082a37bc0ea80a2801f16ac0cf8033003a003c25687730065003e2d5819f00d60634007803309de0084008c58f06e219443c084a70cba18c431d871100220464264400f814600cc00b818d00ea036c1048033066e0d54080859b0206003c27785bb011e06ec0de802d0091003e00b8111001e21c42a480de80eb19443c084a7038218ec32e81190e2101ae03580a3002e036c0458033066e0d5405686510cba1814218406b8146022c2c0803306aa223c05687350e661cc43ac87630f6203444388445060206d433781e0806712b409b806b0066159c19b80d707f203343ff864506ce0d54107827b00e9035e06687ff00d6238404580a306aa0c7413883eb0fba223a066c06b0066022c08085670ade038c39d873f0e621d7c066835511460a1c0518865041d033600b83f702460d9c079820e80d703340358136819b034c066406b819a01ac066808b06aa04041f482710ade1cec3aa8715011103462cb84e10a6a16d2066c08b002e028c1f58137019a0404068856704d61cd43ac80d702460d5418d82bf015a0b4206bc26b0e661cac0b185390361034620b80a30406005c10487ff05320d5408386310ffa035c107819b01e103362c080170ade1cec398888f0e6e0d5403e81230b020cdc2b7873b0e62034443885350529022e00b8110801f005c00786d90115025e1c782ae802f025c25680cd04b60b2400b4097812e02642564097871a0cdc25681bf024a00841db80cb05ca09d40e280a306aa159c0808581012e09c413581631036166c001872f0e660efc2d68dbb0e5608b40f880e100fe0ef2092c4ad037e082419b8101024a032c172827501460d5411f8271000616b46644125895a06fc10481010b3621cc1078409064e0e3419b853b03ba058405183eb056a073413787a90556049403e815d006205c43b985f7102e10b414585d10c520ee20e6c4ad10e6077429d82090202166c107840902c2028c0e6835507ee1dcc3bc83d105d60bb405382170e5e36ec11680e10c5a101407341cd895a21cc0ee853b041204042cd820f0812058405182b510e209c42a48cc882c312b419b828102c20fe4322807d0d060d542a081cc83bb12b41048101066e16c411f80a3050205841fc86450d060d540e6c6dd0dc2090a0dfc0cd053106960ee886d003d049631a821481f30fb418b8271057e1b1c2038327071e0b7c36783c281e70e3c0f540cd819a06fc07985390066028c2c0824f03fe096c0d2820f01f204040d181e281e712b416581bf095a03340798515039a083a079c2cb0dde0f2420a80a3047e025408040cd895a033407982e5006604941248566824b12b4066822081e712b4066825b037e12b406682d50a7203cc12c829b03461b841d382e1024a24a2170c3a7037e103444a816301450a6e0df84ad019a0b5429c810101e700cc06683c101e6028c1aa80990b02093c17a8163071a1ccc13a872b04e207c465f829b056632f44628cca819b1f9c06642d5895a0884165c8730acd025e2d9823f0006025c13882ca844312b404c838d037e1454051825b041e0884080823f03d60b52165c6e11299088607684ac83d7103411041a5834a07aa0dfc1bf0b56067c06588311bde00cc04c81010826159c1d9820f0502058412d837d034e01f41aa82710a5e326c40f81f711cd06fe00e84ac81f303e40df40f381e60e2c0318146856b02341d6814901c2029c1168e85042d082e31f88b7041503f6162865101fa21fc20c82fe82c337bc1e88160824302f409042ab87d6225a143c407078909d617288aa801709d400540558caa0152142c2e10709097e07b840e84930fdc1b341af8b3606ba0ffc1d3017d033619b80cc802f0cdc00b415982b20aaa05ec0bd050900ce0e9803281a3111410a821702ba029c068841f0bde07fa068c41f050e13c4340402381a2008a082c1050e85090e4f782710cf235520f0c3a504e20c840f0423187d209c43f6411f84e234f2045c5ab065a047c45e4049811611240b886e7009107fe2628df2832713cc34340f1880e0c9c2cb83930a6e1a440ff836d0ab2143a06bc23501e2064a00cc1fb0032035c01c835a83b7144c0ed8e8681df194417140bf8b56067c19b82c90199029616580ef095202fc05241db8c3614a206fc40101bd06d62c788b90abe12f4278805a820b11cc082825f0492076a0d4c4bb0289066623d8d9e832708c411a8e4f0b8903c62e280410a1502860508524819b03342b340d18b1e129c07b80f1017606d400f40cd895a0fd415a8017078204040d185390a2a072c34d8199041d005e14c80170fce12b2011c147028a020c05d40178836005c1218566802f12b4010841b002e032c09b868f0ace028c10780d10b02160c39d87310046029c06688ed06a9008e2c785a50352064c6ff863108720044011839d116a046432e40d18d1e0084065859b0ace028c03e80d108220d5421f872f1b761be4107c6dd07dd034606580a3081a166c29980e1045a1cec398843f06aa0eec3bc407d8dc211ba00bc0170486091c1b040178042005c09b840d0b36083c06883550222159c438831b01c601f2107c111041e15fc2bd846e841f166c255873f0ebe005c0718021081a) (ReplayFast.packedGroup 6 0x746f7824707a200cc0ad83690ed2050c1a2816082b7167c123820d0342102434682290ede1dac3a087e3045e0bf436a414d841a056c073c3f5041a0684204814d04721bbc1218033048e063c2cf868d03c60c4c188876f0ed60c243a087e3045e1b54070864301cd05361fa820d03421bbc01982470c8e1a340a6415b804220ec019412181de091a049cbb7012631a208ac163015a31a437a8c048227020c0ad40e581ca0454089812117c5062e1d283ab0369062636b817e807309e472a8039029106161ef8e58824b106418a842a818335540608cf0823b012401040b18162089c059811c816302c40568124830320c40cf4137838a04da079c6d701e504de0cf8417026e03f202dc63b090e016a0bbc6d701f505960b281b081d302bc05880e882eb090c125816882831b243638032827f03b40cf41378b7a08240cf4121822a11e45f6411581ca044c247847717c9044e2498491033103961ba88df092a11fc6ce40c998f2084460940bd8a2e146465c406783160fec064821d02f204840a083fb017a0b3410e80e500ce23da07fc3a7112903f639288ac81d706cc0bb886a81d3249436b8926819f028c11d813704e2048a049c54f0db501d603a8118811f14c40f5401987ee174a009c01900260e5c36f81fe802709d400c8093043e0e3401d80fd0656004a00cc0eb071a06fc11f808f00760e6c107832b003208f4009c01703020ff41ab88211bee1e840c680130ac615742ad81bd019e14b403381fa80330cac09f83af036e1edc44e81c501d2070c2b280ff0616186c1828255058e006207ec7fd04a103ae0e9827481ab17ac2f8865e818b01640ba8189030a06043f3823d01d62274062823303ea07cc0c6869b00fa04540f8824f047e14c41cb8d8c80b3067c04c805901aa03f40cf82490bc217fc03e8113035f083436b81fe8227059c08982a282cf041c098c6d70209044e0d7828b034e00b41c68283043632943b781f70e8221d40a340f7983631ec115821103ad016607b81bb03ee06cc02c40f782ce051c07b805909ee04c40a480c9041607f4235829b08ce044a14dc4f702ee16541e641678b4a02f40468083061a1c3c27b886b002611ac293833308ce1a620adc1f702b5003e007816684bb003c12e4043801e010a0bec00f02f90a660078672852b003c41e428b801e20e201dc00f00750a1e007844284eb003c3e5426b801e1fca134c00f0b9d098e0078de284b7003c4dd4259801e23aa129c00f1099093e00788a0848f003c4ce4245801e278a121c00f127908fe00788a8844f003c45d4221801e154210bc00f09d5085600789e8841f003c4d9420d801e26f20ffc00f137d07c600788c283d7003c48641e3801e27aa0f0c00f13d90776007897a83af003c49d41d5801e27ca0e6c00f129506fe00788fe836b003c47c41b1801e26a20d2c00f1355060e00789ae82ff003c48a4173801e235a0b4c00f12250586007897c82bf003c4bb4137801e248a093c00f127d049600789348247003c495411d801e220208dc00f09c5046600788c88223003c4cc4107801e2582082c00f12c5040e00789e48203003c4cf40fb801e25fa079c00f13b50286050864d0a7903c607882a9055a2822078ca21054e2c4a06fc09d027a200206dc3a703ad035e00789bf072626ba069c00f12c608ec49f405980b20522068c12f1b01030611380a3801e0d8a049c00f07421f62047c00f07520e944d24085811e05fc0698017031a0a040518085089e2194283827f0126030404c4093802e063404980d702e606cc0fe40c18d0a06ec234820d0aba12e40fc8104810b028c047817f01a6005c0c6828107fe0344283845504fe1de41e783d105d6030404281a481af0ffc24280cf05d503461ff8366819b313c08e8d808147023c0bf8017031a0ffc0518173019a033c2428deb005607d43cb8262819b005c390818c817f0f3c21540a385e60ffc6dc821d070e00aa047c713033d021623480850941005e3898017003a067a035c033001e2042019c00f13ed005e3898017005b003c3f44017805a005c019819f082e373c024c00f02d100ce0168017033e105c6e78021801e26b200bc02d00d6008414087e7001e005c4d4402180420124371808e8043003c019896100422322035c865033d012600780a30067003c019828113d500ce007803300922324007803b048a2582024c00f113e268c4a5839500921a4407d806a8147028c1fe80bf019a00ec122818312b50336007818f118502fe00783648147003c1ec4017801e227c4d180171295023e00789531152005c4d94049801e209c44f402d8e26003c024802d066e14540cf8319050217841d886830ce601f413d8d770dae09a2024c713001e192c007802d10622722016c713033e003c1408337005a1a0c339851500ea2194047869b008601f4024408f8a2a1a6c03e8d8a8117003c3c340498236049c0968c63183e01245f8407d801e12ba03ac00f0dae232a024c0611c8d00b63898049005a003c2fd406b863e100c122845d07a50126389800f005a100c1f288c912c20c7c12283d31b761dec211402d801e00b4389899c805b00b4389800f11922584071800f050227ac432815f137900ce00789c8805b003c38989c8804326f400bc0e302bd003e256800f0fce02fa007c25b095a003c00b808b048e)))) (q (q (ReplayFast.packedGroup 6 0xae0058075012a020c0fb81db033e08241d98011098e021c04681f9027a02ec01580470012028c1a3852900ba183c277809f1cb20a6432a80ad016232d40608c5c815b369c0018d8105ae05da051c00b00ea02340cf80110766131c04181f703b607e40438095017600ac0238347001601d4046819f00220ecc263808303ee076c0fc8087012a02ec01580470a52017430784ef1cb20a6469b8d7b052635aa023c187007a02f4058804680570c1c22885f509de14342e585c90d3200aa04ac19f03ee07e443583c7017d01762d285ae808f35a46bc82931a69002e04b83b50022002c19081770011002e1d98011098e04340238095197e002c01a8e4f00b9002e00884c7181604a4126800a812b0ecc1408094808f0ecc008810d03ee07e405688fd10620a044eb80a30d060a6472e8c4f008e338a056c3b3002201d407a8271024602b407980cf007d03ce00881f704120e2c2f0807d01e503d6004801102ed03ce05a8c1881e311b411040eb88da085a074c46d08b1039e236819681cb11b408d40e389161d0a06fc5430e850376248874281af11fc3a140c788ee1d0a062c4710e8502f624787428157188c3a140a9840602aa04dc0a90135016e2d2805a816b04f41cc40b387da1262058c4830e8502be11c816308120684057855303bd02be1d3815b01ba1a9406340a9817a32cc28e8dac813732c46cf851b1b41025e3f3819e81131b5c081408581f61b5c0b0407f8642058203cc53f05dd0156125803b0042092c01d8048800b0154002406f850a1a0c0ca8299001e31f2035c07f0e8501763e7800280b3058c07f400f801e05cc0da816b03d5003e0078165024501361bd806f1d0e013430e861b0c2e2372026c1cf19320134252805906f616f40798008809b32641bd806f03ee02d437682e70396153c09a816d0f6a120424f86590352013202ccc9906f611b40b680e480af00ec03a405580aa04b40978d8280ab2f640998bea8023004402c80748023043402a83f706ce1ffc008801901a5004608687ff07ee0d9c00840558fce021201fc0e70023004400c812680230044013c0190209004600881ae80331b5c004401185160a5403a803b00121b5c024819f01ae0a84193867503aa00640ae85890cea056c0bf833103c20fcc36380750076004401f8103015e1f0405584e50e5e1ccc07d863106721d8c1fb82bd004d00fe27781c103221a1a008c4ef020219440088075020602bc27286310c6603ec14b8e40804f0bb413787ec80330fac2a240158c7a09dc33e83d6801b091c0b08243048a0c5c13881d8801704340584009841a009c0b4806b021a0e6c0cf800902fa0ecc1bb8033048e09a4346831d0016003413d886f103e18b40838cad034e0c22006c20d00661a34123810d02fa0ecc1cd827d0d36082408380e30476312c121800d0682372c410400b87660ddc062883f0e3d0026035802702d2067c106839b021a008419380330d1a022416783f7010a090c03c8415058a043c10c81e300ae025c00482ed06d6006402a863d002a072404e80df1c7e0174020800b1c9a05c2005cd5905662f1a004c06b021a009c0b4819f00420834019868d0112021403c82cf04860fdc162810f064e0e6c10c81e300ae025c20a8009007e09fc2e4865109f9002620a83cb1b92133400480550fa2002c14e4097858a10541fb85bf012e026c1e58dc9099a30641cf80088137067404d803f096e09fc2e58507163a0f8c0ac815304da0d6440740978b7e0b1420a83f706d62ae400c8d1f101e1a7a02bc2c5082a0fdc13782ed06d6006402a880f002a015c0e480df01e20f8c1ea843680f300840868089010a090c1f58203033e0fdc10680330d1a102c0a0832704a6091c134831d06be09943b4876d057a0b0416187310ec21d4403c826f00320bac122801501520a2411d871f1aca041c10485e080f30fac193839b10260cec15c82b70cee188403c8138811300840b08271064200cc0cf820d0112090c1fc82810c8a025634182991a390226010816104e20c843468327073602b410c81e3006234544208d1f0d6a176c68e406b80d60464106802702d201640b087e700420fa4193839301660c243488271012e1da43aa876104620cec14c82810486025408385d70422022409040958486080c106832700b2058420b88db07ba0f2404a824704d20a242038833062e2b5204bc20d0d22144404b8107048e105c1c488da8167009c0b481190fce04543ab820d01661a3401940b38042083402c816104e20e4c19383e901d21da43b08231067619bc14c815d09de05c4018850d0d0e156c122837301d60a04059824281d701640b08089048e105437783c7079203ac0e486b501ea010460840e981d2083208ac02702d2083408c87e7004201640b087630ed608c435080e9812e0482073c137008502c607480b102bd009e03580e7004e041a087c161014e02bc17882630489009e1068435004220c412182030ffe05840198027048e050c3b4810f026e0c22013c7ff02ea10d41068033081605040b0802107220c9c418824302c6080c20b81d300861a342d381ab046a046408a819b03da009a0bac1d3106205d4076811882b7208c0dc414d839a20c409140e7833e00cc10680e70232090401d883b0041039e102820d081206840738021064e0e440a682390486) (q (ReplayFast.packedGroup 6 0x4c04284131bde00dc005826b023a02a4044887303120ac439987630e5e058c00b800d00060d0a006c5a51b76001403a83e700be006a003c19f000a01d42098def006e0474009808507d221cc0058125005a09ac083803302d2013411c8309001a169401b800b000a041c0b482390b3e01d4003872f1b76017c116801b80de038409584c107c20e72003c00500ea097c25385a50016041c11c816305ea084c39b8579014e078c00384c3035a016a00bc00b02cd004e1a9819e801f197c1dc85d51c35002e0cf8041000b067c002800f021a002c439803e801f067c00783530025003e007819f00520c840bb4013800a002c009400f801600ac02580050076043403d8092800b067c0058037049600ac00b801b001e082403e869b0009005e0cf800b006e092c01580170036003c104841700e601f434d80351c2d006e005819f006e034c125802b10e60062005c19f021a20c41fc8045003e006c00b828100160a6434180251c6e03345eb8d8100c204a47238c168037067c1fc871b009e00ac0238241033e081c08680430b4a0124111801b01b211a41ed401b8b2212e41fc817b044620c4086801b018637e408b85bb0121012601580470482007c02482990d060152027c02b008e090400f819f009e012402185a500a2014c14c8055876e339a029c241033e010c2d2822304ce11a405081e500d2045a028c68307be1fbc111807104cd013e130819e808f067c4188046803f043400f400b833e011400b828107620a64341800b17ad012600483a700910116022807b04b901163898281002e025c14c868301a20092018c40906f1003e09f8075033e20c401b80450ffa067c1a9813f00ae01d4007803104b201441908000806304fc02b800f033e062c418803700ea089402e804b07d6013c000802905621ccc3b187f4801f00c4007404f80a2013c02e86d704e20582022c24b0ffa0972007c04503021ff40e2800e808b1a3c0cf400f8532003c146808f0691007e04b805700ea011412b825d04821a3c00f4051836a09c412c4045808a0602027c0fb04e2060a025c04b006d013611c81a30b3a14fc02c8163074e01e406d83bf0e521a8419f404b82c60152020c0ed00e900de09386d70485003e341800f032a31f2015c17f0dae05a2014c00906a601fa012c29905b5007e4188026802f067c19080110109004e086803e8007060c33a8032800334540098bc10082000c0098bc11a2a012c000400380262f040278051192233ec001804d1a19000e0098bc100a233ec0298d110c3a013c6488d150d7a1ac468e8e0b1a3d000668a83291a2a08dc0098bc10002344400f825c80030a9468b800100262f0468a84971a1e000c68e82e909f61e143d180f080070a9468b84970006053c2c585a1114e0d442ed4003854a345c2f480131782125c68780290006000468a8de509f203c43d587050102043409780570bb5004e0098017093a210200bc013002e126c42040179a22004c00b800101d21e3c3ba8cbf1a1e0094686802b0006004c07280eb09661f3c01b8c0a804b1b0c68a40179a2a181c3048d1f19f6234c11b40139a2a004c68880c70005004e0018d150b7e2ae405880bd1a1e01b468b40019082345429f81e70a2a16f4012849b0002344400185191922097404681f7002e01d46868cbf0252004c6058011016900960128d150a7e0972012cd15065221045e085150049012e0f48cbe804b007c6888d15197e009468784970083037400140258082324402781d31a2a038c01485a100063474097802505d1010600f8d110a42010400f8d110f26343c01480030a42074c65f804b025e0204381877501d5007e68a801f01ad012e0a8804b00a233ec1c1876502120742020c01f1a22125c68780290006183c03b81d31a2a32fc100812f1c0e326468e8cfb05d20144012c7890e0a020200fc07703a6345402980831a1e021c04a85150a3232443e28cfb0f3a0a7c3068d0d0006026c1bf8e0718de32fc68e80250b7a04bc27f8075001202041d681490e02027403480410f86007c0a5816e813734540fa8c910a32025604380831a1e014c0e98d15013613e404a409b9a2a03546f286b51a39025607887a71c3a039a043cd1f0d523452041c45700ee10e4250405984720162010c02101060bec17b8ca28107309417c8c288043328465382fd184d003601083a30019017602a814c808f0984013403d83aa041408088b102fd00ae2de802380160ec40cf400b801601d4046819f00220ecc263802b00461a0c14c80ab007a36ac0ab8046807b037c0f38214804700ac0058075033e0ecc008808d03f201740b888bf012a008c01e82731d5a1a1c305856509a1008e0fc81710106021c04683350b92114434384f3004502560fc81710106021c0468289026a1bb420a85c905ba11440c9830c807b131c0c380ab098e0254063803c812b35f46b682931a790176015800b00ea067c1d98011098e020c04683df030a1bb419a818700ba04f401e8001017a031c6be82931ad901760cf80110766131c005807507be1bb404681851c36061c015874701060cd4140808703ee07e402e85f50a0a114404d86650226029404a409b817a00f204ac09b04b6075c088828301910176055809b01ee07740d280c5023d00ae0058075012a0c340158e64808f35546b982931b0d) (ReplayFast.packedGroup 4 0x6bc00386430d8e004c045813b057e0a3a009c00501de01d2008c0030012001403a831701de022a000c0030016009c1458205035e067c004800500ea04741938013006e16240578189013200441c68177007209c4000867507da1b1c1e182d30165004e08e80030016009c10281af033e002400e802d0026004407c81768027000c0094007800606bc00580270012001c0c481a1033e001403a865d0c3e196c00983f5002e03f416483d101161a7400d8145028e1194010802f00c600340e38df90046231a00dc19f01fa0f440c48013050e06bc00580270c62038400f801b0cde0d3c0118037001a0fcc2c485850061008e00280750196063c22f8848803f06bc0c48013000a01d40cf82c901160a0c07e83d10016009c0d0834d088232846418317001a117c042401b800a01d4164808b0506062446a826f005e23f40a4800d00ee00c415d874f0e79005e04c819e802722b40cf40078006002c013828b040a06bc0cf800500ea196c318865d00121b1c3f38099002204740118177028e05241f683270efa029c07c8271005a0a4420a830e8007067c347819f082637bc4398007000600360c48037001608e40984003800a01d40cf8873000e06242098def006e0474092800b05621cbc6dd80030dae00f2001c007000a067c03a8125005a))) (q (ReplayFast.packedGroup 3 0xc8c0f0400f800600240bb819f00021f9c1fa81af000e0a1c0078e3701161f4c14183171ab9003e001800902ee001403a819f00021f9c0d780070c86003c164808b0fa604ec14183170eba334c3eb800d05b2032c044400f800600240bb800500ea067c00087e700220d3400988fd001a004c1648149067a17740074013805e13a432f40118cde000c0d7800b004e00240028075033e00043f381890342001c0088013006e37bc00e88d501161f4c0bc8283003e32843a98146802719bc001819f00021f9c14381af0016009c004818903420fd411c8013064a0d740ae86b50a55004e001800907e2002c013828b040a) (q (ReplayFast.packedGroup 2 0xc00480070ca2022c00781af0016009c0028075033e00043f3818903420fd41f98011002e0e341418013065e19ec085868906261da43b6876f0e621d443a0872d01721eec053815d06ba09bc00a803100ee15ca00ac1ef0d7e0aea009c64d00ca02dc32f8627002a01ac0aa4011835e002c01381a10032) (ReplayFast.packedGroup 1 0x16f40018009000a01d40cf80010fce003c005800d000d002e1fa834a800f003c000800500ea001c0338036800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21623 : (runProg 6 (evenMask 217) (s21623,get4 s21623 0) p21623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h60 h64 h80 h88 h103 h104 h108 h120 h124 h126 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21623 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4078,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z5974,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1553,(R Z6932 u80 80),Z1553,Z1553⟩,(R u49 Z2579 49)⟩,⟨⟨Z163,Z4763,Z163,Z163⟩,⟨Z934,Z6210,Z934,Z934⟩,⟨Z1828,(R Z7293 u80 80),Z1828,Z1828⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u103 Z341 103),(R Z5011 u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1170,(R Z6454 u88 88),Z1170,Z1170⟩,⟨Z2156,Z7492,Z2156,Z2156⟩,Z3352⟩,⟨⟨Z497,(R (R Z5508 u126 126) u127 127),Z497,Z497⟩,⟨Z1400,(R Z6622 u104 104),Z1400,Z1400⟩,⟨(R u45 Z2333 45),(R (R Z7664 u88 88) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3633⟩⟩,⟨⟨⟨Z35,Z4215,Z35,Z35⟩,⟨(R Z720 u80 80),Z6008,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u64 Z1624 64),Z7039,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u60 (R u20 Z2637 20) 60)⟩,⟨⟨(R u65 Z232 65),Z4844,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z998 20),(R (R Z6302 u80 80) u88 88),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7320 u88 88),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨Z364,Z5096,Z364,Z364⟩,⟨(R u20 Z1213 20),Z6494,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2235,Z7512,Z2235,Z2235⟩,Z3424⟩,⟨⟨Z518,(R (R Z5586 u126 126) u127 127),Z518,Z518⟩,⟨(R u60 Z1426 60),Z6684,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7785,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4604,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z782,Z6062,Z782,Z782⟩,⟨Z1736,(R Z7087 u104 104),Z1736,Z1736⟩,(R Z2785 u126 126)⟩,⟨⟨Z281,Z4883,Z281,Z281⟩,⟨(R u29 Z1056 29),Z6366,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1973 u104 104),(R Z7400 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5192 u126 126) u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1331,(R Z6540 u104 104),Z1331,Z1331⟩,⟨(R u60 Z2254 60),Z7537,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3465⟩,⟨⟨Z554,(R (R Z5707 u126 126) u127 127),Z554,Z554⟩,⟨(R u29 Z1477 29),(R Z6794 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2490 49),Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z802,(R Z6140 u104 104),Z802,Z802⟩,⟨(R Z1791 u39 39),Z7165,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u49 Z2895 49)⟩,⟨⟨Z300,Z4932,Z300,Z300⟩,⟨Z1119,Z6414,Z1119,Z1119⟩,⟨Z2048,(R (R Z7430 u80 80) u88 88),Z2048,Z2048⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z466,(R Z5305 u126 126),Z466,Z466⟩,⟨Z1360,Z6580,Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R (R Z7571 u88 88) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3564⟩,⟨⟨Z574,Z5802,Z574,Z574⟩,⟨(R u93 Z1498 93),(R Z6848 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2529 49),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4096,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z5984 u88 88),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R Z6944 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2591 49)⟩,⟨⟨Z180,Z4773,Z180,Z180⟩,⟨(R Z983 u84 84),(R Z6234 u80 80),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1832,(R (R Z7299 u80 80) u104 104),Z1832,Z1832⟩,Z2999⟩,⟨⟨(R u103 Z346 103),(R Z5027 u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1192,(R (R Z6462 u88 88) u104 104),Z1192,Z1192⟩,⟨(R Z2183 u108 108),Z7496,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3375⟩,⟨⟨Z501,(R Z5531 u127 127),Z501,Z501⟩,⟨Z1410,(R Z6636 u108 108),Z1410,Z1410⟩,⟨(R u45 Z2339 45),(R Z7680 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4334,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z745,Z6020,Z745,Z745⟩,⟨(R (R Z1655 u80 80) u128 128),Z7064,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z255,Z4854,Z255,Z255⟩,⟨(R u20 Z1002 20),(R (R Z6318 u80 80) u104 104),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u109 Z1906 109),(R Z7340 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨Z368,(R Z5113 u126 126),Z368,Z368⟩,⟨(R u29 Z1261 29),(R Z6504 u104 104),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2239 u108 108),Z7516,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3433⟩,⟨⟨Z533,Z5633,Z533,Z533⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z6719 u88 88),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7810 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3729⟩⟩,⟨⟨⟨Z87,Z4674,Z87,Z87⟩,⟨Z787,(R Z6072 u104 104),Z787,Z787⟩,⟨Z1753,Z7093,Z1753,Z1753⟩,(R u120 (R u103 Z2816 103) 120)⟩,⟨⟨Z287,(R Z4896 u126 126),Z287,Z287⟩,⟨(R u93 Z1077 93),(R Z6374 u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2016 103),(R (R Z7404 u80 80) u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5235,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1344,Z6548,Z1344,Z1344⟩,⟨(R u60 Z2259 60),(R Z7542 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3501⟩,⟨⟨Z560,(R Z5745 u126 126),Z560,Z560⟩,⟨(R u93 Z1486 93),(R Z6806 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2506 113),Z3825⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4740,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z6174 u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1809 103),(R (R Z7190 u80 80) u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z323 u39 39),Z4960,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1140,(R Z6422 u108 108),Z1140,Z1140⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z7442 u80 80),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,Z3318⟩,⟨⟨Z476,Z5426,Z476,Z476⟩,⟨Z1381,Z6592,Z1381,Z1381⟩,⟨(R u109 Z2320 109),Z7591,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3574⟩,⟨⟨Z583,Z5838,Z583,Z583⟩,⟨(R u29 Z1505 29),(R Z6857 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2550 113),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z682,Z5992,Z682,Z682⟩,⟨(R u29 Z1569 29),(R Z6952 u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2605 113)⟩,⟨⟨Z189,Z4779,Z189,Z189⟩,⟨Z988,(R Z6246 u88 88),Z988,Z988⟩,⟨Z1836,(R Z7308 u88 88),Z1836,Z1836⟩,(R u60 Z3009 60)⟩,⟨⟨Z356,Z5042,Z356,Z356⟩,⟨(R Z1197 u88 88),(R Z6470 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2187,(R Z7503 u88 88),Z2187,Z2187⟩,Z3386⟩,⟨⟨Z506,Z5545,Z506,Z506⟩,⟨Z1416,Z6654,Z1416,Z1416⟩,⟨(R u109 Z2362 109),(R Z7734 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4534,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z771 u80 80),Z6038,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7074 u80 80) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2734⟩,⟨⟨Z263,Z4863,Z263,Z263⟩,⟨(R u20 Z1007 20),(R Z6334 u80 80),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1936,Z7364,Z1936,Z1936⟩,(R u60 Z3062 60)⟩,⟨⟨Z372,Z5148,Z372,Z372⟩,⟨(R u93 Z1292 93),Z6512,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2245 60),(R Z7523 u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3452⟩,⟨⟨Z541,(R (R Z5652 u126 126) u127 127),Z541,Z541⟩,⟨Z1445,Z6746,Z1445,Z1445⟩,⟨(R u64 Z2454 64),Z7835,(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4703 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z791,Z6082,Z791,Z791⟩,⟨Z1761,(R Z7121 u108 108),Z1761,Z1761⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨Z291,Z4907,Z291,Z291⟩,⟨Z1096,Z6394,Z1096,Z1096⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7409 u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z3183⟩,⟨⟨(R u65 Z434 65),(R Z5257 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z6558,Z1349,Z1349⟩,⟨Z2264,(R Z7547 u108 108),Z2264,Z2264⟩,Z3512⟩,⟨⟨Z564,(R Z5760 u127 127),Z564,Z564⟩,⟨(R u93 Z1490 93),(R (R Z6821 u88 88) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2512 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4745,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z894 20),(R Z6186 u88 88),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1820,Z7206,Z1820,Z1820⟩,(R u60 Z2950 60)⟩,⟨⟨(R u103 Z330 103),Z4974,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1145 u88 88),Z6430,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z7471 u80 80) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3323⟩,⟨⟨Z485,Z5467,Z485,Z485⟩,⟨Z1385,(R Z6606 u104 104),Z1385,Z1385⟩,⟨(R u109 Z2324 109),(R Z7612 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3589⟩,⟨⟨Z591,(R Z5855 u126 126),Z591,Z591⟩,⟨(R u29 Z1509 29),Z6881,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2554 113),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4172,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z696,(R Z6000 u104 104),Z696,Z696⟩,⟨(R u93 Z1590 93),(R Z6980 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z193 u84 84),Z4815,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u20 Z994 20),Z6270,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1848,(R Z7312 u104 104),Z1848,Z1848⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z360,Z5062,Z360,Z360⟩,⟨Z1203,(R Z6480 u88 88),Z1203,Z1203⟩,⟨Z2198,(R Z7507 u88 88),Z2198,Z2198⟩,Z3395⟩,⟨⟨Z511,Z5572,Z511,Z511⟩,⟨(R u20 Z1421 20),Z6664,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2385 45),Z7761,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4553,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z778,Z6052,Z778,Z778⟩,⟨Z1712,(R Z7083 u88 88),Z1712,Z1712⟩,(R u120 Z2764 120)⟩,⟨⟨Z270,Z4870,Z270,Z270⟩,⟨(R u20 Z1011 20),(R Z6354 u88 88),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1957,Z7386,Z1957,Z1957⟩,(R u60 Z3066 60)⟩,⟨⟨Z378,Z5173,Z378,Z378⟩,⟨Z1316,Z6528,Z1316,Z1316⟩,⟨Z2249,(R Z7531 u104 104),Z2249,Z2249⟩,Z3460⟩,⟨⟨Z545,(R Z5679 u127 127),Z545,Z545⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6784 u80 80),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3774⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4708 u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z795,Z6114,Z795,Z795⟩,⟨(R Z1786 u39 39),(R Z7150 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨Z296,(R Z4920 u127 127),Z296,Z296⟩,⟨Z1111,Z6406,Z1111,Z1111⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7419 u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u65 Z452 65),Z5272,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R Z6572 u104 104),Z1356,Z1356⟩,⟨(R u45 Z2307 45),Z7555,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3531⟩,⟨⟨Z569,(R Z5781 u126 126),Z569,Z569⟩,⟨(R u93 Z1494 93),(R Z6827 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2521 113),Z3875⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4751,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z930 u84 84),Z6198,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1824,Z7221,Z1824,Z1824⟩,(R u60 Z2962 60)⟩,⟨⟨Z334,Z4986,Z334,Z334⟩,⟨Z1155,Z6438,Z1155,Z1155⟩,⟨Z2136,(R Z7486 u80 80),Z2136,Z2136⟩,Z3333⟩,⟨⟨Z491,Z5488,Z491,Z491⟩,⟨Z1393,(R Z6614 u104 104),Z1393,Z1393⟩,⟨Z2329,(R Z7646 u88 88),Z2329,Z2329⟩,Z3613⟩,⟨⟨Z605,Z5954,Z605,Z605⟩,⟨(R u93 Z1529 93),(R Z6893 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2558 113),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4083,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z5978,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R Z6933 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2586 49)⟩,⟨⟨Z172,(R Z4767 u127 127),Z172,Z172⟩,⟨(R u20 Z941 20),Z6212,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1829,(R Z7294 u80 80),Z1829,Z1829⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u103 Z342 103),Z5014,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1172,(R Z6456 u88 88),Z1172,Z1172⟩,⟨Z2159,(R Z7493 u104 104),Z2159,Z2159⟩,Z3353⟩,⟨⟨Z498,Z5523,Z498,Z498⟩,⟨Z1406,(R Z6624 u104 104),Z1406,Z1406⟩,⟨(R u45 Z2336 45),(R (R Z7665 u88 88) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4220,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z721 u80 80),Z6010,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1627,Z7054,Z1627,Z1627⟩,(R u60 (R u20 Z2648 20) 60)⟩,⟨⟨(R u65 Z233 65),Z4849,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z999 20),(R Z6306 u80 80),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1867 u104 104),Z7328,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u60 Z3054 60)⟩,⟨⟨Z365,Z5097,Z365,Z365⟩,⟨Z1215,Z6496,Z1215,Z1215⟩,⟨(R Z2236 u108 108),Z7513,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3427⟩,⟨⟨Z519,Z5593,Z519,Z519⟩,⟨(R u20 Z1427 20),Z6704,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2412 109),Z7789,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4616 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z784,Z6066,Z784,Z784⟩,⟨Z1737,(R Z7088 u108 108),Z1737,Z1737⟩,Z2787⟩,⟨⟨Z282,Z4884,Z282,Z282⟩,⟨(R u29 Z1057 29),Z6368,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1974 u104 104),(R Z7401 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5217,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1333,(R Z6542 u108 108),Z1333,Z1333⟩,⟨(R u60 Z2256 60),(R (R Z7539 u104 104) u108 108),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3469⟩,⟨⟨Z555,Z5712,Z555,Z555⟩,⟨(R u29 Z1483 29),(R Z6798 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2491 49),Z3818⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4734,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z6146,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1796 103),Z7170,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z308,(R Z4935 u126 126),Z308,Z308⟩,⟨Z1120,Z6416,Z1120,Z1120⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z7431 u80 80) u88 88),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z471,(R Z5306 u127 127),Z471,Z471⟩,⟨Z1369,Z6582,Z1369,Z1369⟩,⟨(R u109 Z2317 109),(R Z7572 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3566⟩,⟨⟨Z578,(R Z5809 u126 126),Z578,Z578⟩,⟨(R u93 Z1499 93),(R Z6849 u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2530 49),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5986,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),(R Z6947 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2602 113)⟩,⟨⟨Z182,Z4774,Z182,Z182⟩,⟨(R Z984 u84 84),(R Z6235 u80 80),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1833,(R (R Z7300 u80 80) u108 108),Z1833,Z1833⟩,(R u60 Z3005 60)⟩,⟨⟨Z347,Z5036,Z347,Z347⟩,⟨Z1193,(R (R Z6464 u88 88) u104 104),Z1193,Z1193⟩,⟨(R Z2184 u108 108),Z7497,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3382⟩,⟨⟨Z502,Z5537,Z502,Z502⟩,⟨Z1411,(R Z6644 u108 108),Z1411,Z1411⟩,⟨(R u109 Z2356 109),(R Z7685 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4336,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z747,Z6022,Z747,Z747⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z7068 u80 80),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u49 Z2682 49)⟩,⟨⟨Z256,(R Z4858 u127 127),Z256,Z256⟩,⟨(R u20 Z1003 20),(R (R Z6322 u80 80) u108 108),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7341 u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z369,Z5122,Z369,Z369⟩,⟨(R u93 Z1281 93),(R Z6506 u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2240 u108 108),Z7517,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3434⟩,⟨⟨Z534,Z5638,Z534,Z534⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6723 u104 104),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2435,(R Z7820 u108 108),Z2435,Z2435⟩,Z3732⟩⟩,⟨⟨⟨Z88,Z4676,Z88,Z88⟩,⟨Z788,(R Z6074 u108 108),Z788,Z788⟩,⟨Z1755,Z7096,Z1755,Z1755⟩,(R u120 Z2817 120)⟩,⟨⟨Z288,(R Z4897 u127 127),Z288,Z288⟩,⟨(R u93 Z1082 93),Z6378,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2019 103),(R Z7405 u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z406,Z5242,Z406,Z406⟩,⟨Z1345,Z6550,Z1345,Z1345⟩,⟨Z2260,(R Z7543 u104 104),Z2260,Z2260⟩,Z3505⟩,⟨⟨Z561,(R Z5746 u127 127),Z561,Z561⟩,⟨(R u93 Z1487 93),(R Z6810 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2508 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6178,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1815,(R (R Z7194 u80 80) u104 104),Z1815,Z1815⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z325 u39 39),Z4961,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1142 u88 88),(R Z6424 u108 108),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z7451 u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3319⟩,⟨⟨Z478,Z5437,Z478,Z478⟩,⟨Z1382,Z6596,Z1382,Z1382⟩,⟨(R u109 Z2321 109),Z7594,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3575⟩,⟨⟨Z586,(R Z5845 u126 126),Z586,Z586⟩,⟨(R u29 Z1506 29),(R Z6861 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2551 113),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z692,Z5994,Z692,Z692⟩,⟨(R u93 Z1580 93),Z6965,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z190 u84 84),Z4803,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z990 20),Z6254,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1837,Z7309,Z1837,Z1837⟩,Z3018⟩,⟨⟨Z357,(R Z5049 u126 126),Z357,Z357⟩,⟨(R Z1198 u88 88),(R Z6472 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2188 u108 108),(R (R Z7504 u88 88) u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3390⟩,⟨⟨Z507,Z5552,Z507,Z507⟩,⟨(R u60 Z1417 60),Z6656,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2364 109),Z7735,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4536,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z772 u80 80),(R Z6042 u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7078 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2754⟩,⟨⟨Z267,(R Z4866 u126 126),Z267,Z267⟩,⟨(R u20 Z1008 20),(R Z6342 u80 80),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1937,(R Z7377 u108 108),Z1937,Z1937⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨Z373,Z5158,Z373,Z373⟩,⟨(R u93 Z1299 93),Z6514,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2246,(R Z7524 u108 108),Z2246,Z2246⟩,Z3454⟩,⟨⟨Z542,Z5658,Z542,Z542⟩,⟨Z1451,(R Z6764 u80 80),Z1451,Z1451⟩,⟨(R u64 Z2455 64),Z7844,(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4704 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z792,Z6086,Z792,Z792⟩,⟨Z1762,Z7122,Z1762,Z1762⟩,(R u103 Z2832 103)⟩,⟨⟨Z293,Z4909,Z293,Z293⟩,⟨Z1099,(R Z6402 u88 88),Z1099,Z1099⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7411 u80 80) u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u65 Z440 65),Z5263,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,Z6560,Z1352,Z1352⟩,⟨(R u45 Z2297 45),(R Z7548 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3527⟩,⟨⟨Z565,Z5768,Z565,Z565⟩,⟨(R u93 Z1491 93),(R (R Z6822 u88 88) u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2513 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4746,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z908,(R Z6188 u88 88),Z908,Z908⟩,⟨Z1821,(R Z7207 u104 104),Z1821,Z1821⟩,(R u60 Z2958 60)⟩,⟨⟨Z331,(R Z4977 u126 126),Z331,Z331⟩,⟨(R Z1147 u88 88),Z6432,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z7472 u80 80) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3326⟩,⟨⟨Z486,Z5474,Z486,Z486⟩,⟨Z1388,(R Z6608 u104 104),Z1388,Z1388⟩,⟨(R u109 Z2325 109),(R Z7615 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3591⟩,⟨⟨Z593,(R Z5856 u127 127),Z593,Z593⟩,⟨(R u29 Z1510 29),(R Z6886 u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2555 113),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4210,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z714,(R Z6002 u108 108),Z714,Z714⟩,⟨(R u93 Z1591 93),Z6995,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u1 Z195 1),Z4817,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z995 20),Z6286,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1854,(R Z7313 u108 108),Z1854,Z1854⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z361,Z5068,Z361,Z361⟩,⟨Z1204,(R Z6484 u88 88),Z1204,Z1204⟩,⟨Z2199,(R Z7508 u88 88),Z2199,Z2199⟩,Z3413⟩,⟨⟨Z512,(R Z5576 u127 127),Z512,Z512⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6668,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2386 45),(R (R Z7769 u104 104) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4556,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z779,(R Z6054 u88 88),Z779,Z779⟩,⟨Z1733,Z7084,Z1733,Z1733⟩,(R u120 Z2772 120)⟩,⟨⟨Z275,Z4871,Z275,Z275⟩,⟨(R u20 Z1013 20),(R Z6356 u88 88),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1969,Z7390,Z1969,Z1969⟩,(R u60 Z3067 60)⟩,⟨⟨Z379,Z5178,Z379,Z379⟩,⟨Z1328,Z6534,Z1328,Z1328⟩,⟨(R u60 Z2250 60),(R Z7532 u108 108),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3462⟩,⟨⟨Z547,Z5693,Z547,Z547⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z6785 u80 80) u104 104),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R (R (R Z2485 u80 80) u104 104) u128 128),Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4730 u126 126) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z796,Z6116,Z796,Z796⟩,⟨(R Z1787 u39 39),(R Z7152 u108 108),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z297,Z4926,Z297,Z297⟩,⟨Z1114,Z6408,Z1114,Z1114⟩,⟨(R u103 Z2029 103),(R Z7421 u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u64 Z3268 64)⟩,⟨⟨Z455,Z5293,Z455,Z455⟩,⟨Z1357,(R Z6574 u108 108),Z1357,Z1357⟩,⟨(R u109 Z2313 109),Z7559,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3536⟩,⟨⟨Z571,(R Z5782 u127 127),Z571,Z571⟩,⟨(R u93 Z1495 93),Z6839,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2522,Z3876⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4754,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z931 u84 84),(R Z6202 u104 104),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1825,Z7251,Z1825,Z1825⟩,Z2982⟩,⟨⟨(R u103 Z335 103),Z4992,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1158,Z6440,Z1158,Z1158⟩,⟨Z2150,(R Z7489 u88 88),Z2150,Z2150⟩,Z3335⟩,⟨⟨Z492,Z5494,Z492,Z492⟩,⟨Z1394,(R Z6616 u104 104),Z1394,Z1394⟩,⟨(R u45 Z2330 45),(R Z7649 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3614⟩,⟨⟨(R Z612 u80 80),Z5958,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),(R Z6902 u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2574,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4088,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z5980,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z6934 u80 80) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2587 49)⟩,⟨⟨Z176,Z4770,Z176,Z176⟩,⟨Z962,Z6218,Z962,Z962⟩,⟨Z1830,(R (R Z7295 u80 80) u88 88),Z1830,Z1830⟩,(R Z2996 u124 124)⟩,⟨⟨Z343,Z5015,Z343,Z343⟩,⟨Z1186,(R Z6458 u88 88),Z1186,Z1186⟩,⟨Z2170,(R Z7494 u108 108),Z2170,Z2170⟩,Z3359⟩,⟨⟨Z499,Z5526,Z499,Z499⟩,⟨Z1407,(R Z6630 u108 108),Z1407,Z1407⟩,⟨(R u45 Z2337 45),(R (R Z7667 u88 88) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4234,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z724,Z6012,Z724,Z724⟩,⟨(R (R Z1653 u80 80) u88 88),Z7055,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u120 Z2660 120)⟩,⟨⟨Z244,Z4850,Z244,Z244⟩,⟨(R u20 Z1000 20),(R Z6310 u80 80),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1869 u104 104) u108 108),Z7330,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u60 Z3055 60)⟩,⟨⟨Z366,(R Z5100 u126 126),Z366,Z366⟩,⟨Z1254,Z6500,Z1254,Z1254⟩,⟨(R Z2237 u108 108),(R Z7514 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3430⟩,⟨⟨Z522,Z5603,Z522,Z522⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z6716 u80 80),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7797 u104 104) u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4620 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z785,Z6068,Z785,Z785⟩,⟨Z1749,Z7089,Z1749,Z1749⟩,(R Z2809 u56 56)⟩,⟨⟨Z285,Z4889,Z285,Z285⟩,⟨(R u93 Z1070 93),(R Z6370 u104 104),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,(R Z7402 u80 80),Z1975,Z1975⟩,(R u60 Z3072 60)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5220 u126 126),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1335,(R Z6544 u108 108),Z1335,Z1335⟩,⟨Z2257,(R Z7540 u104 104),Z2257,Z2257⟩,Z3472⟩,⟨⟨Z557,Z5720,Z557,Z557⟩,⟨(R u93 Z1484 93),(R Z6799 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2498 49),Z3821⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4736,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6150,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,Z7174,Z1799,Z1799⟩,(R u113 Z2928 113)⟩,⟨⟨Z321,(R Z4936 u127 127),Z321,Z321⟩,⟨Z1128,(R Z6418 u104 104),Z1128,Z1128⟩,⟨(R Z2052 u39 39),(R (R Z7432 u80 80) u88 88),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z472,(R (R Z5312 u126 126) u127 127),Z472,Z472⟩,⟨Z1374,Z6584,Z1374,Z1374⟩,⟨(R u109 Z2318 109),(R Z7576 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3568⟩,⟨⟨Z579,(R Z5810 u127 127),Z579,Z579⟩,⟨(R u29 Z1501 29),Z6850,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2532 49),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4124,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5988,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z6950,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2603 113)⟩,⟨⟨Z185,Z4775,Z185,Z185⟩,⟨(R Z985 u84 84),Z6238,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1834,(R Z7305 u80 80),Z1834,Z1834⟩,(R u60 Z3006 60)⟩,⟨⟨Z353,Z5037,Z353,Z353⟩,⟨(R Z1195 u88 88),(R (R Z6466 u88 88) u108 108),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2185 u108 108),(R Z7501 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3384⟩,⟨⟨Z503,Z5542,Z503,Z503⟩,⟨Z1413,(R Z6646 u108 108),Z1413,Z1413⟩,⟨(R u109 Z2359 109),(R Z7716 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4396,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z748,Z6030,Z748,Z748⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z7069 u80 80),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u113 Z2708 113)⟩,⟨⟨Z261,Z4861,Z261,Z261⟩,⟨(R u20 Z1005 20),(R Z6326 u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7351,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u60 Z3060 60)⟩,⟨⟨Z370,Z5143,Z370,Z370⟩,⟨(R u93 Z1286 93),(R Z6508 u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,Z7520,Z2241,Z2241⟩,Z3437⟩,⟨⟨Z536,(R Z5645 u126 126),Z536,Z536⟩,⟨Z1440,Z6725,Z1440,Z1440⟩,⟨(R u64 Z2452 64),(R Z7821 u108 108),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4701 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z789,Z6078,Z789,Z789⟩,⟨Z1756,(R (R Z7110 u88 88) u104 104),Z1756,Z1756⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨Z289,(R (R Z4903 u126 126) u127 127),Z289,Z289⟩,⟨(R u93 Z1083 93),Z6382,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2021 103),(R Z7407 u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u1 Z408 1),(R Z5245 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z6552,Z1347,Z1347⟩,⟨(R u60 Z2261 60),(R Z7544 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3506⟩,⟨⟨Z562,(R (R Z5752 u126 126) u127 127),Z562,Z562⟩,⟨(R u93 Z1488 93),(R Z6811 u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2509 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4742,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z6182,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R Z7200 u80 80),Z1818,Z1818⟩,Z2942⟩,⟨⟨Z328,Z4969,Z328,Z328⟩,⟨(R Z1143 u88 88),Z6426,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),(R Z7459 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3320⟩,⟨⟨Z481,Z5459,Z481,Z481⟩,⟨Z1383,(R (R Z6602 u104 104) u108 108),Z1383,Z1383⟩,⟨(R u109 Z2322 109),Z7599,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3577⟩,⟨⟨Z588,(R Z5846 u127 127),Z588,Z588⟩,⟨(R u29 Z1507 29),(R Z6863 u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2552 113),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z694,Z5996,Z694,Z694⟩,⟨(R u93 Z1581 93),(R (R Z6974 u88 88) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z191 u84 84),Z4804,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z992 20),(R Z6262 u104 104),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1838,Z7310,Z1838,Z1838⟩,Z3041⟩,⟨⟨Z358,(R Z5050 u127 127),Z358,Z358⟩,⟨(R Z1199 u88 88),(R Z6474 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2189,(R (R Z7505 u88 88) u108 108),Z2189,Z2189⟩,Z3392⟩,⟨⟨Z508,Z5553,Z508,Z508⟩,⟨(R u20 Z1418 20),Z6658,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2381 u126 126),(R Z7748 u108 108),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4548 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z773 u80 80),Z6046,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7080 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2757 u56 56)⟩,⟨⟨Z268,(R Z4867 u127 127),Z268,Z268⟩,⟨(R u20 Z1009 20),(R Z6344 u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1940,(R Z7380 u108 108),Z1940,Z1940⟩,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨Z374,Z5160,Z374,Z374⟩,⟨Z1304,Z6516,Z1304,Z1304⟩,⟨Z2247,Z7525,Z2247,Z2247⟩,Z3455⟩,⟨⟨Z543,Z5666,Z543,Z543⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6780 u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2457,Z7846,Z2457,Z2457⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4706 u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z793,Z6094,Z793,Z793⟩,⟨Z1763,Z7125,Z1763,Z1763⟩,(R u120 Z2867 120)⟩,⟨⟨Z294,Z4911,Z294,Z294⟩,⟨Z1107,(R Z6403 u88 88),Z1107,Z1107⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7415 u80 80) u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z3237⟩,⟨⟨(R u65 Z441 65),Z5270,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z6562,Z1353,Z1353⟩,⟨(R u45 Z2298 45),(R Z7549 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3528⟩,⟨⟨Z566,Z5769,Z566,Z566⟩,⟨(R u93 Z1492 93),(R Z6823 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2514 113),Z3873⟩⟩,⟨⟨⟨Z139,(R Z4749 u126 126),Z139,Z139⟩,⟨Z926,Z6190,Z926,Z926⟩,⟨Z1822,(R Z7208 u108 108),Z1822,Z1822⟩,(R u60 Z2959 60)⟩,⟨⟨Z332,(R Z4978 u127 127),Z332,Z332⟩,⟨Z1148,Z6434,Z1148,Z1148⟩,⟨(R u109 Z2121 109),(R Z7477 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3327⟩,⟨⟨Z488,Z5475,Z488,Z488⟩,⟨Z1391,(R Z6610 u104 104),Z1391,Z1391⟩,⟨(R u109 Z2326 109),Z7625,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3593⟩,⟨⟨Z594,(R (R Z5862 u126 126) u127 127),Z594,Z594⟩,⟨(R u93 Z1527 93),Z6887,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2556 113),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4212,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),(R Z6004 u108 108),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),Z7029,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z221 65),Z4820,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z996 20),(R Z6294 u80 80),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1860,Z7314,Z1860,Z1860⟩,(R Z3049 u124 124)⟩,⟨⟨Z362,(R Z5072 u127 127),Z362,Z362⟩,⟨(R u20 Z1207 20),(R Z6486 u88 88),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2209,(R Z7509 u88 88),Z2209,Z2209⟩,Z3417⟩,⟨⟨Z513,(R Z5579 u126 126),Z513,Z513⟩,⟨(R u60 Z1423 60),Z6680,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2395 45),(R Z7770 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4567,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z780,(R Z6056 u88 88),Z780,Z780⟩,⟨Z1734,Z7085,Z1734,Z1734⟩,(R u120 Z2773 120)⟩,⟨⟨Z276,(R Z4874 u126 126),Z276,Z276⟩,⟨Z1042,Z6358,Z1042,Z1042⟩,⟨(R Z1971 u104 104),(R Z7398 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u60 Z3068 60)⟩,⟨⟨Z380,(R Z5185 u126 126),Z380,Z380⟩,⟨Z1329,Z6536,Z1329,Z1329⟩,⟨Z2251,Z7533,Z2251,Z2251⟩,Z3463⟩,⟨⟨Z548,(R Z5700 u126 126),Z548,Z548⟩,⟨(R u29 Z1469 29),(R Z6787 u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R (R (R Z2486 u80 80) u104 104) u108 108) u128 128),Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4731 u126 126) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z797,(R Z6122 u88 88),Z797,Z797⟩,⟨(R Z1788 u39 39),(R Z7155 u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z298,Z4927,Z298,Z298⟩,⟨Z1116,Z6410,Z1116,Z1116⟩,⟨Z2041,(R (R (R Z7426 u80 80) u88 88) u104 104),Z2041,Z2041⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z459,Z5298,Z459,Z459⟩,⟨Z1358,(R Z6576 u108 108),Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R Z7567 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3538⟩,⟨⟨Z572,(R (R Z5788 u126 126) u127 127),Z572,Z572⟩,⟨(R u93 Z1496 93),(R Z6841 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2525 49),Z3879⟩⟩,⟨⟨⟨Z159,Z4757,Z159,Z159⟩,⟨(R Z932 u84 84),(R Z6204 u104 104),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1826,(R Z7275 u108 108),Z1826,Z1826⟩,Z2992⟩,⟨⟨(R u103 Z336 103),Z4997,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1167,(R Z6450 u88 88),Z1167,Z1167⟩,⟨Z2151,Z7490,Z2151,Z2151⟩,Z3341⟩,⟨⟨Z495,(R Z5501 u126 126),Z495,Z495⟩,⟨Z1395,(R Z6618 u104 104),Z1395,Z1395⟩,⟨(R u45 Z2331 45),(R Z7654 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3620⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5966,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z6903,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2575,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4094,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z5982 u88 88),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z6938 u80 80) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2589 49)⟩,⟨⟨Z178,Z4772,Z178,Z178⟩,⟨Z979,Z6226,Z979,Z979⟩,⟨Z1831,(R Z7298 u80 80),Z1831,Z1831⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u103 Z344 103),Z5016,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1187,(R Z6460 u88 88),Z1187,Z1187⟩,⟨Z2181,Z7495,Z2181,Z2181⟩,Z3373⟩,⟨⟨Z500,Z5527,Z500,Z500⟩,⟨Z1409,(R Z6632 u108 108),Z1409,Z1409⟩,⟨(R u45 Z2338 45),(R (R Z7670 u88 88) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4236,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z729,Z6014,Z729,Z729⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z7056 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u120 Z2666 120)⟩,⟨⟨Z247,Z4853,Z247,Z247⟩,⟨(R u20 Z1001 20),(R Z6314 u80 80),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7339 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z367,(R Z5101 u127 127),Z367,Z367⟩,⟨(R u29 Z1255 29),(R Z6502 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u108 108),(R Z7515 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3432⟩,⟨⟨Z531,Z5608,Z531,Z531⟩,⟨(R u60 Z1429 60),Z6718,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2421 109),(R Z7809 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4668 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z786,(R Z6070 u104 104),Z786,Z786⟩,⟨Z1752,Z7092,Z1752,Z1752⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z286,(R Z4893 u127 127),Z286,Z286⟩,⟨(R u93 Z1076 93),(R Z6372 u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1976 u104 104),(R (R Z7403 u80 80) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5230,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1336,Z6546,Z1336,Z1336⟩,⟨(R u60 Z2258 60),(R Z7541 u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3496⟩,⟨⟨Z559,Z5733,Z559,Z559⟩,⟨(R u93 Z1485 93),Z6804,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2505 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4737,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6170,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1808 103),(R Z7188 u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z322 u39 39),Z4957,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1139,(R Z6420 u104 104),Z1139,Z1139⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z7441 u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3317⟩,⟨⟨Z475,Z5422,Z475,Z475⟩,⟨Z1380,Z6588,Z1380,Z1380⟩,⟨(R u109 Z2319 109),Z7586,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3572⟩,⟨⟨Z580,(R (R Z5816 u126 126) u127 127),Z580,Z580⟩,⟨(R u29 Z1502 29),(R (R Z6856 u104 104) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2549 113),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z671,Z5990,Z671,Z671⟩,⟨(R u29 Z1568 29),(R Z6951 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z188 u84 84),Z4777,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z986 u84 84),Z6242,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1835,Z7307,Z1835,Z1835⟩,(R u60 Z3007 60)⟩,⟨⟨Z355,(R Z5041 u127 127),Z355,Z355⟩,⟨(R Z1196 u88 88),(R (R Z6468 u88 88) u108 108),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2186 u108 108),(R Z7502 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3385⟩,⟨⟨Z504,Z5544,Z504,Z504⟩,⟨(R u20 Z1415 20),(R Z6648 u108 108),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2360 109),Z7725,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4520,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z750,Z6034,Z750,Z750⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z7070 u80 80) u88 88),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,Z2731⟩,⟨⟨Z262,Z4862,Z262,Z262⟩,⟨(R u20 Z1006 20),(R Z6328 u80 80),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1924,Z7356,Z1924,Z1924⟩,(R u60 Z3061 60)⟩,⟨⟨Z371,(R Z5147 u127 127),Z371,Z371⟩,⟨(R u93 Z1287 93),Z6510,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2243,Z7522,Z2243,Z2243⟩,Z3451⟩,⟨⟨Z539,(R Z5646 u127 127),Z539,Z539⟩,⟨Z1442,(R Z6733 u80 80),Z1442,Z1442⟩,⟨Z2453,(R Z7825 u108 108),Z2453,Z2453⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4702 u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z790,Z6080,Z790,Z790⟩,⟨Z1760,(R Z7115 u88 88),Z1760,Z1760⟩,(R u120 Z2820 120)⟩,⟨⟨Z290,Z4904,Z290,Z290⟩,⟨Z1095,Z6386,Z1095,Z1095⟩,⟨(R u103 Z2022 103),(R Z7408 u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u1 Z420 1),Z5248,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1348,Z6554,Z1348,Z1348⟩,⟨(R u60 Z2262 60),(R Z7546 u108 108),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3510⟩,⟨⟨Z563,(R Z5759 u126 126),Z563,Z563⟩,⟨(R u93 Z1489 93),Z6812,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2511 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4744,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z883,Z6184,Z883,Z883⟩,⟨Z1819,(R Z7203 u88 88),Z1819,Z1819⟩,Z2946⟩,⟨⟨Z329,Z4970,Z329,Z329⟩,⟨(R Z1144 u88 88),Z6428,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z7466 u80 80) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3321⟩,⟨⟨Z483,Z5464,Z483,Z483⟩,⟨Z1384,(R (R Z6604 u104 104) u108 108),Z1384,Z1384⟩,⟨(R u109 Z2323 109),(R Z7606 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3578⟩,⟨⟨Z590,(R (R Z5852 u126 126) u127 127),Z590,Z590⟩,⟨(R u29 Z1508 29),Z6876,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2553 113),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4170,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z695,(R Z5998 u104 104),Z695,Z695⟩,⟨(R u93 Z1582 93),(R Z6979 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z192 u84 84),Z4807,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z993 20),(R Z6266 u108 108),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1847,Z7311,Z1847,Z1847⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z359,(R (R Z5056 u126 126) u127 127),Z359,Z359⟩,⟨(R u20 Z1202 20),(R Z6476 u88 88),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2197,(R Z7506 u88 88),Z2197,Z2197⟩,Z3393⟩,⟨⟨Z509,(R Z5558 u127 127),Z509,Z509⟩,⟨(R u60 Z1420 60),Z6660,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2383 45),Z7757,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4552 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z774 u80 80),Z6050,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7082,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2763 120)⟩,⟨⟨Z269,Z4869,Z269,Z269⟩,⟨(R u20 Z1010 20),Z6350,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1943,(R Z7381 u108 108),Z1943,Z1943⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨Z377,(R Z5163 u126 126),Z377,Z377⟩,⟨Z1307,Z6518,Z1307,Z1307⟩,⟨(R u60 Z2248 60),Z7528,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3458⟩,⟨⟨Z544,Z5667,Z544,Z544⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z6781 u80 80) u88 88),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R (R (R Z2482 u104 104) u108 108) u128 128),Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4707 u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z794,(R Z6110 u80 80),Z794,Z794⟩,⟨Z1765,Z7126,Z1765,Z1765⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨Z295,Z4916,Z295,Z295⟩,⟨Z1108,(R Z6404 u88 88),Z1108,Z1108⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7417 u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u65 Z447 65),Z5271,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z6564,Z1354,Z1354⟩,⟨(R u45 Z2304 45),(R Z7550 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3530⟩,⟨⟨Z567,Z5774,Z567,Z567⟩,⟨(R u93 Z1493 93),(R Z6826 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2515 113),Z3874⟩⟩,⟨⟨⟨Z141,(R Z4750 u127 127),Z141,Z141⟩,⟨Z927,Z6194,Z927,Z927⟩,⟨Z1823,Z7209,Z1823,Z1823⟩,(R u60 Z2961 60)⟩,⟨⟨(R u103 Z333 103),Z4985,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1154,Z6436,Z1154,Z1154⟩,⟨(R u109 Z2122 109),(R Z7481 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3328⟩,⟨⟨Z489,Z5476,Z489,Z489⟩,⟨Z1392,(R Z6612 u104 104),Z1392,Z1392⟩,⟨(R u109 Z2328 109),Z7630,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3594⟩,⟨⟨Z599,(R (R Z5868 u126 126) u127 127),Z599,Z599⟩,⟨(R u93 Z1528 93),(R Z6889 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2557 113),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4213,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z719 u80 80),Z6006,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1623,Z7034,Z1623,Z1623⟩,Z2628⟩,⟨⟨(R u65 Z226 65),Z4833,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z997 20),(R Z6298 u80 80),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7318,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z363,Z5093,Z363,Z363⟩,⟨Z1209,(R Z6488 u88 88),Z1209,Z1209⟩,⟨Z2212,(R Z7510 u88 88),Z2212,Z2212⟩,Z3422⟩,⟨⟨Z516,(R Z5580 u127 127),Z516,Z516⟩,⟨(R u20 Z1424 20),Z6682,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2398 45),(R Z7776 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z781,Z6058,Z781,Z781⟩,⟨Z1735,Z7086,Z1735,Z1735⟩,(R u120 Z2776 120)⟩,⟨⟨Z277,(R Z4875 u127 127),Z277,Z277⟩,⟨(R u29 Z1044 29),Z6362,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1972 u104 104),(R (R Z7399 u80 80) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5186 u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,(R Z6538 u104 104),Z1330,Z1330⟩,⟨(R u60 Z2252 60),Z7536,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3464⟩,⟨⟨Z550,(R Z5701 u127 127),Z550,Z550⟩,⟨(R u29 Z1473 29),(R Z6791 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R (R (R Z2487 u80 80) u104 104) u108 108) u128 128),Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4732 u126 126) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z799,Z6126,Z799,Z799⟩,⟨Z1789,(R Z7156 u108 108),Z1789,Z1789⟩,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z299,Z4931,Z299,Z299⟩,⟨Z1117,Z6412,Z1117,Z1117⟩,⟨Z2045,(R (R Z7428 u80 80) u88 88),Z2045,Z2045⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z465,(R Z5302 u127 127),Z465,Z465⟩,⟨Z1359,Z6578,Z1359,Z1359⟩,⟨(R u109 Z2315 109),(R (R Z7570 u88 88) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3540⟩,⟨⟨Z573,Z5797,Z573,Z573⟩,⟨(R u93 Z1497 93),Z6842,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2528 49),Z3880⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4758,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z933 u84 84),(R Z6206 u108 108),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1827,Z7285,Z1827,Z1827⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z340,Z5007,Z340,Z340⟩,⟨Z1169,(R Z6452 u88 88),Z1169,Z1169⟩,⟨Z2152,Z7491,Z2152,Z2152⟩,Z3351⟩,⟨⟨Z496,(R Z5502 u127 127),Z496,Z496⟩,⟨Z1396,(R Z6620 u104 104),Z1396,Z1396⟩,⟨(R u45 Z2332 45),(R (R Z7661 u88 88) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3632⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5970 u80 80),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1534 93),Z6918,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2578 49),Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21623 ok21623)
