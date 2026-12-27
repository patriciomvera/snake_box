import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s34724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 57349) (lf 57349)) (node (lf 237595) (lf 86871887822876) (lf 237595) (lf 237595)) (node (lf 101716973658265) (lf 116561655005256) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843423) (lf 127552744914956) (lf 1843423) (lf 1843423))) (node (node (lf 79791760533807327459983364) (lf 3195205) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 7822194193255813709854) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114325167) (lf 1130511268139532302) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 127554355527716) (lf 7449927751) (lf 7449927751))) (node (node (lf 87420906365063) (lf 3252619) (lf 87420906365063) (lf 87420906365063)) (node (lf 11745452199) (lf 8855337967672552390696) (lf 11745452199) (lf 11745452199)) (node (lf 57729796874249) (lf 1130504672680280102) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194343) (lf 8707610890496253411364) (lf 16175194343) (lf 16175194343))) (node (node (lf 6641530511650192507012) (lf 7822320286348798918672) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 117659421818926) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 78074452492296) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323415) (lf 8707908145663846449220) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 4630585349) (lf 4630585349)) (node (lf 1302559) (lf 7379481341585722294300) (lf 1302559) (lf 1302559)) (node (lf 2056381) (lf 1835104) (lf 2056381) (lf 2056381)) (node (lf 1585320401457315920) (lf 1044912086343942156) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379382255801213173892) (lf 3211601) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 7822284265248361283614) (lf 128105521160359) (lf 128105521160359)) (node (lf 1459221260487163973) (lf 10403102742) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 1908841) (lf 130854232637496) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 3441023) (lf 44531361898505) (lf 44531361898505)) (node (lf 11745435793) (lf 98967589650476) (lf 11745435793) (lf 11745435793)) (node (lf 15772246155) (lf 1130531062167699512) (lf 15772246155) (lf 15772246155)) (node (lf 1657386792662171728) (lf 9003074047650059616292) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 84023517546408279848181778) (lf 85772107743256) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 31339772796967) (lf 105565196386356) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603593) (lf 6125057697579801018376) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711431637323710524) (lf 1099005860212703320) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 105563585773596) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 1130485978969063432) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 134150351650836) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888523) (lf 3440993) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745468587) (lf 131951999451166) (lf 11745468587) (lf 11745468587)) (node (lf 1468229559387750471) (lf 16845832248) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1080992019110232232) (lf 134153707094086) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14161207443) (lf 7379400270195359711248) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475363537064) (lf 109962706092076) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1513262256791027728) (lf 138001997561926) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577896691) (lf 9003056034351061729318) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 7822194189957278826520) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 7822284278442500816950) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 7231952413996934955016) (lf 1810635) (lf 1810635)) (lf 141303419248833))) (node (node (node (lf 11208302727) (lf 3178809) (lf 11208302727) (lf 11208302727)) (node (lf 10846928735012546469894) (lf 9371900838335818137628) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4362592287) (lf 1130537656016338952) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 17181098006) (lf 16443580645) (lf 16443580645))) (node (node (lf 774698310208405636) (lf 3244397) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15906218155) (lf 98967321215016) (lf 15906218155) (lf 15906218155)) (node (lf 57729259987013) (lf 16846323828) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057873069) (lf 129757942218856) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321931657363) (lf 95667175669776) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864371) (lf 98967723868206) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 138005219033176) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 1044936275599753272) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 48932092846101) (lf 9371810764144247308312) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558569) (lf 109964048269376) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321693) (lf 1044909887320621064) (lf 6510321693) (lf 6510321693)) (lf 3350935)))) (node (node (node (node (lf 1161938600137375748) (lf 3490065) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1269907) (lf 6641584557038233780252) (lf 1269907) (lf 1269907)) (node (lf 833265998702641304) (lf 116561655005256) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17114587351) (lf 828739303156154380) (lf 17114587351) (lf 17114587351))) (node (node (lf 79791760605869320014209028) (lf 3342661) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 95668115193886) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702584) (lf 1130538755930636302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 11140726822) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745239183) (lf 3187075) (lf 11745239183) (lf 11745239183)) (node (lf 11745419407) (lf 1376296) (lf 11745419407) (lf 11745419407)) (node (lf 128106595147913) (lf 137999850078246) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718443) (lf 828752497295687716) (lf 17114718443) (lf 17114718443))) (node (node (lf 7822230220957683957892) (lf 1179664) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 7896161322331974303790) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 7305586267904576503816) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280365782) (lf 1044943972181147718) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 2483200005) (lf 2483200005)) (node (lf 10551960982613777399822) (lf 6715425576528734748700) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056383) (lf 117661971955796) (lf 2056383) (lf 2056383)) (node (lf 140752589668572) (lf 9530179598) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7379454317793767399556) (lf 3424599) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15637749925) (lf 109961766567966) (lf 15637749925) (lf 15637749925)) (node (lf 1459221260487139332) (lf 1130511268676403222) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 108807456308923179341512744) (lf 108864805060676) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1225023080250851336) (lf 5829855753602429288464) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16174669969) (lf 7822239236948668891180) (lf 16174669969) (lf 16174669969)) (node (lf 14966907023) (lf 1130538758749208632) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363561) (lf 828753596807315494) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615582834835) (lf 86871619387416) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508503) (lf 109963242962996) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 8560027915313891016712) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884494345342271550) (lf 1153055660864077932) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1543577607) (lf 3309867) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 9371810766343270563868) (lf 125906229502117) (lf 125906229502117)) (node (lf 499757) (lf 1130493675550572552) (lf 499757) (lf 499757)) (node (lf 1876069) (lf 828743700665794580) (lf 1876069) (lf 1876069))) (node (node (lf 9887580933094851559428) (lf 3162467) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15772016811) (lf 94569274638376) (lf 15772016811) (lf 15772016811)) (node (lf 1468229559387742214) (lf 16845946950) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7315742795) (lf 15570108496) (lf 7315742795) (lf 7315742795))) (node (node (lf 29139004465171) (lf 86871082516496) (lf 29139004465171) (lf 29139004465171)) (node (lf 1080969475229286544) (lf 131952938975276) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 5839151123) (lf 1130534361642156102) (lf 5839151123) (lf 5839151123)) (node (lf 16577880243) (lf 882806687403638840) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 7084333434206809341976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 109963377180726) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827019) (lf 8707691939896383438856) (lf 1827019) (lf 1827019)) (lf 1157564758318907584))) (node (node (node (lf 13355835527) (lf 3391803) (lf 13355835527) (lf 13355835527)) (node (lf 100617059377319) (lf 131951865233436) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341879) (lf 1130484879725854732) (lf 8523341879) (lf 8523341879)) (node (lf 15906676933) (lf 9076626829067826954262) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3211631) (lf 1171471) (lf 1171471)) (node (lf 15906218149) (lf 100066832859176) (lf 15906218149) (lf 15906218149)) (node (lf 44535120453641) (lf 2097307) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080994218402152620) (lf 135255768875116) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108525670547) (lf 7822230214356251344912) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325255864357) (lf 7896026214343152943150) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 1130537662458789992) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 1153049060304551992) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 131951596797976) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 117660629778496) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305045) (lf 1044909887320686600) (lf 15101305045) (lf 15101305045)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 1138823) (lf 1138823)) (node (lf 10478164998020038606860) (lf 92369446043676) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499755) (lf 117661971955796) (lf 499755) (lf 499755)) (node (lf 17114587295) (lf 891789697402585100) (lf 17114587295) (lf 17114587295))) (node (node (lf 84122371432581) (lf 3260743) (lf 84122371432581) (lf 84122371432581)) (node (lf 11342766245) (lf 98966650126366) (lf 11342766245) (lf 11342766245)) (node (lf 175926223028280) (lf 1130504671472320532) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257831) (lf 135251071254566) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971407) (lf 117659019165736) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044945627757707400) (lf 1130534359494672422) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718383) (lf 1153022670682914852) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650343447) (lf 117657408552976) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 9371909855430677545006) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 107761266884616) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050110474928310) (lf 127550328864848) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 10000343173) (lf 10000343173)) (node (lf 999886538786652302) (lf 8855247889082935050268) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056363) (lf 123159664394326) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 17181032462) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3293529) (lf 9597722763) (lf 9597722763)) (node (lf 12416524425) (lf 131951999451166) (lf 12416524425) (lf 12416524425)) (node (lf 125908377182341) (lf 1130533258909286422) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789404873) (lf 129755526299716) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731940489) (lf 7084234350616960499728) (lf 9731940489) (lf 9731940489)) (node (lf 12953428113) (lf 9371765739143089799212) (lf 12953428113) (lf 12953428113)) (node (lf 130855441318030) (lf 107762542116932) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175177961) (lf 1153022670817132582) (lf 16175177961) (lf 16175177961))) (node (node (lf 118208171548823) (lf 92369177608216) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 1474612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691760790363645214744) (lf 6789149491433807593480) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 9445881521099734106334))) (node (node (node (lf 2617368583) (lf 3408175) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682631073957) (lf 109961632350236) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12953559197) (lf 1130511267736879112) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 1044916484390453268) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3309923) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741897609229) (lf 7084333443002902364200) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 2056280) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 16509747280) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 7379454313390888255504) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 116559775957036) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 16845045840) (lf 16309215443) (lf 16309215443)) (node (lf 7852679253) (lf 891813887195267128) (lf 7852679253) (lf 7852679253))) (node (node (lf 13745439023113) (lf 9371729699350954491928) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 139650191573046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 882780299661443080) (lf 2056403) (lf 2056403)) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981531660455) (lf 7379454321087469649950) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12953575607) (lf 1130504670935449612) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 1107967979624726550) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 3408241) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739076749) (lf 105564391079976) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 1130504672546062372) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 135256305746036) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 7822239221555506102288) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337380) (lf 7822284274044454305838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 1130537662727225452) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975031351) (lf 9002902928456405270596) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462601) (lf 8855392002071987912728) (lf 101715094462601) (lf 101715094462601)) (node (lf 11511056563710483300376) (lf 7896161332227578953792) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1826911) (lf 1153049057083326472) (lf 1826911) (lf 1826911)) (lf 3211529)))) (node (node (node (node (lf 1089541) (lf 3375389) (lf 1089541) (lf 1089541)) (node (lf 990878240020267148) (lf 7895981168451274506268) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564861) (lf 131955757547606) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 1044912086343876620) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001391241) (lf 3244363) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524455) (lf 100066161770526) (lf 12416524455) (lf 12416524455)) (node (lf 17248559293) (lf 1130533258775068692) (lf 17248559293) (lf 17248559293)) (node (lf 16577781959) (lf 12348686392) (lf 16577781959) (lf 16577781959))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953444525) (lf 95669054717996) (lf 12953444525) (lf 12953444525)) (node (lf 1663051) (lf 1130511270958104632) (lf 1663051) (lf 1663051)) (node (lf 62129856946257) (lf 1044925280483475492) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47830836371475) (lf 6420169582758764707864) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002839869819446395028) (lf 7379517383576880857140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 127552476479496) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056427) (lf 135247849783376) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 100066027552796) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 139654083887216) (lf 4362575925) (lf 4362575925)) (node (lf 1594336947366314084) (lf 107762072190996) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 13624270987) (lf 3539291) (lf 13624270987) (lf 13624270987)) (node (lf 8560118005452542083208) (lf 116558836432926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1026937276696404100) (lf 16845668388) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1080992019110461640) (lf 13288210502) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10134659219) (lf 7895891089861657165840) (lf 10134659219) (lf 10134659219)) (node (lf 16174817449) (lf 9371810775139363586092) (lf 16174817449) (lf 16174817449)) (node (lf 62128917192777) (lf 1130533261996294212) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 91265371340838) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488019) (lf 6420241640352802766872) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 131953475846196) (lf 105015777091751) (lf 105015777091751)) (node (lf 778267) (lf 8560036922513145774088) (lf 778267) (lf 778267)) (lf 9408965512754617893054))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 1277980) (lf 1368103) (lf 1368103)) (node (lf 864795044384964764) (lf 1044920334828765192) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852564549) (lf 10067050518) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293082253) (lf 3309929) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865973856059404) (lf 8264925063722461151272) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1035945575462789254) (lf 16846258284) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315742765) (lf 15972810840) (lf 7315742765) (lf 7315742765))) (node (node (lf 83418980732527781374738436) (lf 94567664025616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16308953267) (lf 131952938975276) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 138004279394392) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 1062950674377605176) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48929945346057) (lf 7379517368183718068248) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515577) (lf 117659958689846) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 891787498916200456) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260675))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 8855193846986918133790) (lf 1384489) (lf 1384489)) (node (lf 12819292335) (lf 1130537656284774412) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 101166076067876) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448974183116652550) (lf 3228021) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 105564391079976) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 137999715860516) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584177088541573222) (lf 7231871364596804927524) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 99516339626117) (lf 8855301925681393827856) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740197) (lf 109962840309806) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653250196) (lf 76974940848136) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798732086115580952630) (lf 1098986069003206724) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 101165338640532) (lf 139648178307096) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288719513) (lf 9371909865326282195008) (lf 106115288719513) (lf 106115288719513)) (node (lf 8523604055) (lf 91268860657676) (lf 8523604055) (lf 8523604055)) (lf 3178765))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (node (lf 253979) (lf 86871887822876) (lf 253979) (lf 253979)) (node (lf 106115288604825) (lf 131954818023496) (lf 106115288604825) (lf 106115288604825)) (node (lf 17114603743) (lf 129751768203276) (lf 17114603743) (lf 17114603743))) (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 94568603549726) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114325151) (lf 1130512367651176462) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 135250937036836) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956871) (lf 3277175) (lf 9731956871) (lf 9731956871)) (node (lf 11745452175) (lf 109962437656616) (lf 11745452175) (lf 11745452175)) (node (lf 57730333745161) (lf 1130511269750145062) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114734831) (lf 9002758795676143108132) (lf 17114734831) (lf 17114734831))) (node (node (lf 7822122132367603810436) (lf 109960827043856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 131953073193006) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 81372987424776) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323383) (lf 108857557385286) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 1409392645) (lf 1409392645)) (node (lf 10551816850382935736334) (lf 95667980976156) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 1966192) (lf 1564851) (lf 1564851)) (node (lf 1585320401323098192) (lf 101164599672846) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7379454313395251101828) (lf 3244369) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 8855301933377975222302) (lf 128104447402121) (lf 128104447402121)) (node (lf 1459212463588810756) (lf 16845553686) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 62129453998121) (lf 134152767569976) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361882121) (lf 3506559) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174669993) (lf 98967589650476) (lf 16174669993) (lf 16174669993)) (node (lf 16040681671) (lf 1130533261190987832) (lf 16040681671) (lf 16040681671)) (node (lf 132507192107241) (lf 1153051257985663012) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84023517546404981246148614) (lf 7895909108658213191704) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 9371810779537410097204) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106603545) (lf 6789140484234552836104) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 1108013059601662040) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 7822284264148849655836) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074909) (lf 10402988040) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 135249863294996) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559941) (lf 3490145) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611234443) (lf 9372026940224896368670) (lf 11611234443) (lf 11611234443)) (node (lf 1468220762355195910) (lf 13154607172) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1080992018976014504) (lf 135253218738246) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7748434236364146507923) (lf 7822122127965194256400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080959579624636560) (lf 116559775957036) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1513271052884049936) (lf 1044943975603830854) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16443662547) (lf 1153049059096592422) (lf 16443662547) (lf 16443662547))) (node (node (lf 6715326495144419672198) (lf 7895981166252251250712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 105565330604086) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 828737103596027912) (lf 2056413) (lf 2056413)) (lf 141304291786976))) (node (node (node (lf 13355786375) (lf 3211577) (lf 13355786375) (lf 13355786375)) (node (lf 10847144907794660253702) (lf 8855401011470265925660) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8523358271) (lf 1130538755527983112) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 7305658333195195957270) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907479523466) (lf 3260781) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 95119232770189) (lf 9371756729744811786280) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 16509747227) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057823917) (lf 135255500439656) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516071190675) (lf 7822203192758487072784) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412517) (lf 7084369475098456277038) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 17181925464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416484532) (lf 1071957873766629432) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 48932092846089) (lf 109961363914776) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558553) (lf 7822320312737077985344) (lf 35737953558553) (lf 35737953558553)) (node (lf 761941) (lf 1062924286098538504) (lf 761941) (lf 761941)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 1106053) (lf 1106053)) (node (lf 1269899) (lf 7379454319987958022172) (lf 1269899) (lf 1269899)) (node (lf 864792845495894168) (lf 117661166649416) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14967038111) (lf 882782498147827724) (lf 14967038111) (lf 14967038111))) (node (node (lf 84122371432583) (lf 3162439) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 95668115193886) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702584) (lf 10403086356) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 11140792358) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 3219847) (lf 96217938911371) (lf 96217938911371)) (node (lf 16040452263) (lf 139649252048936) (lf 16040452263) (lf 16040452263)) (node (lf 128106595131529) (lf 1044926383417786406) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943791) (lf 8560118002699601379364) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822230220957885309060) (lf 139647641436176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025301) (lf 116559910174766) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 90169080578056) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144050111280365750) (lf 1062958370959065158) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 4630683653) (lf 4630683653)) (node (lf 105014031999119) (lf 7084360458003596869660) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466539) (lf 9371909876321398472788) (lf 1466539) (lf 1466539)) (node (lf 140752589668572) (lf 129751902421006) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1138699) (lf 3490135) (lf 1138699) (lf 1138699)) (node (lf 101716168319113) (lf 109961766567966) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377215173) (lf 1130512368188047382) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282128667113555558440) (lf 13153992772) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79724190736521) (lf 6420151563962208682000) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953428137) (lf 7896026213243641315372) (lf 12953428137) (lf 12953428137)) (node (lf 16040648847) (lf 891820488761327684) (lf 16040648847) (lf 16040648847)) (node (lf 16175194345) (lf 8560118003799113007142) (lf 16175194345) (lf 16175194345))) (node (node (lf 118207768879251) (lf 9371657641756916432920) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 116560312827956) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 8707601867903835865096) (lf 53332287332377) (lf 53332287332377)) (lf 141304358953199))) (node (node (node (lf 2617319431) (lf 3375405) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 109961632350236) (lf 125905692565637) (lf 125905692565637)) (node (lf 499741) (lf 747682759421771784) (lf 499741) (lf 499741)) (node (lf 7315726437) (lf 891794095985967124) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887652990688889487364) (lf 3195235) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15771984011) (lf 8855211866882985787432) (lf 15771984011) (lf 15771984011)) (node (lf 14430052551) (lf 1269840) (lf 14430052551) (lf 14430052551)) (node (lf 7315742763) (lf 15838576720) (lf 7315742763) (lf 7315742763))) (node (node (lf 46731190509587) (lf 9371657637358869921808) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 1409068) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1130537660177088582) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 882806687940509752) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900678) (lf 7895990173451506008088) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 116560447045686) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 9002839845076273135624) (lf 2056415) (lf 2056415)) (lf 1157564758318907584))) (node (node (node (lf 11208417415) (lf 3473723) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 9372026939125384740892) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 10403020812) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 891795194960723990) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204107) (lf 3244399) (lf 17043571204107) (lf 17043571204107)) (node (lf 12684992653) (lf 8855256902879259574312) (lf 12684992653) (lf 12684992653)) (node (lf 57730333745223) (lf 2097403) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957302050988) (lf 17181802604) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 117110136283283) (lf 98965710602256) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864341) (lf 100067235512366) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 1130538761970434152) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975260759) (lf 9003074058645175894072) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10330573028832560971784) (lf 1245208) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339638497305) (lf 131954281152576) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101304989) (lf 1062924286098604040) (lf 15101304989) (lf 15101304989)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 1204359) (lf 1204359)) (node (lf 103914386137229) (lf 6715389547731715719196) (lf 103914386137229) (lf 103914386137229)) (node (lf 516147) (lf 131955623329876) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 891789697939456012) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325701) (lf 3293511) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168335525) (lf 8855247890182446678046) (lf 101716168335525) (lf 101716168335525)) (node (lf 175926223011896) (lf 1130512368053829652) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577847527) (lf 17181229094) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 3441021) (lf 10671480967) (lf 10671480967)) (node (lf 131403384938639) (lf 9371954888128416448552) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044945627757707400) (lf 1130537658029604902) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9372026984762366017710) (lf 7305793448880598712356) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830836387863) (lf 123154966773776) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 123156980039726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951430) (lf 108860778528776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372058511608756486326) (lf 129749620555856) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459926) (lf 98966515908636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056347) (lf 131955757547606) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 140747018469390) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3359067) (lf 11476770955) (lf 11476770955)) (node (lf 15637881001) (lf 1294366) (lf 15637881001) (lf 15637881001)) (node (lf 125358554284229) (lf 1130534358420930582) (lf 125358554284229) (lf 125358554284229)) (node (lf 132506789388457) (lf 134153572876356) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79724123619464) (lf 7379382255796850196496) (lf 79724123619464) (lf 79724123619464)) (node (lf 16174817453) (lf 105564659515436) (lf 16174817453) (lf 16174817453)) (node (lf 130856783528078) (lf 138001863344196) (lf 130856783528078) (lf 130856783528078)) (node (lf 17248952557) (lf 7305793449980110340134) (lf 17248952557) (lf 17248952557))) (node (node (lf 100615582834823) (lf 8855193843688383250456) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 139650057355316) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438467608) (lf 7231871349203642138632) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9445881521099734106302))) (node (node (node (lf 4764852231) (lf 3457327) (lf 4764852231) (lf 4764852231)) (node (lf 1026915284316102788) (lf 116558702215196) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12685058221) (lf 1130512367248523272) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 101165136543766) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 3178857) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 7379481348182792060968) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 15570526312) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 2097232) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465157) (lf 92368640737296) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170899) (lf 9371900847131911159852) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 138004279394384) (lf 14430134419) (lf 14430134419)) (node (lf 7852679221) (lf 9076689898154307928120) (lf 7852679221) (lf 7852679221))) (node (node (lf 31337759301653) (lf 98966247473176) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 7896161326730020814902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728667) (lf 8560172030501967134728) (lf 1728667) (lf 1728667)) (lf 3195139))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 92369580261406) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12953575599) (lf 1130512367516958732) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041038983332) (lf 1044917583902081046) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603750411) (lf 3457393) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709974640019669132) (lf 7822284270745919422504) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 1130511269615927332) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574767) (lf 17181868148) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516071190661) (lf 100065222246416) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 8855301942174068244526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 1130538762373087342) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386390070) (lf 107758045757508) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 101715094446217) (lf 116558433779736) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719541) (lf 116561118134336) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 9003074032256896827400) (lf 6510338135) (lf 6510338135)) (lf 3260681)))) (node (node (node (node (lf 872488965) (lf 3391773) (lf 872488965) (lf 872488965)) (node (lf 990895282651873428) (lf 8855211860285916020764) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548467) (lf 1753174) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 1062926485121794060) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187435657) (lf 3293515) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342766217) (lf 100066161770526) (lf 11342766217) (lf 11342766217)) (node (lf 17248559289) (lf 1130534358286712852) (lf 17248559289) (lf 17248559289)) (node (lf 16577781927) (lf 12348751928) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 11745468561) (lf 7822203208151649861676) (lf 11745468561) (lf 11745468561)) (node (lf 181426532737034) (lf 1130512370469748792) (lf 181426532737034) (lf 181426532737034)) (node (lf 62129856913489) (lf 1071946878650351652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836371463) (lf 6641530511643681980440) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857884217955877012) (lf 100067638165556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 129751499767816) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 208914994790460) (lf 140753058463824) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923201055662084) (lf 7822239228152575868956) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4362575917) (lf 1130480481410842632) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 9932767252) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 117658348077086) (lf 3154485291) (lf 3154485291)) (node (lf 125358554259588) (lf 11141341222) (lf 125358554259588) (lf 125358554259588)) (node (lf 1080992019110461608) (lf 13288276038) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12013707411) (lf 83572547584016) (lf 12013707411) (lf 12013707411)) (node (lf 16174620817) (lf 109962706092076) (lf 16174620817) (lf 16174620817)) (node (lf 53331750363153) (lf 1130538759554515012) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913395) (lf 1044926379995037734) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 6641602569237720039448) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 9372026952319524274228) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955020955674) (lf 8707610875103090622472) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 141304358904033))) (node (node (node (lf 79187223900077411688054791) (lf 3359031) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 30239724216359) (lf 139648446742556) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 1130531058946473992) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 127553416003606) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3342697) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532865973856010252) (lf 95668786282536) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1646665) (lf 15973179502) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 16375513176) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980840616371656237074) (lf 7822194185559232315408) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1089971177462849682) (lf 139649520484396) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327403610181) (lf 138004547862616) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706483601589) (lf 1071957873766563896) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48932092846103) (lf 100065759117336) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558581) (lf 131953610063926) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 8560181037701221892104) (lf 1810525) (lf 1810525)) (lf 3293443))) (node (node (node (lf 40133852274697) (lf 3522881) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174565) (lf 92369580261406) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292319) (lf 1130538755796418572) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 108862657576996) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365067) (lf 3277173) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142112669538808283150) (lf 109962437656616) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729259970569) (lf 1044925283906158628) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143666995246) (lf 7305658340891777351716) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108525670533) (lf 105562780467216) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740181) (lf 7822320302841473335342) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 7305541231908302716936) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 140750642348100) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 828746454143238280) (lf 6346391615862070296604) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 131954281152576) (lf 101717107875993) (lf 101717107875993)) (node (lf 6376054815) (lf 101164465455116) (lf 6376054815) (lf 6376054815)) (lf 3195149))))) (node (node (node (node (node (lf 155655) (lf 3408145) (lf 155655) (lf 155655)) (node (lf 1286299) (lf 9371657643955939688476) (lf 1286299) (lf 1286299)) (node (lf 864792845495992488) (lf 1638472) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101321375) (lf 135249326424076) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760605869319544422404) (lf 3260741) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 9371720695450234617886) (lf 57727112241161) (lf 57727112241161)) (node (lf 9371810785588483047582) (lf 137998239465486) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7986798663) (lf 17181212708) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938927759) (lf 3342711) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040452267) (lf 116559507521576) (lf 16040452267) (lf 16040452267)) (node (lf 128106595147973) (lf 1130512369261789222) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203907735727) (lf 1153012775078117412) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230220957885309074) (lf 116557896908816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859493557) (lf 1425454) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254295) (lf 82472499068936) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310192311) (lf 1044943972181082182) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 2483134469) (lf 2483134469)) (node (lf 10551960965571011592206) (lf 95667980976156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564843) (lf 139654083887216) (lf 1564843) (lf 1564843)) (node (lf 140752589668572) (lf 107761669537806) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7379454317793297612932) (lf 3424597) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416524453) (lf 105563719991326) (lf 12416524453) (lf 12416524453)) (node (lf 1459221259681832964) (lf 1130494776001740822) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 13282160193960349040712) (lf 135252279214136) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1224988445433233416) (lf 3539327) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953444497) (lf 9371756731943835041836) (lf 12953444497) (lf 12953444497)) (node (lf 13624729743) (lf 1130534360702631992) (lf 13624729743) (lf 13624729743)) (node (lf 141303419363565) (lf 7231952430489609371686) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84023517546408279848181766) (lf 85772107743256) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772698647) (lf 109963242962996) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 7231862342004387381256) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884563509310) (lf 1099008059235991640) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1105927) (lf 3326247) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 8855301932278463594524) (lf 125906229469349) (lf 125906229469349)) (node (lf 499765) (lf 16845438984) (lf 499765) (lf 499765)) (node (lf 1990891) (lf 17181081620) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3514795) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772000427) (lf 139648580960286) (lf 15772000427) (lf 15772000427)) (node (lf 1468229558448218118) (lf 16845930564) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1925227) (lf 17181491270) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 85771570872336) (lf 1220629) (lf 1220629)) (node (lf 1080969475363537040) (lf 117659287601196) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 5839167571) (lf 1130531063107223622) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 1153051258119880742) (lf 16443662515) (lf 16443662515))) (node (node (lf 7895918115861830975622) (lf 94568200896536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 9371810780636921724982) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 828737104132898824) (lf 1810587) (lf 1810587)) (lf 141304291786944))) (node (node (node (lf 10134610055) (lf 3277113) (lf 10134610055) (lf 10134610055)) (node (lf 10847144912192706764806) (lf 117658213859356) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4228309039) (lf 140754333794312) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 7305739397988488773654) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 3309933) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12684992677) (lf 7084369471799921393704) (lf 12684992677) (lf 12684992677)) (node (lf 48933703852103) (lf 16510050422) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957302051044) (lf 17181769832) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 117108257235091) (lf 95667175669776) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412501) (lf 7379517380278345973806) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319301) (lf 1130533264412213352) (lf 134704470319301) (lf 134704470319301)) (node (lf 1103514964915290292) (lf 1107986671322464312) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330428896601853558792) (lf 109961363914776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 109964048269376) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820701) (lf 1098953083654373384) (lf 6241820701) (lf 6241820701)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 1138821) (lf 1138821)) (node (lf 1286173) (lf 92369446043676) (lf 1286173) (lf 1286173)) (node (lf 864792845361676440) (lf 131954818023496) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2089183) (lf 882782498684698636) (lf 2089183) (lf 2089183))) (node (node (lf 92919001325703) (lf 3211591) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999369) (lf 9371729702649489375262) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047702584) (lf 16845537300) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 127554489745446) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480971) (lf 3375485) (lf 10671480971) (lf 10671480971)) (node (lf 16040583343) (lf 8855392010868080934952) (lf 16040583343) (lf 16040583343)) (node (lf 127556839325892) (lf 1130531060959739942) (lf 127556839325892) (lf 127556839325892)) (node (lf 17114718439) (lf 8707691955289546227748) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 116557896908816) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 9371900848231422787630) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 91268592222216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050111280234678) (lf 8707908146763358076998) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 4630814725) (lf 4630814725)) (node (lf 122606218043535) (lf 7379508363183486566428) (lf 122606218043535) (lf 122606218043535)) (node (lf 1466523) (lf 131955623329876) (lf 1466523) (lf 1466523)) (node (lf 17181712606) (lf 134149948997646) (lf 17181712606) (lf 17181712606))) (node (node (lf 1006739467) (lf 3178841) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160357) (lf 116558836432926) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111478853765) (lf 137998776336406) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960348811304) (lf 13154058308) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9731956877) (lf 6641512492847125954576) (lf 9731956877) (lf 9731956877)) (node (lf 11611218065) (lf 8855256905078282829868) (lf 11611218065) (lf 11611218065)) (node (lf 130856783528134) (lf 1130512371275055172) (lf 130856783528134) (lf 130856783528134)) (node (lf 17248952559) (lf 8707691956389057855526) (lf 17248952559) (lf 17248952559))) (node (node (lf 87421443301511) (lf 6420223625954293252120) (lf 87421443301511) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 117659824472116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972287513) (lf 9002749773083725561864) (lf 48933972287513) (lf 48933972287513)) (lf 141304358953151))) (node (node (node (lf 4764803079) (lf 3457325) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436549) (lf 7822320292945868685340) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559221) (lf 1130494775062216712) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 1098959680724140052) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887652997285959254020) (lf 3228003) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1053937981860438154) (lf 94569274638376) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15503794375) (lf 2056272) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 15972810832) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 6641584550441164013584) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 139649520484396) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 1130538759688732742) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 8560172056890246201400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551422750854) (lf 8855220865286147522584) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 131953610063926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 1153022668803866632) (lf 1826971) (lf 1826971)) (lf 141303352131776))) (node (node (node (lf 13355901063) (lf 3522875) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 139648446742556) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341871) (lf 16845471756) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 8560181045397803286550) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204103) (lf 3285391) (lf 17043571204103) (lf 17043571204103)) (node (lf 15906218125) (lf 100066832859176) (lf 15906218125) (lf 15906218125)) (node (lf 48933166964745) (lf 747687708499165220) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307833233580) (lf 135255903092846) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 86321931657349) (lf 9371756716550672252944) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325524299813) (lf 9371765740242601426990) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 140754334580840) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975162455) (lf 1153055657374416952) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 84122774184073) (lf 139648178307096) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 1572928) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832803997) (lf 8707908112678497615880) (lf 14832803997) (lf 14832803997)) (lf 3490055)))) (node (node (node (node (lf 1204363) (lf 3408153) (lf 1204363) (lf 1204363)) (node (lf 121506572181645) (lf 94568469331996) (lf 121506572181645) (lf 121506572181645)) (node (lf 417835) (lf 1736788) (lf 417835) (lf 417835)) (node (lf 53332690018385) (lf 8560181039900245147660) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 110511187370117) (lf 3342663) (lf 110511187370117) (lf 110511187370117)) (node (lf 92919941079177) (lf 98966650126366) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575609) (lf 137998642053140) (lf 12953575609) (lf 12953575609)) (node (lf 16040911047) (lf 107764488110136) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 3473789) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 131952670539816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 127556839325832) (lf 1130538757541249062) (lf 127556839325832) (lf 127556839325832)) (node (lf 1974385) (lf 882795692824231972) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 131951059927056) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 131953073193006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 9127460872) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089211) (lf 130849266401360) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 13221568645) (lf 13221568645)) (node (lf 999903581552459918) (lf 9371756723147742019612) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224227824150015983770) (lf 9372026971011221946454) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942183) (lf 82473304375316) (lf 942183) (lf 942183))) (node (node (lf 13624254603) (lf 3391835) (lf 13624254603) (lf 13624254603)) (node (lf 15637749897) (lf 139648580960286) (lf 15637749897) (lf 15637749897)) (node (lf 116561655931012) (lf 1130538756467507222) (lf 116561655931012) (lf 116561655931012)) (node (lf 128108474212521) (lf 135253084520516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1543675923) (lf 83572547584016) (lf 1543675923) (lf 1543675923)) (node (lf 16174653585) (lf 7822284272944942678060) (lf 16174653585) (lf 16174653585)) (node (lf 130856783495310) (lf 1044942876092203076) (lf 130856783495310) (lf 130856783495310)) (node (lf 17248952553) (lf 891803991590617126) (lf 17248952553) (lf 17248952553))) (node (node (lf 118207768879239) (lf 92369177608216) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957911) (lf 116560312827956) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 7305658325498614562824) (lf 778333) (lf 778333)) (lf 9445881521099733975230))) (node (node (node (lf 2617434119) (lf 3277107) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682362613892) (lf 117658213859356) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12685058205) (lf 137997836746760) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 108861718052886) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321394720901) (lf 3211625) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532865973856059428) (lf 95668786282536) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15503909063) (lf 16846225512) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 15570108504) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509573) (lf 92368640737296) (lf 46731190509573) (lf 46731190509573)) (node (lf 16308936883) (lf 117659287601196) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 138004547862608) (lf 16309182611) (lf 16309182611)) (node (lf 7852564533) (lf 101160975990840) (lf 7852564533) (lf 7852564533))) (node (node (lf 48929945346069) (lf 98966247473176) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 8707745983091911983112) (lf 2056395) (lf 2056395)) (lf 3219847))) (node (node (node (lf 22541129293831) (lf 3440961) (lf 22541129293831) (lf 22541129293831)) (node (lf 1035927981128999046) (lf 7822176178857304195102) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12953575583) (lf 1130531059214909452) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 9076843001849941131286) (lf 1892455) (lf 1892455))) (node (node (lf 25840603750407) (lf 3482023) (lf 25840603750407) (lf 25840603750407)) (node (lf 1433647) (lf 7896071247040891846696) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 891802896575283236) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 17181884534) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117108257235077) (lf 9371765723749927010320) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025196665124454420) (lf 105564793733166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098995421161226388) (lf 1130538762775740532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798732086116386258998) (lf 1044942872669454404) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 828746454143238280) (lf 117657945423896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974313) (lf 9371900858127027437632) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523620447) (lf 78074720927756) (lf 8523620447) (lf 8523620447)) (lf 3293449)))) (node (node (node (node (lf 1409359877) (lf 3440925) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873420) (lf 94568469331996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548459) (lf 139652339056726) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348696) (lf 1107962482066587660) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261243017) (lf 3342667) (lf 110512261243017) (lf 110512261243017)) (node (lf 15637749927) (lf 9371765731446508404766) (lf 15637749927) (lf 15637749927)) (node (lf 1153027620231151800) (lf 1130537656821645332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 127555697705016) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174669997) (lf 95669054717996) (lf 16174669997) (lf 16174669997)) (node (lf 1925323) (lf 138001057972280) (lf 1925323) (lf 1925323)) (node (lf 62129722695761) (lf 9003056033251550101540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47832447049751) (lf 6715317487938654404632) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 9371765743541136310324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 135249057988616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994659388) (lf 1099008059235991632) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927599102173188) (lf 100066027552796) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4362575901) (lf 1130481580922486792) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 9932832788) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 7181033515) (lf 9371909846634584522782) (lf 7181033515) (lf 7181033515)) (node (lf 1630279) (lf 16845684774) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 127556637229126) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161191059) (lf 9371630615761105649680) (lf 14161191059) (lf 14161191059)) (node (lf 16174817425) (lf 7822320301741961707564) (lf 16174817425) (lf 16174817425)) (node (lf 62127843385361) (lf 138001997496390) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852679219) (lf 140748629082150) (lf 7852679219) (lf 7852679219))) (node (node (lf 100615985488007) (lf 7084324427007554584600) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 139650057355316) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827037) (lf 9002758780282980319240) (lf 1827037) (lf 1827037)) (lf 141304358904001))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9597689991) (lf 9597689991)) (node (lf 56628540203047) (lf 7896161312436369653788) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592311) (lf 1130533257969762312) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 134150485868566) (lf 6778560549) (lf 6778560549))) (node (node (lf 6346382602072256233604) (lf 3178861) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611234469) (lf 9371729708147047514152) (lf 11611234469) (lf 11611234469)) (node (lf 44535120453701) (lf 16846274670) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 16509747288) (lf 7315693613) (lf 7315693613))) (node (node (lf 83418980840614172431630340) (lf 94567664025616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 7379508373079091216430) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 138004682096728) (lf 48933972254741) (lf 48933972254741)) (node (lf 134705544077493) (lf 1098979471933440056) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759285257) (lf 105563317338136) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813353) (lf 9372026953419035902006) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 8707754990291166740488) (lf 6510321749) (lf 6510321749)) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 9371702681051725103134) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325175) (lf 1130494775464869902) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 11006509092) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 3309941) (lf 96216999387275) (lf 96216999387275)) (node (lf 11142328850567594852390) (lf 7896107275837910876200) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57730333810761) (lf 1130537657895387172) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503584176538450182190) (lf 747687704002871332) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 117110136348821) (lf 9371810759746200797200) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025331) (lf 109962840309806) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254355) (lf 630578719991365640) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310421687) (lf 1044942872669519940) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101165338640520) (lf 6641539521041959993372) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288703145) (lf 9372026958916594040896) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523603999) (lf 9395896332) (lf 8523603999) (lf 8523603999)) (lf 3244301))))) (node (node (node (node (node (lf 155659) (lf 3457297) (lf 155659) (lf 155659)) (node (lf 1302683) (lf 6346436651858344083484) (lf 1302683) (lf 1302683)) (node (lf 864792845495992472) (lf 139651399532616) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827031) (lf 17181016076) (lf 1827031) (lf 1827031))) (node (node (lf 79791760605869320014209030) (lf 3293509) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 6715398556030482104350) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 1130531059349127182) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 101166210285606) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671497359) (lf 3449251) (lf 10671497359) (lf 10671497359)) (node (lf 12819226791) (lf 131952670539816) (lf 12819226791) (lf 12819226791)) (node (lf 110514274869385) (lf 137999850012710) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194287) (lf 7231952429390097743908) (lf 16175194287) (lf 16175194287))) (node (node (lf 7822230218758660702340) (lf 131951059927056) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 139649654702126) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003799) (lf 6124994647185017716744) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805189939383) (lf 1107994367903793222) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 4630618117) (lf 4630618117)) (node (lf 10551960982613777399830) (lf 9371729701549977747484) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564827) (lf 2080894) (lf 1564827) (lf 1564827)) (node (lf 15101313244) (lf 9530114062) (lf 15101313244) (lf 15101313244))) (node (node (lf 7379454317793767399558) (lf 3359063) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11342749833) (lf 9371810767442782191646) (lf 11342749833) (lf 11342749833)) (node (lf 11953940565910847266820) (lf 1130504671606538262) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13282160193960349040680) (lf 17181376568) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1225023080250851340) (lf 5756068777307456864272) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16174817455) (lf 100067101294636) (lf 16174817455) (lf 16174817455)) (node (lf 16040681615) (lf 1130537659237564472) (lf 16040681615) (lf 16040681615)) (node (lf 16175194349) (lf 828753596270444582) (lf 16175194349) (lf 16175194349))) (node (node (lf 87421443301523) (lf 7084261376612771282968) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508519) (lf 7896107282434980642868) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 738665111585325064) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884026638398) (lf 9003074085033454960744) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1006706695) (lf 3457321) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 105563585773596) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094009373) (lf 738675560167014408) (lf 4094009373) (lf 4094009373)) (node (lf 133056612319460) (lf 7305658332095684329492) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 24740957888517) (lf 3539297) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745452171) (lf 7084324435803647606824) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504451858438) (lf 13288824902) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449976939) (lf 720976) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944596496403) (lf 86871082516496) (lf 15944596496403) (lf 15944596496403)) (node (lf 1080969475363504272) (lf 123156845821996) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 7718232147) (lf 1130533262130511942) (lf 7718232147) (lf 7718232147)) (node (lf 16577880275) (lf 7305793459875714990136) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900690) (lf 9371720692151699734552) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418983) (lf 7896107283534492270646) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 8560117987306438590472) (lf 1827027) (lf 1827027)) (lf 141304291655872))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912193109417990) (lf 123155772080156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4228309023) (lf 1130481581190922252) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 828744800714293270) (lf 16443613413) (lf 16443613413))) (node (node (lf 774704907479523460) (lf 3162479) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611185293) (lf 7379517376979811090472) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874311) (lf 16846340214) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080994218402152620) (lf 134156257230956) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516339626131) (lf 6715425569931664982032) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 1130534363923857512) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705476960436) (lf 8707908139066776682552) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10330573011789929414664) (lf 117657945423896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953542185) (lf 116561118134336) (lf 35737953542185) (lf 35737953542185)) (node (lf 761885) (lf 140746615816200) (lf 761885) (lf 761885)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606868) (lf 8264898035527627112476) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516157) (lf 139651399532616) (lf 516157) (lf 516157)) (node (lf 1826975) (lf 8560172032700990390284) (lf 1826975) (lf 1826975))) (node (node (lf 110511187370119) (lf 3227975) (lf 110511187370119) (lf 110511187370119)) (node (lf 10920724715757726105608) (lf 7084360459103108497438) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 175926223028284) (lf 1130494775867523092) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257863) (lf 129753513033766) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222795) (lf 3391869) (lf 11745222795) (lf 11745222795)) (node (lf 16040452239) (lf 116559507521576) (lf 16040452239) (lf 16040452239)) (node (lf 110514207752328) (lf 1130533259983028262) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911023) (lf 9002839860469435924516) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238247673875) (lf 9371900831738748370960) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702859460757) (lf 117659421818926) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 101164197019656) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 9076843028238220197958) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 9463472261) (lf 9463472261)) (node (lf 855771350710796430) (lf 7896017197248293535772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056371) (lf 139652204838996) (lf 2056371) (lf 2056371)) (node (lf 17181712604) (lf 135249460641806) (lf 17181712604) (lf 17181712604))) (node (node (lf 5033287691) (lf 3211609) (lf 5033287691) (lf 5033287691)) (node (lf 128104447385737) (lf 117658348077086) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907571875973) (lf 1130531059885998102) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282160193960214593576) (lf 127556503011396) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9731956873) (lf 6715299469142098378768) (lf 9731956873) (lf 9731956873)) (node (lf 16174653609) (lf 100067101294636) (lf 16174653609) (lf 16174653609)) (node (lf 122059348295822) (lf 138001863278660) (lf 122059348295822) (lf 122059348295822)) (node (lf 141303419347177) (lf 9002839861568947552294) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615985504407) (lf 7379454317788934766616) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 131953475846196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287234073) (lf 1153011673687425032) (lf 53332287234073) (lf 53332287234073)) (lf 141304358887615))) (node (node (node (lf 1543626759) (lf 3359023) (lf 1543626759) (lf 1543626759)) (node (lf 810742502202318980) (lf 8855337961075482624028) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12953559213) (lf 1130504670667014152) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 140747421122580) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720907) (lf 3260771) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 6641611585233067819048) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 1269848) (lf 13490512007) (lf 13490512007)) (node (lf 16040943819) (lf 16375513168) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 6715371526736136437776) (lf 46731190542357) (lf 46731190542357)) (node (lf 11289920813158069854226) (lf 7896161321232462676012) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14295916691) (lf 10402594896) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 8707746009480191049784) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 95667712540696) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 1490998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 882780299124572168) (lf 1728715) (lf 1728715)) (lf 3162371))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 819750800968704134) (lf 6420223629252828135454) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8523341855) (lf 1130494775330652172) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 82469278318614) (lf 16443547813) (lf 16443547813))) (node (node (lf 25839664226311) (lf 3342703) (lf 25839664226311) (lf 25839664226311)) (node (lf 103915460010125) (lf 7379562412976084877352) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259986953) (lf 1130494776941264932) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957302001836) (lf 17181818990) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 99516339658901) (lf 100065222246416) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 105564793733166) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 1130534364192292972) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975162423) (lf 8707755023276515573828) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 101715094462613) (lf 8265096191712208519192) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511025036863824265240) (lf 139650862661696) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123160135106716) (lf 9003056017858387312648) (lf 123160135106716) (lf 123160135106716)) (lf 3178761)))) (node (node (node (node (lf 80273610948740) (lf 3424537) (lf 80273610948740) (lf 80273610948740)) (node (lf 846763051944411276) (lf 7822194192156302082076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11584834534455200006170) (lf 139652204838996) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332555800657) (lf 76971720179724) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 110512261111941) (lf 3162443) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402149) (lf 9371756724247253647390) (lf 128104447402149) (lf 128104447402149)) (node (lf 17248559295) (lf 137998642118676) (lf 17248559295) (lf 17248559295)) (node (lf 16040911015) (lf 108863999754296) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745353871) (lf 3506557) (lf 11745353871) (lf 11745353871)) (node (lf 11745468585) (lf 139649252048936) (lf 11745468585) (lf 11745468585)) (node (lf 127556839309448) (lf 140754334040102) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129856946281) (lf 891802892078989348) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238650327059) (lf 139647641436176) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759956) (lf 139649654702126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 9127526408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056435) (lf 134148203937872) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 7379517370382741323804) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 139652339056726) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 101165002326036) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3490139) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160329) (lf 8855392005370522796062) (lf 128105521160329) (lf 128105521160329)) (node (lf 125357748953220) (lf 11007123492) (lf 125357748953220) (lf 125357748953220)) (node (lf 132506789159081) (lf 17181474884) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3422724115) (lf 7822104113566684741648) (lf 3422724115) (lf 3422724115)) (node (lf 12953395345) (lf 105564659515436) (lf 12953395345) (lf 12953395345)) (node (lf 1071978770662473870) (lf 1130531062973005892) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1153054011731837160) (lf 8560181054193896308774) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782161559) (lf 9371702677753190219800) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669491) (lf 117659824472116) (lf 135802102669491) (lf 135802102669491)) (node (lf 778323) (lf 747672310840082440) (lf 778323) (lf 778323)) (lf 9445881521099197104318))) (node (node (node (lf 4764917767) (lf 3375413) (lf 4764917767) (lf 4764917767)) (node (lf 1026919682631049348) (lf 131951865233436) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12684992669) (lf 137997836812296) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 10066984982) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3260777) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 7822203205952626606120) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430036103) (lf 15838961772) (lf 14430036103) (lf 14430036103)) (node (lf 7584194667) (lf 15838576728) (lf 7584194667) (lf 7584194667))) (node (node (lf 46732801187861) (lf 6715389541134645952528) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 123156845821996) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771796639890) (lf 127553751547992) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7852433461) (lf 1044936275599687736) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301641) (lf 7084369463003828371480) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 8855401025763917086774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 891787498379329544) (lf 1663131) (lf 1663131)) (lf 3227907))) (node (node (node (lf 40133315338247) (lf 3473729) (lf 40133315338247) (lf 40133315338247)) (node (lf 1035927981531652230) (lf 8264898036627138740254) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 17114341567) (lf 1130533258238197772) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 91270471270436) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961376916589078724614) (lf 3195253) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 61027123585063) (lf 8265006128515753967656) (lf 61027123585063) (lf 61027123585063)) (node (lf 57730333745221) (lf 1130512369127571492) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438291503) (lf 6789149506826970382372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136316053) (lf 7896071233846752313360) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593222676) (lf 9371810776238875213870) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 140754334695542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798700558169410289718) (lf 1062957271447371844) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84122707067016) (lf 131951596797976) (lf 84122707067016) (lf 84122707067016)) (node (lf 101717107974297) (lf 117660629778496) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338079) (lf 90169349013516) (lf 6510338079) (lf 6510338079)) (lf 3326217)))) (node (node (node (node (lf 2483101701) (lf 3490077) (lf 2483101701) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 9371720694350722990108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 131956428636256) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348688) (lf 140746884251660) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 6198790635083801870468) (lf 3178833) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 105563719991326) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613893) (lf 1130538756333289492) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 129754720993336) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898509) (lf 3408255) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953444521) (lf 7084360466799689891884) (lf 12953444521) (lf 12953444521)) (node (lf 1663115) (lf 138001058037816) (lf 1663115) (lf 1663115)) (node (lf 1657386792662171752) (lf 1153049058962374692) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 84022336846697872777953286) (lf 7084252369413516525592) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 105565196386356) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 17180983304) (lf 53332287348821) (lf 53332287348821)) (node (lf 208914457788476) (lf 1062977062656868440) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927599370608644) (lf 9371765730346996776988) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 532541) (lf 1130484879457419272) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 127553281785876) (lf 1990885) (lf 1990885))) (node (node (lf 15944059559947) (lf 3408225) (lf 15944059559947) (lf 15944059559947)) (node (lf 10994736874783114616842) (lf 123155906297886) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 56630687883271) (lf 12349300792) (lf 56630687883271) (lf 56630687883271)) (node (lf 1049465172316979368) (lf 129755660517446) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 6641530507245635469328) (lf 12013723795) (lf 12013723795)) (node (lf 864786797510852752) (lf 7896107278036934131756) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 62128917192721) (lf 108862053744710) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 1044926379995103270) (lf 7718199347) (lf 7718199347))) (node (node (lf 118208171532423) (lf 94568200896536) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 105565330604086) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 1153012773199069192) (lf 1810643) (lf 1810643)) (lf 141304358772929))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 56628003266567) (lf 116558702215196) (lf 56628003266567) (lf 56628003266567)) (node (lf 4362592303) (lf 1130534357481406472) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 135249997512726) (lf 15906709733) (lf 15906709733))) (node (node (lf 702640716170477700) (lf 3195245) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11611234445) (lf 8855247895680004816936) (lf 11611234445) (lf 11611234445)) (node (lf 48933166964805) (lf 16375832692) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429734148749317144620) (lf 2097240) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83418980840616371656237060) (lf 7084333429808762830864) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638579237) (lf 98967723868206) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 138005084799064) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706416615636) (lf 140749837041720) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 48929945329673) (lf 105563317338136) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 139650191573046) (lf 31339772813337) (lf 31339772813337)) (node (lf 794717) (lf 74772696924168) (lf 794717) (lf 794717)) (lf 3326211))) (node (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 94568603549726) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819226783) (lf 1130504671069667342) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 11006574628) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956875) (lf 3162487) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594852366) (lf 8265042157312772997160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933703852041) (lf 1130538757407031332) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194347) (lf 8560036937906308562980) (lf 16175194347) (lf 16175194347))) (node (node (lf 117110136283269) (lf 109960827043856) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 116559910174766) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587159) (lf 630578720528236552) (lf 48934106587159) (lf 48934106587159)) (node (lf 135805995245751) (lf 1062957271447437380) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101165338624136) (lf 6715326497336932417564) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115288703129) (lf 139650862661696) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321431) (lf 9395961868) (lf 15101321431) (lf 15101321431)) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p34724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112458f50fd805e027c00880e0a1f7072c71b81df1d35072e0ee81e31c79071e0e58013038d43e687c90fb1d020a1c74e50fb85160a3473c50f99b32363c1448d8aa1ef19e4326873b0d4a234c3b9c90911fe1dca87acef31d0a0dbc72250f38072093a878c4610bee418a877c9d507da2e82876d0ed1c7a3a6c0e98e58a1db43b471b81db1c6943b60f081d51ca543ae09c81808ecf1d5c52f47638bd2189a377c7670c7e1d8a375c6ef0c7a1baa874c915109b23d442650e78a6a14b405c8118a1cb19ec35550e38ce2095a2b3c5670bb1438605880dca1bf1d043b050dd8e8219b43b050db821a005a86cc67104ae05f425d50d788f20f3286ac1390389434e31d90d18c7a1c4a867c5cb0a5d433643788da8dcf19a437350cb8cfa016435587d18fa2234a864c02505a608ea863c0b10231431630385d8a18702c407050c18f2a1f1a85ac4350f231d241ad478d8f1a190c3c85081869a105c840890c8283081c0a085d882d305a485a50bf8d3609da85dc5bd217542f6300862721771704296462f8bd212ea316c62f0b7a18b2436c41710fa21b285cc3b11242217e483885ea16f1a4c3d5878aa16b17b4248423588fe08d2859c78b0f120f2c2ca421d840a0872858c6050c4d42be05880dea15b15343a648f7921623da855c2c3002d42a63d58712a11b013484650a7874e0992852c7ef0fa31f4444584c4a1471a2426250a180b2131a47dc8ed11f5427e1a88434a13b0e6c206509b8d2e191a84cc265212f3f543f750958c0214ba849c05d20e120c6418909192161fc2847cfd511a5423626280832117222c48487ee914b241c4525089806a12e2843c6470f2e1d1c2ec50858c261f32841c68b0d75420648e8866a0ff404411f490f88be122a3f1c90f0fc622fc30e507d9212222a494c939125e067449447438f2e1d0a83dc64f09e6129283cc6010c4d1d0e3a185d8a0ef0d9c3288029047941d632784f70d5541ce1f7883b12122182838c2c1016e0462837c1390305039e30884830f6d038e071800d01cd3f6623d8fd8a0c7418c30e506d8f2a18243c287b4a0d7080c2338191044d41a622f904ca0cf10fc2ef85f320cb187c831c48f104f230c46288788467081c119458d88ee1eda155c58d0fca209a0c5c2010c3a157c1074185830a003c0c540a9806619bc1c482ab04a9029e054800b014d418602f80a68fab00fc25a47d380121f543e9505f8c3e41763d3905b923622f240bc907102d40a624087b8a013198c2594e57877e0a8413a4075809a048c03a8eb880ef194411d40758246012472b8123009a011c03a8e2720523b3203ac12300ea01dc0258047008a00047138e8906121a7482a902304e63b241df82910cee3a6473e865120121aac75588d50faa20c411e835d06ce0da471d8ecf0ada19b43b350598aca15a42ec50578d2209d282ac691053a09ca829c6610d7541461ac8434a09f0d441e7504d887e123a431d03d10c5412e48488d2a0933ecc52c47b98f2a1ee2432c8ed10c9411e0208016a08b19a425948fda0861aaa473c90911cd1f763ee88fca08740f446a50418ce2010425b503f9176221a457c8af207b242c418503b8e821e3a455c13b086920e601e8391030d1f863f088388177082c05d482d860e0c0421a48239156208a3f5c82d0c3e1fac4635039802a0732817d02f104540de3ca82770d2e1a6c3dc50358d3609d2819c139038540c622b821aa05f247445e502d82f605a400b502b82ca05d400b421b8bda086a814c52b1d71409e80a861e846b183c1038117046940963ca860d0e221eda811c69d04ed40863de8c228ffb24043fe50098cee4022809c2052025203e476880e91c32404470501f8e821d7a80ec90b1101406e34e8274a03323844808882914f24744535017903622fa80acfcb117d22ae48e890c9153231445547e58fca22a2809c4510439404644388bb106d403e440890b115d403642c89071039402e0d881fc8f671e543d950098002193c25286ab200f220448588d49f8318e47e088dc8dcf1b34373500590b2241c48950038d1a1ae2361c63b0f151b06360863b0d85400640f891691e71a4c3c547e78fce23ca7f9c4471fe53ffe48d890c9ffb0f5c21583149fc311747f04ffb90e6206e488881a90133fac24547e98fd220220a0c14104653fe62a2858c9fef05143a785729feb1b6c16c4ff38bce1b6c3cf4ff186a23fbe160845308693fb610085e7041d3fae7e588729fd311547f3c16f09213f9610e821908aa061a7f1c45f08ba2d927f0c34d07613f7e1fd81fc9fbb179c3ce4fdb82ee07fa7ecc207035e08ca7ebc66d09713f56484883a9fa724947e8c48b10f71fac43d48c98fa2232431c408d87f602340d981fc90a723d4429484f923a213a7e7c139002d3f36103823491e3152c2b947218e421e7c4788fcb9222243a7e4c20308c2123c1148fc790e23f1648e88229f87248c415c8c51055246e48e891a9f8324244644fbf891e3ef648d891d10e13eee22f8fb9887a080424780c510f2084440fc7e9103d3ede10080c50422049c7dac81b122220127d9cb4b018a262210dc20502e2086a249c6450c82081c11981b1035e1e3a248c2050435103e249840f09213ec610085e1087a083a7d7c2030bee11841134623813a07fa310c6230b6a18827d6c3e308ba12427d5c51d0a59) (ReplayFast.packedGroup 6 0x46ca45cc68b11bd22de32f916e916b01648af48ad80b222b2107c201041d088e10182228453080c114421184020842459c3db1fc1089e1018226844b080c112487d89ee473a410c87d1041202e43e880a90d72314435405b918a016a437c8c511851f7e43787de8fef21bc3fb47ed91761fb23edc8bb0fb522c645d88b0912722ec44947ff91761ffa423c8f5108d201e47a880690b3241c42c4869922221a23ecc9110fb1225e48e889690b7247442d434f91da0d3a451c8ed120521564808854913b240445147fb92161fea424c90910911f3e48487ce8c73234431c489b919e18e244cc8cd0c7116ee45c85ba912f22cc2dd486b916e16ea434c8b50b75146e44e851a90ab226428d4849912e146a3f6c89b0a35105e43584168fb321a420b434f90aa0d3a15fc849057d016e3f6805a80131f6400447d78fae00223e7c7cf00111f6e3ed80088fbf1f7c0045189840a46228bac05322e948262f590b0a2a701648a9517189da45c2856c7972159432632b90c8a2031e5488050a380b2428a83bc28920ed16363ca858c828708240a1474d8f2e1d323d8c7950f611ed63ca87b48f6f1e543db4217840a085a10cc2050431087e102821e8da71e643694231840e08c211bc207046d08be103822e9fbb112c7ee503580d640d28d7c60d235d46a634c91a89caf01ac72b517780ce45da836c47d20d9039e3ca80e6a04701bc81151dd8cfa4772903c42b084a0f3a830c29b025e4182902c1a7002d480e14d812f0145480615891ff8262027a8fec0fb002d477627b91dca36f0a7c8db51fb8cfa476413251f980c20a6c1848272a3ef147c2ec51f58b8214ca8f9c03523e319b425b51ef856204bc04f51ed8e2e1a928e7c02b239d47ae33c91d9224d47a62de904b8b8214ba41dc67b1076412c87251e78cd20e0a8f2c3471fde0d227f8c4791fe1471e1ae8186908b21bc422488b8506471a41dc83b11160994263839f0af607228c8c5bf2321478e1d98434a3c3046419f90c7068e02dc8efc73305e5423e84786a88fa319ec3e851dd805641d480391cea3b70a0c04491d9a11e1aaa81ac3cb206944e689c86a8a3af173c2ce51d58782474e34d8270a3a309d413983b31059473e327912aa39b0a648db51b180961aac8d891bca3973fec244456ba2821e222b3c56b0acd472632686aaa38f19f48c051c585320efc20550a58cf642928e1c11d0105470603583cb217d46fe33d84c4a37b00740ef8084a377043c00b51b98b06131a8dbc3bf203546d605a85d8a3671934872515d8d364572866c7f7219a1aa28d8d0cd0fed46be3889028a35b1de404241a3826a07540d151a583e646928d5c5290bb146a6036859109b1232e37d863911d2242c46548df856a237a37ec68305f21b1c13288ef0df9417e2fa905e91bf1cac35e45359216237a298c5310b9214d28d3c6590ac21d62839c281074e41cc044480192122002475c90111d5469601880a491df211443788eea34702ac07c51a18f76467e301862a90cf24744338416a2671a3c899519d8c821aea8cdc2eb026546668c59174a32f464c040518f8b06463a8cac6310989464e3fb886f112a130a8c7c2810d12463c456c3a522a516c64458909115a16c28a6c059229a454a2bcc1ed014915d62ba85bf0af145fe02c917ea32316f42c9514da29a21128c7d143098d4636262918b81f2200c44751898bda08628c3c661230b1a3435d51638b9e17242c948819102242c02c9162a2cf142c8b351838056157409a84a7034621fc408c909102146061d28264870700ec25b437b87060dec21a517f8d0a450c044514fa29e02121dec6c70dbd0ede1db83bd05d545f63a4878aa2f7198c35d51798af61e328bbc30920a9457e1d5912522a6450e8a18892a267198c8af4813902623b489951758d0213128b9c0b7059945c60268684a2df0a748b6c7310d7545ae28286bc910f242c46586388fbb1f7444348ff921223fa8b4c68f0a0a459e33186bea2cb1b1c37c5163911a428a8b0d14f0101429e02580898d0e429a043c087000202228afc5050d7145761e08274a2b700842535159a26e1b92848c81b10491de684888808eeb1de431a8774a2af008489a51558e6a1aea8a9c68904c9395e3488e56a133075c1d29099010d4546449914304c5453e3fb914d90de225485146858d0a1604263514b861641528a4c4830c2208ca8a3c8d90d55236e46d8844a21f19f41d2910f211e44f2175c2eb05be10d28a2d01d1119450e45d8842a16f1a4c3d590b722831914389513f85da038289ec64b0d5544ee3559139a0fa234a89bc6450ebd44d632c855b094d44ce44884c28b37141c84445998b32171c2cd51318a96165a897c741225b19b4323512b8aba129a894c0490346000c04251278756443a46dc86f11b61a9a892c6850b12131a891d0e5009a2364890c0850feb22ec3fa511f8d320f5603184d887a70f4c21183d4a23b00bc09590c2a237198435f51198ebe0d543775117874e0a0c132908f0d5920fe41f88039202200a88ac00f0016070a889c643061244460338272a21f19f402a8264873b23b44094399873a106c1cc510d840617d423787a51f86089a885c6070996164a884c5e90bfe189a80dc06f2035441e0d8860b0b2d44160b885ed0ae5440e300862aa203183438187b0a04b120481250ff887e)) (q (ReplayFast.packedGroup 6 0x4cee3378250a673036410e48159036205299bc6670ec219143724e63807a093a6dac18d0ed20f426c4c47107f21272414c8071051361e7318d8900b2015c6c34d899cc636d402a8d889cc70124025804d1cc54cd602584ed0d12021484584c6a66707b486a53318cca4cbe0198252a65b488c28481b70149488e2849222a2d7198c8b5532ba5da0da4431532983ba4b2c4188086a02300b497690112269105e01b8189040a08542ec43a38746105a993c0651f9d4a3e3448262827704ec1ad431380ce0c4a429c651003e1fc43f7903d1faa01dc11e928f08820aec4294075810a01d404348538cfa012c9478265069a119420bc2ff10a6105a992c02103c646b68d69134a48f158492353238236423288bc067222d4c863329264a63f19f4355531d8cfa41d298dc0372366062298cc86710960b6298bc67d0a061aaa7fac01d09f244aa408c03904a5067e3f788111faa1fc41d2813504c23fd40cf52fd8ce24bf298ac83104794bce01e92f2a38f19748e353138c163f32988c00b04a94c3e43283eea61b19c402092aca1d700f41c6824f08ae43aa985c03d0cde0e4412a5309807612d2983c671008212ea982c2cd08691b4636882cca607008404253018e2a18c28e1c01b008e470a97fc2a50712095297ec04109714bee00d86770246433638d90cd0105451e3fa9146a5f30be494750d983c6021a06ed0d901b94bde0e88084898b19dc26252f580824aba7ebc03f1fad4abe14b92aea5b3198c96c51ab8a4a46aa979c2ad0cca4bc61c38254a5db0da497652ef8cc21ae296fc6830036047496f52ed8cb608f2975c65d09494ba634786bca5cf0d441e8486390c60fba972d2510fdd2b9e1e983a515cd4b8e0378910a5c31a0c025812125bf0be4041909704c54b7603592ae87770eec20552db85ca244431d825504a60de416e882d086a0ee413742e585ca0e0412752d98a0a12da96bc69d04e54b5616e8434a5a7011c8ba908b01010bbe1c082eea5a3018405252cf8f9e1fe406552cd894a401c35452cb80560d9c11e518180aa4602964c66f04a94ae601684e1257208f294cd29911a94b1e1a8847907a14b162de8596a5871994284868f0d7d4b060d58142a57f017c0f880a4a57b0abc0198061255d4aee3328252a57340f446a90e4a18b152c86252b78b8e189a95ac02d0cba44ac1b392b391121f8411e5253a4a61aa2177c2ef049d48d63459234a563197411d9011094d4abe3488665255b09d413982551fe2094a955c67104a94aa63388252a54f48a429852a585ce094a951c1d5254346542c185b0a53f017c0f8809ea53b19f447ed0770ca223f294dc0610536027a94cd03d04794a5e3078232a52b00d428580a2a52700b432886a911aa40f411d82cf22394a4633e924ca38f00b4253823d0ab2471a947c67d050a098a946c7d910ba0ec2945c04b050a46f2944c69d021209ca4c9c9911326167c4c6431386261a5c13b5287827247f486a51178626445a942c01703720462909d213249146e62aa87490285067e09a81d3033d465602b91b8913f009c44f48a18c3a21a445f489f8a86228444f901d20fa4652941c35107254a0634d8272a4ff169c4c8527d8b8e173c299527ba00e18c293cc143002d49de2e685d70a5d49d68a29174a4e715b425d5271897a14c2937c6410dc902ce36880b3059949b60d48016a4d7401c352526993ee169c619509988ea4262933c5e920f11c8e345865f0e461aea357c6af0a8549963959082a4c7223480e9200a4c3197c35d52018056480292fc47d0869497624d872d068d496e40d8fb0a4b3193435252578c961c7435243b5876a0722445c055111547fe01791fea3d7193c8f552558bd215c289cd2530c611316262871b2271494e4699251a0fa428a89dc67b098a193c89d524f8c223f32926c64f0d55492e325871d0d514926013907aa48f1964253522fa45e03e2922c68d0d7d490e030829b014549062288490a47f11d4117523d88f608ba91dc533247302d406f523786a6050a91ac7290d710a8e1518061014548ce1ab8142a46303dc917c8030fad48b6013867b20f64514263522b8b92189a914c29b00c2448a357c89d11051ab625b84b50cda15ca318c6af0c621ab2913c60504613f5e2b68fd6a42f00d40319216a44b1cd4360522380c6412a910c035243f198c25b4cf78c2208da45cc8b90a6133d667a8cf70bb148761ce80089ffb11e47fe521b95360f7454a52198c1e08c290bc4d90c7612da90ad01d094546568ca84a4a427401c90652119f8a089a907c51f0a65483632786a8a4171a5426c5203a286454a1c7c38f0add48062ae84a2a2a3454485151f38cd212da8f7c53f1305476e2e385cf0a5d474628f8016a39f1cb41a051b3819e005a8c7c6051f99460e2f58455043920fe07c883f04c545be39486c0a2bf41e430091f4a2470c2c88bc69704e5440e2f49102a21f183c2418fcca167203c00450998c1e3f32839c69d09b1412e34784d89feb03cc3e94fe5a0f218048254fe183aa460a0c5c5e103153ede34d90b2923b141c8f949118532474237ec0510df9242e33e9116921313bc891490785024262481c2051fc924062238fb691eb19f48ed456b8d2615aa476c04b20e5237e02c918e91a30a0c88748cf88923fd2466c067240523160179200918701748f748bb89d6) (q (ReplayFast.packedGroup 6 0x423c1315121874a47ea84ec0650399409e15991849a5701646954d35a48e0dbc959423b805a197411d493f927e077489088369a571a248a84d0b8cba4ca249fc65d2595249e493892d029e24fa493c15702a2249a67dc64f094933b6813879e85e300e41784cdf807a4e4a62cc0412725312e2c981cc8dd3197c398919d0dd1311e6258c4718b1331e01b81328fbb1f748d34c4b9896342c13e8cfa98970a141458cec988f312c13f8c46997f06dc0fc4ca18e621a4469a46bd83da027a178c66b05e2094a2e6c6bd0b9a32ec45bc691116d17362e68cbf04f209ec66f49ef8d1a459a35ec5cd04f232fc669828919bd173613c85cd0ba61af40e781f303e227bc84e915d2826165c922940f20e634ac6508cc7199e322c6618ce500ae501aa07c20904164cde04a8016a48b17340f885d322ba165c2eb9223281d427635e81f104f217342e99337213a197c284924524454cdea08909c93df09e402e806100c627bc84ec2792866337e66f8cb693df17342eb87230a6d1af613c8cdf0d7a08241038ca100be07140e183c3077e32dca19873113dd337e019939293df1b042e685d30a12164a35ec279286a006401a8033005e00c44f7863d0c82427416786e118d632dc661865d1996337c11f8837207e4bac92484db0d7a334a66fcc8b06ba0dbc99b8cdea5d304bc29949ef93de4276a0d86ea8dd31cc432f86e893e31cc432f92e893df50d4018803504f217342e2943713e20ccc24d862b13dd27c60188033213927be6458cc30b8a174c2b88ccf0aba0754665893713e214fc4f7509da8364272a1bc331066a50d4018803304f2427620f842d0dca199c84e5435a7ce018c4619276a86732ec13f8cd2a7270ba49c954318ef246f297fc66f25fd50be43f82f51faa098aa16c5d70b9a082c1038119061e14b2a15c0e90a5d50a613e8082a847508c4a954278d061c6c279827f2425509697f8255070e15ca41fc2f90d0620faa11cac9018a2832a10c5fd0451507e32582850d51507635290072491506e3998ce8a83310f42f090f0a82f179c225879ea82b3f1c24652d780de4b5a859c8730911355e280865105164bea6a1c84d10ed34fe859815c9a6b197c35e48df89da237a698c1d90b064cd2695cd2b1a86138427b8d3e9a5734ac69a84eb1a61350e6a184df1aad504e104820b006a005aa08c2790bae1734a07c7230a59503634886baa81740743e9814b094549169228596a8130d7437754058d225012a03c55d27c9501615086baa807197c37486410d714ee601e93b8a31b014c8c65401809a131a84dc6cd21354ffe33c86aaa7f7013414393faa7fb0a049fdc1e301094fe632086eca7e71c5c35353f1a7e6432283fc49f09b64fc483f84a4a7ef1abc25253f589f612929f9c8370fea01d29f8c205142a17142e981570ae22d0a9f7c5df27db17dc20853eb8d2209ca9f4c46109194f9e104820b002d4f962c085b10d094c3634e806f26194f8e2d48982a6e3177c9b8487590be21d2367c7990d9e17629f0c5e126954f7e0dd81bf002d4f762a58570a7730e449dc53db88f6182c0e08232a7b317849e153d788f606bc11753d58c1606c411853d38c1606c411953d188f606f411753cf8bc24f0c80b861ca79b17849e190170c3d4f2e31081271017202c46344d18d621344286441184520b6e817861c85af0b6c20882d6a793246c7e2846f273208a437880e90a6d475e30391d70a6d4f1e2a586070996442c2ca93c58ed2063488653c3888e031410853c18bea17dc55353bf8206135c29853bda2320e4a9ddc16f07314e262de85c127110b6621d82d886ef40141bb53b98cde095a1bac41506e94ede0b89188a72b11549ca53b584d20f4a9d9c7bb275f1c149d7539b8f0a4e6a5e4cba907b62f229d8c1710ae14ebe24087b6a75b17ac7f453ab9f7a1e929d4c0e922bd1f063e0862c86e71d5c1b953a78aa6050a9d2c03101454e8e22683ff09394e86033826ea73f46a483983ce8ac7158c489539d8de64e629cdc1b707a14e6623785fd0f4d4e5e28f80baa72b05bc10b53938cd6094a38fc5e70db61c7c3cf535b828a4d6a8a0c64322814e462f59078a6330aec98c519f8bd61efc8cf484b90ce212c16a458d8c1a16329c7c06b04dd4cfe12d82fa8fcf17a499f471f8576243448a884f109a1f9c17e82d504fe1c7a9c6d1a90a610b6615d82d8a6931d5c9a4538b8916104c1b953898e0e042429948a5813210040ff4563914a158a9bdc51f26f509b613690d6a70f1b8c3708646a70b118c3d25383888a1d5c3ce533988ae036410b816102da4ce42e0808b002e42ac09780baa6fb035c9be538184820e4a9bfc6f30f4d4df60688016a6f703fc05d53798c5a189c30187c4a6ef19a425c537590121e729b9c769031a0f4a135c26b07994dc6245936f9fd61e7a9b6c7bb0c594d2622293490f394dae13890230e1a14c29b4c69704e14d9622b9364a6cf153c0a153658bd64ce29b1c66b04a94d860b78396a6bf152c2ca535d89aa191a9adc74f072d4d6612d83aea6af036410b535582ee0e5a9a9c91710de18629a8c6051fb14cf623f933ca69f11bc3d28fc304514d363b88c32a69705341075349a00a0dca9a3c17d09214d163b887a4a687171c2b75341869a219a99fc5ff0c514cf6082918e902b17a431441e5902a0792454c8a91245) (ReplayFast.packedGroup 6 0x4e62135c1bd04d5558e2af879ca913522448c556188fe3fbaa4bc5ed292d557e303847d0f0a5512aacd3692ab155768ed8594aab7474c811826f00d61662aacd023274214c2aabcdaf04fe37c2a66cfed1fba0514a665555837e08c2aa9c32f08155546aa681c8aa9f1844241924eaa9b0d4c09c8392aa9710fc3ce55498f0a1ee2aa3c47b0c2208cc1e195458e061ee2aa1d0c119d5550621183532a7f436c7e6553d8f963a9aa9dc1b103f154e63039072aa6f0fdc65f54cb834e436a155c545033a0aaa164c2c929a9350ea65859485b3350c16c55358996143aa99c5fb1f9154c61218392aa5f1c0ca85552d82e60e4aa95c60d0e064f92a94c03b0ae1549e02e806503ed5496265853082bf06d4269859882b714c480d83148007057c001815aaa475174a90cfc3044d36d6a2e8db5044d547e0bb83532a1951460d89450a9af1c44a6b551d8bb63fa2a8dc799058a10d2a59c5fd29651fa63f48128aa33514c7e85205835a4812a8bc05d0145545636d82bb05a9544e0b18173002d5446a758fecaa1f058c0b990daaa1b069c9b350db8226436a17dc85b109e096c1f082faaa1718343db550983fe07e402f80a2923b24742b851058a964412a83c46b045146ee08a91ba8223179c2259359041d042e088810aa373091c0b983988a9f11541a9816702860e5c8dc854f0ebd5236078846b29195386a0981af29c209ca9b5d3a126d5541671193a11d0d540e12d8e86a6b340047ee42fba6b2105417d5501a18e002c86154ff9f5614c408682cca9fb036c00b54fb88a61b8c12482f2a9f301ac13954f78c223f62a7ac20b0bae14b429984cf023153ce3af8396a033406436f54f182ce05e400b54efa98e14b2a76cfc7044553ae7fd848ea9d306bca2854e79f8e123aa72c399255215d2a71cfc7045153860338cf6a49f40dc033924ea9bf10ac20e83948217042c00b54dd82c6005aa6dc3550e991f763ee9246a9b30e541cb803d04a52d1e36d8b46a9af1204a4d82c1022e514418b90350629535628e86d2a9a70d4c00b54d18892179ca3f90010f3d533e33b9212a99b1d3c1cd54938f06524a3f4c7e910f1532e2e7852ca9931a643c754c78f2a40a42ec86990e8e163c3c754c59d9239f413f8e88a98700ec28b54bb892252ec10e54c180724aeaa5fc3c30f7152f60338274a97700dc07054b9843a124401b90c2a96f3fec20754b586aa10d2a59c0f1045152c6255875d0ce552be31f863b0f1d52b61aa839aa95751dc1cd483391c220caa54c435058a191aa53d41520d54b56229837925a9529600a81c8a9471d1c32354a180ba33daa4fc06104dd52761bc8434a937184424187b8a9331d6447d889aa92f05f410f549586f20bcaa49c77d0c8d51862f69460a9231174404548f878608caa46c5fb0451522e2308228a91321ec247548788f610d2952c0392549521622a9346a9070674a40c5fb044d51fe2f393c2a8fb4aa412980330a2d51ee7f985e720024f0aa3cc3ed081d51de21582f2a8eb1d44443547385e60b041a346ff8dfe1c04323544388aa124297dc6070a65067e02a819ea5b7140497d489f89ba227a149c29325b5037602080dca83f1804a2152cb89c24b2a8a1c6892285459e27391669a6b196c69a483f80a220fa9fec67d283d4dc621f9370a7f7012c9fe53f189da4fea971c02527e14b7634e92e2a333014c8cc44c589ce131295cc65d25710a5e14b92dca42713cc90952df80a24b7a916c4e7245944ee270913a920f012c48354718cda12ca9bfc46d26fd3fe62f98ff8a3db19dc8f6546f8c9a4ffa9cdc47d273551b62a593b0a69f17f49a7536188aa4d829a5c443269501d600d8074a63b0a0c98e528b8a064a2a944c06f25114be602592f8a5d7009497552b1805a4ac2895c02b22550ed609f83b4a27f00ec89f545d8bfa51729a2c4692689503e225940ea8d700b49754ca1853a3282947c059251d4e0e2f19382a2d71a3c8b5515789f2455a923c02b248d4cce02f9332a68f17b49a342ef80720bba172c2a505c9449602b9124a8d3114410d54518c1e5142939c66d24e54aa602092a8a6630abc99852218a164882839c06f20e5438e02090e2a8cf1544323546388de3f1448d9462a8cb11d49e954638bfa51741138769031a165a314c6050c515186248821d016240b20bdc17b043d517e43d9068a8bb11bc3d2535b8896179c40d8fcb041e4d6c7ee545b8bc6053c225820ea8b309a486b53458bf24d12a2bc43b091151562f293c2a8a717f47e2891b044e0ea43d2545188fe045c11b544f8bea1872a26c0d927294e363068483020e1ee49c68cf6a8971f34812544983223ebaa23c7cd01cd51162f985e10c3948f60e0923c85570aac11354438a661704312544188aa086aa1fc0ad004634faa1ec5fb0326089aa1dc107026550e63079437820e3f32a1ac61d2867416c3d24ff98b3e3fe2a0dc61109061ed2a09c1af08f60f32a08c70301cd503e2f38210a80f1994179540180ce42fa9f2c533218e01a42964cf7890633da994c033054e4e4a965c0210c9e242433d864f21ca008446a88d3203a41f425385a328014ace00f86511211471e80e903d238d49ce01f9272a3db192c8f6524580ae076c9f251a78a1248828cec05f027207b40e45143a32a450c8c051598cce45628b3c059098945461528396a11f)))) (q (q (ReplayFast.packedGroup 6 0x434a5d860d04661c0ca4d8235040a06c424982cd296a1e3c34c90baad23041c9ea568f8026002c0c4568d820e4f5ab45c47b28715a26083910ea86f102424e471f8de6111c38f50d1a1061a2c86848518c1e11d4a1b47a98de617f4101834d08d2548c15d891f104a21443d4822707560bf27ffcfff0f3d5a1e1a695229cc743cc7318216ad0b08e47875683878e20b2b40c171043d3f2621f8fc8acff19bc3b0546d8bda51b249fc021127d59f62f6821cab170174ac580a0a13b528c84e41c3a946070ab3dc0db2cf305b410b5677880e3a9ab3ac1f1046559ceb1b956cace300cc04f54a3802a004c08c45d9a9461762b37c27b1cf959b6295850cab83388cae08d8eacd7113cab556699fa64d12a81c43f07b64e0c7f5890e82f717b422b80db02f54a5e23a9296a96711b4a59479b87ba540a168c44105a20da41af879aaccf181ca315665837e135c0385663887e1e7ab30c03b218543162f690c4ab9b436cae68016a10f1a648435523857611043ec426988f209a423785fd28b2548c1e74c1f846a0d125a3cb47183d21d61f494b726950ebe1a6845d091221d41d7565f81e254ca402c36b1009597602c913aacb719ac37256598b6a083ab2bc47d0c1a403438487b887630f7c1d8534188ca4d02b0bc7450ec14036306864729261c343dc474b888658ec806837286b71d2c2a9835a86b30d641e74371869a0dc28fac5bd23e91d3623196168aab15543a65655ac861e9a0d2c5e72c9d068600a800f01bd00160d280050341594e2658514aca358ec8009382ac87112cb21564f87d2472c9a55643923e24947e8c36b1fa1105620a834b2c85593601780deac9718ec389564986ae0f42b23c7410f15552623e9548ac8b1a3c32346d188c257ea1b5c44b06d50c4618886d0ac870f3c12c82fca17311a43b890b9268959060a481530fbd1e6e43689190f3558fe33282549fdb06dc303913086d7206c7e58fed06d63f72b1ec6630ae90dce0ab8372ac77110c2f28157041d520e2339482a557010495556398cc21d82b1bc00f0026027a964c03925915716ae28e9cac6b00e401b8392ac673b1c6cb81211c5153be388860d29dd45468a8839aaad358b4ab480e0ac63002c0c1562f872e00f41ca562d8022002c070552d848654b2b15c5fd08de089aa29c46f28a5490e0179242a84311bca105629ac1a00cc1c956279ff6515ab12cffb2bd5573eae78314ac470c9c3e1562180c6028a6dfc2831b7d122622e8488ac3f19943308398ac3b132caaec6072ab9586e0b393a6ac331914320878eac2f3f4c3d35615858e4e5ab09d0e90f35584630487b8ac1f1154a4b817d102158361c995f904a51c3e385870f0c8d582e3789398837b06f40dc8016a96b1e5ca5a4e01806e00e41cc4d8d87ea0cfa6c5cd991b1a09fc6c54df99bf238046bc82852c055816b0290baac1318349f296078b82147ca5d56058b220722b01cdf91c0235e46fb8dfd1c06007c328823d0a0240f446a93fc8da302dc368560188020cfa16cc2d92bf55286a5080a0abff1d04361875eaa6311540bc9530aa7f183ca9f55fd8996439aafdc43b091d4d7629985310a3a4d72408d5f910220e4a6dac5fd08de3f1448d8db4abf30e4c3378396abef1da42ce55418c1e5502afac45502f20e6401c8216abe701b40e447a1a1d21e82135c47b04d5521e1a89486abe3192c8b355efa6c2108c9d1482990520492af6c031030557ae231848e838701940e155e982d6436aaf3c16b072d574e23b95d2abcb08cc08693deabc711dc3de93a2a1c3431c00590e0abc346a429655df9fd63f7240ec4751f99079e40e881703cd577634c878aabb71e1497355d98c1e3f629acd35928fd3ed60628fb4a60b45cc21a4db98baa02e428e93049b63199c33087369b4336c46d082891b71575ead5928107a15756ac18e9d2a0a0a146c755d38f7a54baae8d5831b1e3a1c1428e9cab3b1a2cace55c78bca571a857d0c7001642baae7d01b0a6d57360d69218ab97459c74b55c98bca10f4ae3c14f041d571613f8e8684db06cc13655c388ea1272ae0c11d1bf556fe34b87128f6f18343db87b50e12524aa91c769031a548aac0c68d2b021e2aadec5c92b77034c05d55b9a1b64862adbc44b1fd956d62668530ab674e1cad8d4d50c8d56be3888314aa4311bc2fe9521273156b62e19442ab570d441e654a180be5282a66c44b299956a611980651f99569e229817901b6085aad2c09f2b4600c410b55a3805e027aad0d0db045d56562299594ab3f420c35d959d8d1a1ee2acdc4cb2b33181c29655978ebe0e6aaabd5571b7d350e3038d42ab2b09243308394a2231a6c8885593923e4d12ac8c05d2b16027aac7c68d0f15563602e80a32b17003408c55898aae17627dad40f1f6a0492ac3c5fb08de4d140ce95209f8711ac7e15585ab0a0a1c1408e76ab0b363413d8d8aab07560c14182811b31560e746828d1b19560631f86ba83cb112c0f28fecaaff0dfc21a557da1b60d4c21a557b86a255ce0d79573282555e60a281faa3a3183c86d82370a6606b48e855779e6236fc1438f04a997183c11994cb1f9955d61448e76aae70f4434d827300ce08baab8c453048e05e41c9556faa9a436aab6c05f039155ae23b849c8f674da48e987b2aad3003c0e4556780c209d2ab2c4db0d553f0e37994b31f86) (ReplayFast.packedGroup 6 0x81c22982dd048e55f2a70c2070f2a120c19f870329361834aaf8351291e1e0ca4982eb29c209cc124961b284f39fc6ff8ead1daa509c76356ed8e0618347d5810d022e526c24196ed0a1a44b4b7784bb2bca52bab77c0970a2944b698384830c1a1df4a4787832dde44b41cc56ef8226043408b803f250a08cab76c7030c1a14b42e78fab29360cfc229850d260e5ba4b7687410cda1d7ab76d30708a65bac06f84bb05e652bca6f96cd08155bae229803b007e52aab74c48306a2523c3c196e7a25e0e520a0c7032936120c0be860d0f2a0502b72d6e11bfd5b8e6c689f50b3e27cab70ced51d8e3b647458ed71b2e192c02592daada73f2c3ce41418a4a081c30985ef23565b4c3a381410aad5b7e22f9488adbb3b547568dff24263b1aa13ced921ef509c74541278e061834aaf847d09b21e0c3dc4125824e13fc0924a21887e3f8c1088a2114160bec51b43ab875643dab6dc4d90c86155ab6cc1232a555b5e0b1817323755b561a996ceada7163c8d556d193d616ac2d78c08ad9f058c0a156cd836216527daca231f6a2c62b65c4d921cd598603280672b55551e0fe81f9012a53729dfd6a1268f5ae423096b282fb11549a3817c902341041c48574876f173cb30857082fb0edc22a82050f7a1c0c306871502fa1cd429985310b82147428f954706520cd419d8fe920460b34205881129e201149df84cf11de53243ea87ad2d933b1c7568e8b1d363b5476e84f31215551e381860d02fa14cc22a9547065e581aaa3c7030c1a05f429985c10a621cd439983b70f7a1e8c7f49546a9931ee4a5a94c8ad8f103c43996c59f96552aaa3d01b0a3e170422a840b2886581c10e82e729e2018c03688ef21f23a2c74d8e59074a551ab61c455040a5b06a69843490231154306821f10220354211835306aa1ee400b8699277e1e3ab5fcfeb081d5af6a9584cb2d4b4f8c4c6552b8c26264a7f3c6430c761d7a477c4cf09ae586a0bec8ef076e05f43de8335063a0cbc7f38fc981d25a94b508fc92d713f9e22a93951fce1704a9556a581d2177cb5a840b154a29ccb528e9a9f9317dc7e456bb8e9e522621f94892a955ae64d485ab15715ad6b5a93ecad6f2aec2cf8ab8950f118422f8a86ad6b1044235846716c523be477810301fe115409694f1042d23be47787ad0902116c07483b702fa11543de87030c1a177cb039501272a070c29690232d6a3b7472c93ed1d160eac54d56b5ad425824ad0840ead673634b0495fb13895ab65598223209b3f14438904cac1321c47e28ab30bee08a2477c3b702fa115410287bd0e0618343dc96b30e661cd447794b506065aaa477c4550e061834b0394bb0a5a46a4b5a87030c1a581c29691a901d223bcb5696a691df1c0c3d187151dae3b5472c8ed90d8e19dc32586f911de5822b5ac16f272a44740fb5609ac120c241918e8b0816222c74d56098e063b64763833f28025824ac582791d1637fc6cb805525b55ace22a8109020603fcb5594f12886085c2df85c101aa52ec2968017235248dab58c5f708c25abe30f902f04515ab6ad094a0ad571154102864522e652d2b54d6a514e55a9e5f985a917c9528620788711f8a528455956a587c22a6a7b1d4bb0a4a1452704cf291ec638247aa8f611e965a8e3419212ad43277c2d58bf2ad3f1184a0a8228ad3311ac9f656058bee0892543c45d150d565e29d8b78a977566ca64852c9a6b13d469a490397d2167c5f943b788aa4d1c381860d08fa081422a879506a210d41db89030a66170428e94bb05d60872a5dc2cd065252eaaa3ce291db23a2c37e8ed69207147cb0243b78e06183423e87b92d32551c3be84550f2a08141a88435016e0c0cacb8167002e019403480671f5614b41e691730b820edc481559786a2115410282e307ea565c1db8216ab2f0b3431e9596ad3b017400b569b8b7e050ab4cc35108aa05bc1fb82e2ac3736342a7559784a6565aaa3c1792a8e58142e09442ac0b1c0c3068532aa8f05e423e84550f2a08141a8843502fa002c00683030232035410b54a18bee522a208c5f708c210420bec17d221d153e4fa85a513c90b8e1cb874129e505f62a794a102fa551c241870329361e54b0290db08aa08141a981672a9a10d41718216ac0b586ca57969aaa8f120ca6587bd2aa505f6a50854f08aa1e5410284830e06526c1a8877d0f06581421a951b022605f4aa394f32bf3059c85554f3abf253ca0bec45502fa525c171839b2d2f1d74323560f90de1882a50d5a70a9d36362d385ab1851153e11a84550f2a0814241870329361ef430694a106a210d46c69605291e153ab02c7030c1a5a5a2a7c10d22e618f486d81bd0a9d36361a8870329361df4b448d8d2c1d56864f594ff87c62f3aa50c60d09063f343068483249e1c0ca4d87952d121ef4086960521864e54ad0969929fe528419f8735057209149ef969b8a9e436ab4cc455040a58648b9957cab434e5408684830f2a1c0ca4d95a127be586e86d83532c3553fe22a8795040a120c381860d099653fcabe55a182261154102961922e610d41a983b52b41581630684832c0a08ca3f4c7e9081d5a4e29d8c04ac0b003c089810d0e06526cb44845529765a4cb02569799ee483c0de560f88aa05e4a9895f9072e583c3af56958f7a2fb2a52c01129492b1e2248ac6ad275a2422a8483221e)) (q (ReplayFast.packedGroup 6 0x14c496b93070e6a147c2ef87152b6a132c26785172b66532400b835508b61eb42aa874f01520eaca448902875738a474580512d910e36aaf907285b717dc16d8226824b05f43de87030c1a03a43998735024a0e34197832321c20eac20f90e700ba019c28a8dc69b430314500441f8e060cbc19183ab294601a408c800d04163684093841e9b8f09e415c83d908025b94b5396b90b1f103c2fb846129c5107e8118069023202dca6a820b001a0eaca5190e10c2618343ca85df0bde12d48d5841f09aa163c2a887b9284e191c22d96a72d7619ca6d0c5250c26566c2f7841e8e87524c3dc441f8a4a18343ca91ab0aae0d543a187470f7210648a883950802060a1d5d0e104f2183414882a5054e0eac29690e70b9e01949838511083d333e3c0877b0c8d107eb7281fd0b2a586a1d5c24529461e5430980690232082c05b94d5075617bc20f43aba60e145a1c6c7bd02fa049439a873301d20eac6678f151e360c7418480e3071a029ca8b803502e61c0ca1396a71dee0f640fc818d2d5a1184559438d8e06038c074871506ba37e41c680e91b8e063469a96a71dee5ab41ec8da308c229ca69acf3f2dc10e36381860d0a5a038c38a8df90b9e36841c6955f222a102c25a8d349e37333c381860d0a5a147c2e7871506ba0464857806500ba019c1c68df89e331d3cb63438d8b2a0e34b708b030b4a2c4278ac7bd02fa1cd409283ab199e1c0c306852d0bae173c07487950e2a4bf478a8481063a0c0c1848f171a6a5b5c0ff80332a2d34d607180a71a6a15ec2ca818d1e325a9cb5c84612d593c6675d8ed51d8e3a2c7568dff00b248b269ad61b1a6a560c74d4f178702527278ac60d0a5a147c2eb8119067e019402e845305ba3bfc6d48fc89dff1e541a8925e999f1c0c306852d0a3e333c77f81151e2a145404a850d0b9e12ec33696d723760e641a981f102853c5628a8f0b813e00d42864eff8232017428a4ccfa60e1432494d237002d0eae3de817d024a184c39a873301d2149403483ab024e406c4948cc3235e46a44ec8dc72a2e05cc0fc83d90bde53bc6678ef7a9425a9a6e3d6d703ed2766053840b21f25bbc76a8ec71cb23a2c6cb8e9b0a020e940eb89d8925301a409385250c1a1c0c3ca8929235e0b2434c84d90ef6191c12693e71ded24a603494a302320cfc10580b7049217bca6a841fa3565b6c26a9466875701a429287bd02fa0494309860d0e0624a41d58cc3235e0c246e394bb06aa1d04b6b839b083e3bde2f794c69ca71044728c40f10f221bc55d85f30c3938fe7d796b69b8f043c240806906a20fdc1e681a9266e5b5c0ff4cc3a3c21f76229833e875724a426687030a4a566c26d80690f7a05f409286130e6a1ccc074860d0f461c546618453063a41c412494f525ae53543238739296a116c23e87ad213a36a403985070bde1d0c3ee8dc712060eac58483e1179d0eae7298ea52a0a3a741d58ea29b8f396474580552d911f761ae83d9070e1f74a9589030fd2103c559861529c51f7671e8edb0fba3ab26d4c1f7070e07f2661c5252b3601a419f8481235e043c18482c9191652bca3e4c8b86a20fdca4983cd049a49b2494c7030a4a566c03487bd02fa049439a87330c1a322c80d81c70816330c229831d294647849f282472ce2060c87689292b0626d2494c1c71ca63a646c78dfb024624a2661c40b0e06566c26d81412dc639fc76a8e9b1cb23a2c328828900aa4482645c0690e0618343ca835d06a211f46458453063a41c4a7a843499171c0c306847d0f721df430985252b3601a43ca833f06120b240a08da923fe141c04f9637003200c42ab85ef292646ac3248cd718d6330c65b8c8b05a641fa6d4c0e90e2a36860718df9071a4efcb70438d9b165314b6c8f3e82834aa4b388516824b1cd4399860d0e0605f43de871506ba120c08b8113028214b42e796ed024a09e419780e3071a36849278da908020ae40498dc703da08ca6e3c10d21b6481491b4da981c609e46d482b1014200c401a8dc71c7e5a9cad08e991d423a546fd96a31d0d38fe73f8ead1d8e3b6487b8dfe9b8f38fc7578ebd1d023b5474e84df256936a613c96032da25b826d0c7030c1a3eaca4d84830e2a557c1a8948f0f0644b469a81af282647e4a8781fa9a6b586c75d8ed90d025b721c6c0e304f2173c08681170906081c14882a70486436c1a98db9071a050c0d393df2c365b92092d6ed022e120c3ca833f2afa049425a84b30cda5baa092c7950c1a1c0c2418117067e55f422996ed1f56044ca4d87a30e2a53849b596f1024a543c1cc82e322324f4ca574a219442368c69a827f051636826d1ca21051a0a0c6d04d359b460a1477b4a21944234d413d82871b4134d6795827d1b8d28867858eff050236a2092c117067e55f41038fab0ed203a41ec96750466532c9e981ef295e0cfc2ef835d0032010c05e82eb06aa44643238675024a3cfc5108d350ca208f4417903d11ce235435489531f2a45947c949538a76254a69ace7d1e363c5477e8f170c9e459a510cf911e3237a47288f7d1a6a3e82092d6a72a56103c438887310ee206c403812514413cfe79f96f304fe0a2c6db56f39b4e0a1477e4f3f9e3237a413e8f3eade3120ca4d840b014e08cc87c954d03921e043bd86470c925bbc75d8ed51d8e3b648b38e8aaddf26d42d78b02aafb) (q (ReplayFast.packedGroup 6 0x567435f875d0cc61f7429685cf0b8215dc563c17f2bd11f768d482328e831c0c08981170c1a526c24181250f7a1d0456890bb158e027c0bf84ad27ba1f72568c113022e132c3ee8ac7aa3e02548e847dd846659c404f967302fe0d44a4787dd07251d0639a87410a2924a6a4781b9208e0e623a0c735024a120c3a08517095a532a3a0c4cb0a4a1cd4241860d024a08cc089870329361ef43a094bb295e102c0e483550eb6003c0b58399072e114c12947418e06526c34c81170906081c3de879506a21df4399833f2afa52c422994a8883f3b54b6e86771db10eae2cf90f0855707fc0fe816303990496092833b0e060494155938d0c1a0eac299851f0b9e14c43de838d0e661cd419a87410262018c093841f2d4e3cac4948ac7012207e457980172352553420c87b8958f177c05296b900661184b5d83989253102c0f880911251107e0318ac700c62b44048841f15e7018c1298f2b002e18ec1a992c109b12b4605280331e352b1e2058091083e0de456347418e06183409283ab0a66147c19a873505564e340be87bd15a204cc05e80e502e607fc1ec8af30e825a9a579c5df17da10fc20790f110e6280440d821095cb3d846e28f29050a3822568c7030a620e349c6860d0a66147c09980e5001600e401b81270816445451090ed13692b1e0f891a524f11d0621f85df081e21cc40d821114b10aae092833b0e0604941d585310996133c30687bd1dee026c15590290f72526c65d845b08fa1cd419a8517260e1d04481843f15a2123a3a0cf3f0e8210fc56347418bbe3e82155c1251dee1c0c1d585312b6a1834299851f0a3a175c3de87ad0e6a0ca419a82cd099e32ec3b4809b0996183428b93071b1a1e3ca5794c90e8212ec21b817307320f64155803b28750aae2ef82ab1206103c568c8711f8a5adc7d78c1b033a167c5ea42ab9e7e39445528ad115ea2bcc57285f708d60aaa728d0f11ca13e8653d90f115f136361fb95ab1b1a49b277bc703024a0eac29884cb06525b8c29884cf197638a476c8e8b05f22e12729ced51d160a0c74d4d8d895e524a69ac03729b9336e09390228757049419d83aa996f3e0c7c884ef1bbd0eae38181250212040c65d83ab025e04b439a873301fe041c07487bd196d0bee4388a7315122a6422f82fa997718349b5928108fa1ee265bcc471dee0f64ac196ef2a2607fa623ced51b2e5b941428e8a8aaf102caea8fa08757049409787350a2a0494097812d0e6a1ccc084810701d2184c0be85ef0bbe1ef4381860d0f2a149496b84cb18d646ac62385570f72116c23e83ab27da1d1c7298aa4988f132c092812f025a0cd439a8733020e03a43de87030c1a1c541ae8517188e4c1c3dc8df908b634d4b59890298d7335c66d8ccb19a632ec6218c6b0c96012c14292da988f132c29284db024a04bc09683350e6a1ccc08380e90c2605f42f787bd0e061e5438a835d0a2e4c1c6fc8d35120636349a385572356335c6238cb725c6310a7d0c40b2dde3a6cb5a87469f2b114c9de4f2b806253740524f1580620e6a3a3d6a915490d6623e877d06b10eae481843f0755155e381860d0f5a1d1ca5d855707ee06a4ad54dc782e6010a1d5d609091d0e361c6901a824b0494381817d0c1a14c439a910f07560cbc07183231b8e15541588f1500c60a9c14d85330a3e147416685d70b9e107cb4a8f2b08321ee47ca809d012646a4a6e81f89f2b5684aaf96e29e573bfcad08093002e0d4c0b1954d02853c567118e99023e37ea6e3c5df2d7a5a5441fc43f21e2251a2aac55511de20fc6fe4c8b88c252221d5c703024a14c43de817d0e661cd41d58dc7063a4b5c229860d0a66147c2eb85df1916037cb2682df006e00ec77f851715a65a9c6bc91a90f72108c22d8f149af307dc4ec4ad39c523b1c76c8e8b1e7e0be44a98ad299171c0c09285310f7a05f439987350756371c18e92d708a6183488785330a3e173c38a835d23be107c21584252d7a1ee464580631af20b8c018801702c6027a6bcc0630d32177c381860d07b235e426596a7234a103c1cd88730e9e5b126bcd6cb1b1a35e26e3c33f01c646bc381860d0a66147c2988dc7203640d4037915d2abe049caa396e31e373b5c6ff8e7f1daa3a6c16982891591371e38185310902443c30685330a3e173c2ef871506ba0c54215841d083e5af464580631b8e5a9c05380a3156605cc2308f15ad760e6a6e3c063099636346bc9629266600c4aa3809e9af327ac04a81f303e249e2645cdf90aaa047c41fc11d1b29107e7148ec71db237fc73f8ed51d16047c056827f107d0eae3de817d024a1cd41d58481235e0c74071841e91df047c0908d78883f183438193070a66147c28e85cf0a62322c20f91a92d7a38fc6d48dc711de049c80d4e3f80c600cc0514dc79b5223bcb7781272b06102cae04c8b8996133c28b947d02820254a57801706a2322c1e596ce9b0340bc11345559c4e37d40918d8087571ef419f824705ce1c0c092853125ae4c1c39a83ab083e5af4b1096a7048e0b9c30685330a3e14c42aa95c12b065bbc6d481ff00da3f3a2aac60d0a66175c22982dd1dfe092488785cf0f2a0f641c492d5070e102c20787ad03ee21c4a6d818d1f8a4d7471f441f9c523b1c6ff8ead1daa047c279897e87571c0c30681250a66175c3de833f08a60b7477f82470492) (ReplayFast.packedGroup 6 0x93604b807d067605f419783230e6a1ccc092824d083e183438180e30a5a147c7d5827905f60464032806710225b9217dc60d0906526c089823323825b9417d87ac849b01f4092824d083f10047ed424d80d2025c093807d06760c8c306870302fa04943ee81c30e66046405b94d519b60cbc071873504f21c541ae96e5049a152c26a85970ef6191c1228c4a812f01f419d860d0e060c8c39a873304f204942c7856500ba025c94d82b1083e14b4873851f090608cc30b9695250a568230bce9d1d3e3a847438e992be23a5a20fc07d0aca0ac4153833b02fa0cbc0718323012e04942c7929b00ba1cd413c87030e2a132c2839695083e528c0e283b72b423a747508dfb1d32533c74a441f8e2a1c0c071841f15a201cc086861702d65a7230bc5df01d20e643a796df1f69159603e81250b1e1cd42b285148b1f10040bb86228acb1c0c399807d06460cec0348929023202dca6a860d29ea05f42658525065e038c39a80e904f204943ca871506ba145c25585650ace185c81196e52d2a2b44ad08c0b0b1e0a945418da12c0524a603e8323067605f4241860d04661c0ca4d91c1021a081c0348525065e038c39a873304f204943ca871506ba145cb7285650ace24a4b4a95a118160a94625d0492c05302e71b8d8f158f077c4f549d98bee1fac1124811a6be09323d6c60d0906526c1198ac72bc11d0624194ca8aaf16bc49d42fb849a06ec3bd87810c8e12c400b407d824a05f403e82fb0e661cd419a87030c1a14cc28f85c10b9e14c42ab89d90266018c0ad817702fe02922abc60d0a6617042e78d8d0a3a147c29895b52962155c2ebc5071c1215ba2abc517026612b407243b786a211f41e642fb8e0601f408483b70206041c07481250f7a183417d87350e8214b42e785c10bae177c3998335025a04bc408855702ee07dc7ed85710ae61d741c2837d096e36e400787ad18952046381955f10220934623481187ee3f6a3a0c73505f61c0c03e8109076e040c08380e9024a1ef4093812f0c1a177c2ab817703ee3f6c0c691a9022a1ee4211841908b60e6c3a785df0e822042569c353258129ce31d93f893b303940bf95289023522455242fb80fa0bec39a812f0a290bee03e812f099a132c03e81250f7a1cd428b84ab095a1ccc381810901fe040c0838335025a094c29283b701d218343ca8c6b0ace15941cc83d913b20fdc0fb81cd102206341a990ad0e821da455282fb081d2766205835108fa27643dc45658ad215948d549d98786276248ec43f2d3d2046306878f0f721094ad84741ac0a3f144388bed071b10fc230848e822b0e1c408407d822a0494381860d0a6614c42e785c100fa018c661815b923a15ca03ec7030c1a0454299851f0a3a175c2e085cf0a621ef40be807d024a1e5439a87330e820e34605812714e63f6cae896ef188e2b4c07182df0902056a569c33f05ce2b4a605c531001601b426b80df0aaa311c568817703ed29ce381860d0a6617042e78531024e102c0bb81f70ae615c43ae875b096e003c9ae81cc8e8314c4ada85170996133c25584ad01be15543a08ad11c523b647638d971bfe3b5462380471aae4ab473f474182ee38242b9461786a211f4a4990ad2019153e2358b6e884f365427d8eaa876f019c65d424d8a9e169c2d78c0a822b03a43de807d024a1c0c3068795084e0bd424091af022a043c3a08cc30e661cd418e830306120b24126852d285a173c2e083b71b1a15c42b980350e9e1d74a8b809f2d82136c21b838503f23c6c0c68d2b0c2a185ca498da914e6322c5784da99ca236a43a34e51ab8a39e2695ceb91d125314695424d99861a641268e512a2e447c01a877b2d2e15d2728c6991986141ca5885751c131d6c3234df99c7639f475592b51d3136a611296d31049093671f947d0c7e0932661c17702fe027a3a0c427021e04548d787bd02fa0494381860d0e2a0d7439a8733063a0c2416487410a5a173c2e080e3198636369548571072215ba3a0c71506ba1a646bc8127235213643bd8741049b4aa4323875d049a15d40b580169af3145c95480e3198737e44c49423298a048c6c549d9a6ce005a3a0c9d902ee35e2213c07d15ea183438187bd024a109c02e9517013e439c08c84cd02ee141c05b85750eba1d6cad9833e884f01f40be90af0e6a1ef409287030c1a1e543a087b908461064212842708fa4dac399833f188e477ca7d8d8d01d2102caea8cc32ddd36360bb8fdb1b52549c40895fd2139330e28a85250a2e13342b395b30eb60e5a3a0c07d02fa42bc39a94a30f7a0494381860d0f5a4444399833f18d6311c3a08cc300ca01a428a935f1b1a05dca934d8dadde153c56880791b151d06229911101d21c0c306879525aa0b747ed8741296a57547b196ee95eb0034005811895a349fc49d4741aabe59840e295aa80fb120c3068fcd0c1a1c0c092874100fa545c01a8d8d0e822bd203ec7030f7a04943a08ad10226045c65d80e92936120c3068af50a5a3eac2e785c11b1a410419f84532dd238249e9817703fe15cc1ec874f00fa2c0c4a98eb91d9213ac7634e0988165754b778ed51b2e3b1c76c8ebb1cfe013432884c49b1b14b4563c5c10b9e2b1c2b8407d9e7e36342d2899117ee14ec03e87e89b1b177c5f28fe329112bd63818af38c1a1f76a4d84830fb92b46306949b0906))))) (q (q (q (ReplayFast.packedGroup 6 0x444e43d840ea2230ffcaf750f98bda4ec287bc28b256543b600f93f0a1c304c492150ad88a2570a83fc1652a1918a62f48628a0e31984a02470b88864f82087c10f2c290b2638582c8a0bb007c73e4853850a214a41dc059107540a62fe93c89fc701949434fcf80ca4a12676c5df19d93f2610283872b5a3c5a7daca551f43167c5294b6388d22d8a213c43d084d3d8e2fa8ac49e7f17d482e861c812f184c04b833d0f593cae231845f08ba2db26e8cdd109e637a278dc9c50b4e2d5277bc4490f393b66299851f01c93a2e22382109c6f17d42fb8a7c9b8f091c6e34e298022002c0724427a39608420b1c163084d28362f08a0c957b17d42fb85f31579360633684ba930303c4b4c45658bea17dc4a542cb88c250f20bec0f12a0d025e0be80968557172c2ea85328283181c2ca40e1a4e6537a04bc72d0e6a05044c081ff02c605cc0fe80e1012e14c40368565089a005c105851f0a664bec2e582ab06a211c41938339086a4e7c96b82cb2b6a145c90392a92dcd2b461a881cc930701b426c483f9b02187a20fc69d0c8d05063968097130220fca4281411306107c17d4983812e58cc6cb8ec70e6a260a0a0c5310996133c0a08ad1083f038c2aa414189b658cc6cb8e291d363b1c76c8047083e3b5414680e31bfe355c96f8e7f1d160a440a0441f89b61adc20f483f8e5a20fa4c1ced50a02260a41fc83f012e5b8c29896bd09aa132c2aa80e308aa3bda41fc981012e0d7429887350aca20fc298832706724b5cb198e369def47d410e85312c0e58b497d84d89c6f3b546cb8ec72ba214044a8483f8e661c54193833925ae20fa704d0350b2520fe26584cf02825b8c41f46d385961b4a408c8110969380632382c52b6536e62fa90649b5310f48324da38c7613626d0c5cf0b8215ca6c6c447041d35e6a19861e9a57147c2974cdb884610641ca4cc396823eec52840e18c1e025c03e861301c131b63108c47904e103a070cfcd08ea1f1a00ac015001e038204bc72d012d3116231905e812f05f404b41cb80ce072a4a9c5cb0baa14b204bc07d0c26025c19387c6812f1cd404b8953130201f430987c7092e0ce4226948521c203a46228cc3188d31166608c4519aa31b4146942299870d44b308119041602dc21a4cbb88a632ec1ca839902fe550265dc4530226043412390db29a6579a4a9c09713021c542b2844d08ea1ccc39a83390666254a623d3a12baa2c221a9c00f06a605acb064953a90a038c08b80e91fb632ec66193a12baa254c6234cc38c1e08cc0898117040e0d449ed8db9273e14b265dd485022e0d7428a92d71af1322e22a949698d711bc56e4c4b840e521a41fcf3f107d254e4a98d951d923a6428181e3135d025e0be809698175a4c4c44ae5887a0842569c43f2bd520fe7638d971daa140441f46439c02430a2abc04d2275109e2a98ad2812f184c03e87c70672025a0e5d3a125024b9a092c5dd1309025e092809700fa184c3e3844d07fe1cd419381cb07fe312cae8895315f6109c764412580fa184c09283390f8d072e8898c0a824b1cd43998981012e01f438a86130f8e11341938497024a5bbc2ab96931d323b241468d94824b072c85d94b901c6190c57a94a30306049431f8c0b188d190e0e590bb2972038c0898643188d072e62592d70396038c62341cba5ae01a410281cb218e0464572821d042e5b9405b8da30b8655fa0e5c0690a520d74086823329e246a410b90c300723cfc4a98f551bbe3ce47cc81cb11d9254e4a98afa8c8709cc3218c0a9897410425987d50cda0e62605c06704e64e8431d83510ebe5362510c667226e1bb24eec6610cca0e524c0c07d0c26126c3e34557a7c6155c4c049778ee22fda494c4632911025e04b83390ac920fe76a8d971dae3a2c73f864b27fa007c94c481180825baa04bc09702fb0ccc2b240978c2601f40be80970e6a14443e3844d2552126c25d863b0cda0e541a894bd0c2d1f7661b85d78b3e30ba04bc17d0e6a1444257803f00821594226849b012d05f62eb87350e66184c2b2849b064e0ccc226849702fa145c26584cd00d214a429292a90fba0464a7a80b729aa52d4323866d0bde056c1ca47dd8a5255bc119417d889a132c29485250c262bd4103817d0a2d1eb603e87c68e8317d4a1a45d78e6a1ccc03e86130f8e126c193833325ae175c9ca90c30072185e5108b088baf4b5c26580692dc6145c0a08f3f0bae430cb7245d788aa05e401d8216824b094c092415b86a6056a2b2c07d0c261f1a20fd169083e0084756441f8e2a1cbc8b48ed71d5a19549fb417d801e00fc02085ef0726056e21783552b110496b0691190731025e9de839880fb01f419d860d0e06025c092817d0a6614c42b2815b0a62018c050817f083d1596381860d012e14cc28e85c10b9e01f4298817d054e1cd439981252b6a52c42eb415b82ee056a20fc53302b7173c2e0815a849b10fc9f4417d80fa049420f87bd02fa025c381853100fa09e412687330e6a0cbc19180e30aaa15940378cda8acb038cb7282fb8aae25fa126c7030a62443c2ef84cb065e0c8c071855515a220fc4ee8a9f12be25dc0c9812788d60b6a04bc07d06460cec39981250e06183404b824d00ba0a9c15882fb02ee024c1cc875d0eb61d0408c90e7016e049ca6a864703f2135484e42fb80ba0284ac580350f59) (ReplayFast.packedGroup 6 0x4f2433887990baa10cc2e585c3210e1a544568d730e2e3ba2456d3c90d2a127c4218d6f1a22192c025863391ea140c31948438e2e1c6c6aa48418a064fea263c01b0246020a1d4c5910d321e2212bc2a704f210a421783cd0552095c6278d011a42329c025867d098e34a442088431a320ea446c87f52252076468f43a98f2e1e549068715188223cc1d48d2290874f243498d250b96170c3cc85d5086619c48438d1b054e313c1548d2104f21e5c4568d2710860904b3f48ad8c9a459c68e48438b96170c3cc85d5086619c48438d1b2772324400e8d311a3d210627d84ef1a32346c34c93c8898f0a9c12b8c4f1a02012c65382a91a4209e489388431faa1fd446984c71082140c68f4841a8de349c9dc8c91003a4bda263c2a904ae34846808279194e449c7ea88d30cfa0a9c62782e9098e348c280924a898f0aa412b8d211a0209e465391271faa234c41e901d0cfa0a9c62782e905ce348c63883a5098e13bc68d884127e63492263c64b1a02329c8938fd511a61da433e94330d5221041d4c7171a490e9600d864b27e9095e1548279074a131c12b8d0d195e012c85381d710861fd41d48d37004222b404243a984f20aa468690a710861fd40eb83a921c60d7447643a985523434025827905ce31d400d807f0246354a12bc3a5085e10a41e68257116a31046558ca51a1e0ea438b8bda995722d433c84c704f2429c7ea88d327e6310466c48b5898e09e438a832f116a18c428084fb1a0e34bc871835d11da075ca1a48b591a6235c46c8fd510ca1fd48538ca500920ea40eb83ef22520d748718d0284af0e94263842f08520f3413c8257116a344463bc72d1a2d22d663b804b1216140c27d88b484af31dc6208cab0c9632c412b8d0e995719e435388d31faa32ac28090a71b0e3442655ccab009623d2655cca507522f6a63bc6790e2a310463b8d0f194a3444325871d0092075c6c386ab11a6236483e87f5224a44a46554d8789f613bc655c8411a0931de38a8c410cf2012c0448fd511a6095c6598cb1227a1c7427d84ef108232aa620c7992cb5095e02580891faa234c42187f50cf2075c476835d188223d40428075227a192400c825705d20b9c63b4c4183ae012c04488430fea44a428188b589de18ca420c695279234ba319cd411a66357434a93c8898f0aa4153827918b6313462084c70c6632d462f869518a622d42758c568c6709e48938fd511a6210445183a70cfa0a9c35386330eee161462b4cb58f321c5438b965b18b9131e13c82a7279231448f584f318a90e96154842f08520f3415382790f2e1e541d284c72bba318a263c7990baa10cc2e585c3098e34346528d150092075c34c9087279219bc6818d13225234246c387f0898f012c26386750d3235ac65a888b03ae210c7ea87f511a6519c2818d60a25313ec98144c780961e643cb87952792191c324866f098e44a49f291790f254f968908cb4a2f31e5c2e587950ba21e2c2cb5129898e32bc69b8d6903ae008404287f11ab2361e80e9156898f131c69b88ad89f23562263c50309f634ca1d2c2a9085e10a41e682a704f2131c9e494291b0e1e5c3ca83a50f16318a1d2c8ad074a45e2456c7970f2a1e2c65a43a5874a075c89488ad11163512894c7970f2a2104421839d0fea44a4042857b00421e4c69d51798f2e1e549f244c7854e361c154842f08520f3413c87950cea4fc46868c4d194a341468a84ef0d263444a4387ef20fa45e4263548783ae13bc03a808518de00741738c8f2772344c326947d898a341a9f8c675054e361c154827927e21a4c6b58c63196a3534277888b03ae210c7ea87f511a6519e03a8085239231ec00e8d7505ce4ee464f53f1855210bc21483cd27e21a7aa1ac1e319594fc62e585d10b2a4fc29f9c64b27e550ce6808ca71a3622d46945429a84e315c6a084e31a65509ea138c5109da34b2a13c4df09f2314aa11c7970f2a563aa02ccd109fa33329fcd3f909ee13f469753f99a6613cc6a853f789ce35429f8c7950f194f963c58d14a7c31a642c88792a7bb189c86053c98f321e5c3388646a77f194c2ad84a0a77b19b447853b18db6261a9d5c64f09c243929cfc451042d4e3633282a905d209429b5c7190d8e0b4c36f51cf8936473a847c67d211d39de6c5828b050a39da663c031198d4d56a27882709114d1e379905ea5bf14fc07892dea66f11842fb906499db112436d8ceca5bf17dc2ef96ae8e8711e43a152db90e621e4964c81b1f9621bc0c5c18b1fb949e60a795b7202e49e2960c0210caa129a959c0290cb608fa956c3892591450e13d91428af3017c01885788c6b18d43ac4dafaaee0a0413d8daea50b0aa49425287803e50a2942c2e72981428634490a0a50339f47ae8e4986de3922787ce791d0e09f46c74f079e1e3c1c2ad8f08a4ff53ac7d852798b3e51126e5c4630bf24eac5694dc19b82156c6e5525f8bee187c82d945ca49f3e4c7ce855b1eed3cb64c3853b18053c36b4793a49e033c046d58dc904f636ea780cf0d050e0a047804f0d9e1a09f47964d798bea35e28f7c53923dd004e0099630a487064423382da91e317a4478522d88a60904a5551e187364746229842b29294596adb915da122089a8a8c35107ee4d5289bc43f0db64dbcafd452d8e1a18342964563a7061d5c2b1512d80ce4faa88ac46d0e81)) (q (ReplayFast.packedGroup 6 0xea42188c411aca19543c9890b1a1a326424f8ca518e910c61d484bd0f2610c42868c02886331cc1d4890b188231c425e807b0baa172c38e8d0f050a317464a852e8753327c6398c71097a01ec2ea85cb191e0ea46538431093e31bc1428c95187510c603d8431085231f4633828505060b9c61e8c7f21e604c47e480e2994f12f42ea85cb28550ea625e85d50b9631d401c82e7075214ba64fc71518e6320425e879300f617542e586ed191e327c6b28d0d0caa32964408c7a993f32043c9867b0c9e507244fc053023e227a640cc73190234dc3328c9b8f321e5c3458646993312f42ea90ce990334bc3c9867b19323204649889311b21bb492b8d388ddb1e6433586ec99331a8463884bd00f6325462882851a06445c4a94c9580660174097850d0145324e02991be991f445c2974c898d16254a376c2e90dd93216173813121f9320e03d84210b860e1c0f98bc9030a04c410e4c7b804e1292639c4bd12a531c603d8b0887231a341c84c55997a0a0c6604be583b64a825eec39f0af6467234dc04d003a077404243c18d360f043c54bc980660e1c0f99637030d2bae46a91ec94e734343b48429085e34841e78281074e2baa485c7990f2a0c2cadf48f5807a4bc2456c281214d1e4e26d88ad20821e4ca1448db8f2a1f0a456c8ad00ba172c3c985d50a5d22b626d807b0066028c3c988ad25520cd436088b511b634f42758d5291b713f42728d44916b35049fb8d58915b22b445a8d4109ba354245ac4f109be34f2456cd2d1a5e1394699479389b61e4c82093f890831b1c38b86de8fa34df49bd4267908a099a3c9ccd50ecb199406e46a78092075c8944675804241ea20fc7990f2e107a03dc29100f518ce62a84fd18ad01ee152807a831f063c3e943a58f2e0e24b3f43918f2e1e543c4878b0af60e7c121407b80f60aa466a425797922f92121d203214103763cc87972c8901ee6608257054e09e403d80dd189a314433e864f0486314c1c8800100a230f41d286a7196a14ac62f43a591aa407415383a4893f00e417383a9825a430a1d2d07b18a90e46153824318a619f413c87970f2a0e444698fd501120994631839f27c10e46153931d18ad090e13c965c81bb01ec13c80dd009a44ec277867b04860e44318424389de01343e840dd80f6330412b82790486340c02580dd214e3f5446983a50a0234ba1d2c67d12160e4689e8715188234e206ecd2d0f2e1e5469d80dd0b221a648d486490f26136c1cf91fa848709e432784fb0486407446a8631263e1c546208d0f0e3a341a121c27904ae3304121839109f6193c1d487f511b24c7c1d243a984f2330412184fb0752127c6899247191d127e02588ad22510ea6327802109f6456c2ac827904ae33041218391007a04e41d2804b108244a40e78187048a33243cc85d50866172c2e190871ac10e963cb87951a0a0ea468a439189f6193c33c86ab11aa234c80e8fd5214e344c8ab8d08848713ec327802104f21e643cb866f093e19e435588d511a6236480e8fd50fea456c85385590eca090c12083910dda323c68781dd074a02140438c6f008e046c8618c7c893f19bc27d864f0f3217543cb84330b96170c3198647210e19d435588d511b240743fa915b093e15641c887648c6713ec32787971a0a4c7c46a901d22b615643af449f9a2a327c02581dd225103763cc85d50866172c2e18d3b210e34b203dccc100f6037445a8257093e04e427782790c6623d400d8a730c9619346af8d7111b64fea539c01b09de4c7c48488d9039e078c3fa883b2386019464248b5893e15b445a48f591ea4f24325864d18f235c41738a7291eb09e4660807b01ba127c31984ef219518ce02693c91a1218cc00d8c6f05ce4ee4689864d1176234c83e91711a2a1a4ca3e8d108c6734240f1863312120ba432693b91a25127e277804d04f2127c6848c8f003a46f431988db8fea310446c9300893f22b4277804d097a4f2435082a704f214548a784ef003a127c64b8c9523ce45fc64c8c9f0c961a4c8b38c9a916b19c43cb875e915b078c0ee8c968c67342468781e30c96242224fc01b003a31a206ec07b054e330462682a7279209e462b84eb22fe318c3498c5f196a44e203dd3c90cea19c41538cc104f21e642ea84330b9610a42e18795085e01ec6268c53210e1a541e78c6318be0e9c65a8c6518ae037424f8c4117ba317432586c727e62354443876b09aa2f5a24fd3c90cea0a9c13c832f0e66438c9dc8c5d06ba30fc9f981e1261e235a06ecc6304f21e54630864d0e762f6c5ef86a7064623545b586f5110d01ee9e480dd00f6351c1748a7280f70374660849f0ce21e642ea84330b9610a42e1842f210e0f3c31982e91882438c19d873306ba345c6bb804b074e23b4485807b12e518ce6878ee91ab6012c281890a81bb09e4660849f115a4f2434a85cb0ce2170c3cc85d50866421c325867501ba18cc65e40dd8c964f2433a8d151ae63584025850303c644f484788d905f21fd4644928b00ea021c64f80dd18f522b632582791982127c9e486751a0a18cc6a686931a9222b446988d91faa1fd497c8c831a82140c0f1928b00ea021c6498c7301bb046c17380b101b922b69e486750c9618cc6a6869327e63522319c8db214d127e9e4849f0e2a31044568d051a8e012c32587171a921a4c3198d4c915b) (q (ReplayFast.packedGroup 6 0x131a8bcc05f014a028419d83370f8945c614d92d0a2cf0a6c91482aaa2b7012c943514f8a062c0a847c2f900a2423a860cceb093643042e585c30c4d44e6a9188728c6718cc28085031aa10aae15592d68d5b170c2e886aca25301ec65c51278ab21bba892c431047a1564a0450f38c4e1f0a867c03100be07b405050cb8c761e22853ccf70b2214c282dc461087a1784817d4eb042134e61f48d38a033152c2b74fc7a0d23f1ca5950078a7e4192800c4772c213ffe215841d07253f26056919885af08e416b4f2d81aa46ca663ccc7002e033c0c04f0f936a2b841f48af89d6705bc9c04e7f8b123aea636c53f18d9395623185f51a77177c69d48278bc2513c4138bc89c83496c45f4e39887238e2647cfc512363ebc64793849c730fa42464c7d8bea14e463e937e9b0f182c6334bc9887a2f226bbc0970f9524fe143893e9ad711c46b54d7187e6413a6b7c5f526fd35b623693469ad70fcc9734d69aaae09f41458f42992b32547424d6787fe4eea6b2c7c3215935760f885989ab71f8c3cf4d598bc615140a8856298cf04146334d559ffe4e626a9c7cd1da5352622f848e84cf099c44a4d4788c210f42474d45820a443a69dc43f20c534e61658fc727d134de2f0843d266d34be2ef843f266d34b62ef8d21887e43c268ed1ef1e59346e413848c9a2f01f4a9749018bc22402688c27d1cf9186e817861a9a1f0fcc24e4d0d84b63a3a683c5431c7932762268c9c999b120c9e94cb589c63662658c44d07fe0cdc9d1842306625832657c43f26e920262228809270532ae7f59382994f182cb664ca5813607fa64fcffb041d32761a883f3072d326e1a883f308e20f3264cc2410731325e2368f3e992b367c13e8e9299233b6c74d83691cfd323e0c68c898ed21662643cedf1d6e15747224c85ab0a3c3a641c8bf1f964e0a640c18d1f5d31fe2fa938498fb416c30c4c79855e095263bc66f1cb131d62ff859498e711d49894c718b7a1242637c67727e520fe2fb8467107d319e23f8fcc95d72bacadb4c5b88d64b7a61fc35107e64d6a61dc1452b6d2f26231848c978f06dc4794aeba002505a088c55b0aba0442539c02f2985254e92484f324d523de1dc91e28c6f235429a88f70dbe18dc3ac489d80c24692440c04702421404041476580921d923c9c6510d511d9600f81d7050e0212376c4490db6177c3cf469f8caa31ea337c66f1caa1614761466f8b06160472f45438a8638e42ad8e408a87157c2ae8eb28a831374440946a88671b34b2586e4886300b4253407b80f633321d4c5cb0ba2164c6268c6318a6315c1d38581178d0e962258809282d01ee03d83a518b233641d293c90cde172c2e1862707521e543e1854118450ea603d83a525520ccc1d486d50baa172c2e18433191e10c2219c3a507524f24219869312a510ce1d283a9279219c43cb86ff0d3d0ea61d2930700f641041d48671083e141c626854318b62f2462743a98daa0e949e4807b2552172c2e180730752410419986b10a2a1a54218d3dd0e6d0ea6039807b074a4aac1ae93c920824c1c2a183a90e3210cc28a8695086110ce345868d0d2235cc6ae8d251a22078c47643a9874a4c1c2a1807b20820ea49e48671086619be3b28c88886701cc3cc85d50866172c2e18515083e421c5398d6a87530ea43508073074a4f2426685148a870e94338804100f6170c2e894248a831c746b644318e3a1c646b343a9a0820e9603d8c67074a4b5c0378c3e874b19bc6338765075233343c983a51a6e34340108655009612944418889113a1fdc2188083050234843ca85410a86184c38a8d6d09361f22218cc670eca0ea466681210246321c24f8c74874b0ea41d28d03050a31c21d2cccd0cde1c741d487930cea407446a93fd08620a3468083a524ae19dc61d8d1088631e4c1d4866f199a1c7493d867487530ea433287651936254a1d4c3a9199210c4337c6ed19b110c62188aeb19aa3314031807b0cde4b5c61fd12305570c241554c3d99024efa337ccdd199a1c74325866f197930ee68985c30ba215bc684855b18ee304a337c07b0cfa19bc5e4c283161119be3cb87990d2a191c3378ccd0f262f24935907a97931e4c015802724d61e4c03d84a10ab230ec2ad8c79193a31bc0988bc89877347c6418c9695d710c4666879300f61e643cb8c5b18be314432586950c8e19bc6308c7d187631cc92b88d511a6407492384a1187e51d431b8aeb189a0b9c8798387189e0a0c61e4c7398e6316a63ec71d0c96492480e88d50d4a31ce33e8c4d15d701bc8914431999a1e4c2188c5b18a219dc5758c3b19024922575c6f1093e0aaa218ccc50f26333463e866f086219dc6398793199a31fc57585d10b8615bc32580330e3201ec2178535203a0ef4924887d059e31e464e824f190a04c4641936101c52bae57593be98ff333433b864b0f26357c63f84a1190340746394c7f8cee192c363879323da51d446a4c7d886200cc03d8253059e19dc3258ccd0f26210429a8c7391aa495a218c033199a1c64363879300f634dc32a8c7304a64a94167843118e931ce3378d691a6e170c2e88d590ade156c60a46bd80be1af2637c07b1a32347c693887d26163242575d01d15d5319e1d48cc898bb44d4803907498831b6c5a54c3d95921b644644431a03231ea1d4cccd00f631cc9908c731902) (ReplayFast.packedGroup 6 0x1ec96a50d988925452685c2871a150a4e03d82929e2f01ec78b50d782265992860c4012a591ede23e87b6a167182466787b4a13b14ec29f8b00a12f152c6314d1b9a361872846c3570352435a83ac4192871404624084349fef10f423085f71a6e123c08f94e29f6f10f493f4e77887633826dcc4631b7130362658c0c9b1714fc9a34d7581e224726b9c1f10b2d358624d8e929abf112c1f0848c9ab7590c63f4d258e9e34926a8c10722bd353622e962728fd352e3b88dca9a83180c9d94d3d8ec617a49a14d338bbe552a694d5df0919349e21e91cb2b9134960a288f09a4717d43d34d1f8b5622b268cc5df291134562ef8ef69a271e9c38c861e9a2313cc9664d099cee362c746827d1d01341631790788e970d343a54d03831a58aa680c7d9216533fe221964e90c70d9c83b81e110c516d643885b5242133f608e8d9e99f3344474443b1869a0ec267ac7810f6133ce38287b899e3019403691e892b34ec44ac480b8252202c30f40df8022002c06f4cefa82a089a670c46129ce05f266ec47f231d33660c985a705b53356083921899a311fc082822e99931bc42984223831a088a662d55d0a62063437895209983198480f4cbd901604a265cc5a70c3932ce3078cad9f9a56a4a304ca98be622b2651c5530376165a646c5a7288931ee2fb817c98f310fc9b7848e98d317d42ee87e32705318e265814098c3180c3df84770f69317e21e8c9f1791315e7e28fae8f6318243d841a588c610e40d24c5590363f2cadb8ff70f39314e231874098a31c343848646989f13d43bc4c4d877e527a1d1d15307464a3a47fd2ed0e7620bc47f8776989302540478016981b476c88544a78cf6193c27086a4804f009c2534ba9816200dc9934b9989f243624f1cfcd1217106410e48eda96e4f0a218c65d0aba10c2468c6cd0d2a191a45aced11c5e04846ce48ad8bba18722c5d5b7287e503a2a2c5450be6162a429c60d0a3a1c2429946978d2e0c2c47b82708f1f1e3c77f8788908713d4a3548318cfa012c3288287003e20c41328843010a0f7c94c931e908719448a348318cfa194414391d88ec3012c429915a8c6b193431a91c88d5b04848464633807a4aba115c06b04560f2481945cb85224c322b1c03318f114dea188ff4885f177c2fa8d5a8843015c26243cd8a8a0ea62f18562872300d425a42778616408a06ec0dd218201ec3cb8421085e1d8486083cd00f610bc210839517520e4465c40dd879a0ea406e90c100f609dc67c8d1f1a66172c29b87f111aa18cc8d48cad0eca459c62b463380f633e468f82890ca24ffc6b0453780f633e401685368b9701ec67c802d1a3e0a243288d4121ca235429bd01d20f6354213bc3cd0752037486082772252331466086510f2e172c3ca85d10512404429b86ad259618cc016901d20f634f2356c65118a6318495c90e506ba235480e9127086114de29b8cc88c6723549ff8fb71a9914de14492b50ca219ec87288d511a6407483e91950c66438429b4633883e328a29bcc7b18d1107e09c81ed0062471a155c71b12a509de89483a9083e0f3406e90c119d6459c29b82770e2a242c66282890c920aac11d8837207a1fd446a907527fe19dc62f8d730d4e46a465942ab8e2a0b3c375884319b909de20f91670a6e0a24350863111aa236480e903d0fea30348b3841f0c9201bc839869d00f61ccc396867305560c8c13b863318a2078c3b289e3036e32a2319c02d224914de3248d19189e00b414585370d5a1cb431946ad805a14dc324890b0c67349433b92cc8a6f1c544858d250cee1c5c62e8d230cce349a1e6c0dd075214dc1e686a1116914de27584fd1a7a0f368b38632875303741d4863301ba1a84860807b07520ae462a8b02875333ac1e6873321820374a02853710621ab41d44831806a0ea229bc7950a6e20c21d4c07b19a232e465e8c8d198a0ea48ee4831994632f466088d119b11e661ed84888d0b1bbc86e85708a6f00c40f69178879b33ac2e585c30f2a43ca1d4c28904fe340206ecceb19aa1cd406e82b50d810e466708cc082d72c8436d8bae81bb33546758735218203743608c57189e1cd403d8797084210a4217829d02d63184b1c92ef07261a343478fd7079e509c1d4416b989a01ec6248c4f0f321e5c2108429085e1d3c1b4839502d6318c34683cd1752191c331942882d71da41d383cf1735037666a8ceb2182489414e827900f614dc67c839102d6037467e439180f613fc73e40dd80f633bc0258cf10baa172c2e185d1264a33cc33180dd19ea45fc1c88cfe8a6f335467590c1244a0a7413c801f233205ac29b83cd115a20c46b08d290d0a3452418c01f0a6e0f34456842f08520f3c03d8421072a20c468f8d0906d20e9c5cc48319982078c418836911d922b66938d5f1a2635d49fd909711590f36214842f23520f34a1148319a264044681866301b914de6688cc1003e14dc6a58d050d0b4bb441893fa8a6f007c02690ed0fe21fbc81e907d25da1a1468983911ae905ae66a829d19d61cd4860807b0baa1e5c21085cb08521e5421785d10cc258e4977875f0f8a48d41c9868d0d1e15640b5817f1ae20cdc18f85930a6e436c84e8cc9198233446739245194546668cc8cd109da33228ccccd519d61cd48998cd109f23312670c36919c11d867eb866d07261d823bcd2eb0ef2)))) (q (q (ReplayFast.packedGroup 6 0x3b8c76e83a11b3a140c721828d0a6a3a0c41888fd10c63a4433b839f04ee3bb229ac0291dc63b741d08d9d051a0fc476185031c8633942e58e910cfa4a2c3fa88d9227a18c4774871505d23b4438d86e71dd90fc67218edd074236740148ee30a0601341f88ea5051a429434d43f180523b8c33d8e431dba0e846ce81df0a06007467283f11d06010497f8ef10c9a157c48492a3050a397c748806b05250fc60ef90f687433b741d08e830c6e3b0c0148ee30cf60fc43288e430a6a1b2c75288b91126236435586a504fe3a449148eed11af1c6c76848b980523b8c33d8035232a397c94f812f1da2324c71746cb851223f229ac279056214d231bcedd07423a0c1f880291dc6390c31b827905360ac4748929d1d4918de76e83a11d0600a4771803507e2141c31b8ea505122c0a31bc063014604bc0528b0304fe3a44914953920e649f46b9453591fa3a921f8c02907463b8a1d0cedd00523b8c1d083a389fa3b421d0cedd07423b0c283904087434ca47748671054e00d412a835d04a60b3c0148ee30c96390c33d8ed10e3a0e8475280a91de2157c31b925887431c7433d864b19c6078435288d511a6235c29a8fd520fa219436f83bd19261b2c7768e2f222e3a44141915307e20e8421f83a28d5b136c31846578a023b420cfc8e111f101fe27486ac805300a403f8d9d234e198c28588b880ff3b740148e2f1c8601cc023801d03be01fc82c827905660aa475281ff1d060d9c76888b509fe02040cf87f11d8640f4282823d1266195c8f38132a0b338bc0398ed1116a13fc0cf8ec322d61cd477a419f808e02043f7907d21464b4c748914b1dd901fe7218edd03be00740148e2f008e01cc03f8e5f00da01ac7618e9109da22d48b0407f9c863b740ef801d005238bc0238073031a07dc82c827905660a747528e91033e22d403f505980e63b7449c8e831a623a44038827d0a0a480c4d74d319c5e011c039806f1d8619bc45a84ed232d24e600580731dba38bc9428e05023a4b642cc866f026624e2014ce430052019402e806900ce397c6ce8ec31d22074400e8d311d063b748ee84ed20b2422c8504d57a44a3bd2014cedd19ca00a474185291d86451c7488e431aae367400e81df09da4b9482cd2851c0a012c4f8c08102463b42294c04125b100a6721802922ee3a42014cd571b3a09f40148ec30a0a412c2958eed1da241640968e0510663ba44f882b31d4a430c294402980523b44899c6891aae367413e905909d24c8a698cd571b3a09f400f806500d2397c7618d311db941663b08ee31aae367486187611dc6355c6ce913f05663a948c0827d003e012c04287f10fde40f49768ef12266390c7eb850520b144ce3b08ee3227e0acc7528d571b3a007c025827d230202143f787f1207a0d9c11e86571dd21cc48999059a4a23b0a294cd571b3a007c13e804b230202143f8903d25da3bc43f7907d0cc63394673857b21423b0c28285290a4a4164259518183c63b7289fc7611dc6355c6ce827d003e3b74861804b227e1fbc263808523b2381289fc7611dc6355c6ce913f0a0a3b0c8619250a27f1d847718d571b3a09f4861866312a2048c1c18e04a18713fc76e4d5780ba04bc15a92948ec31d8470280b1025a44fc774871d1aae367486184fd1db9430e02e812d007609fc33e86510d522354469903d1faa49447618507014602841588ea520ee46049064d578ec2381409680b1227e3ba438e803b04fe007c28093fd11aa40f403b82cf21851d860748ce323e6367402585010246355c3b051f384fe19f4328805d025e00d48f98ec300b213142738eed061e486476e921111863a948a188fd1cbe390c09c883aa4233b7413f8ec300b219442628eed09ce02749088ea524ba3bd290cc035014602841588ea51dba484613f867d228623f490651f3806a09fc29585071dda20cc8f98ee8a41b390c0f68e5ea3cf479c774520389fe3b425eec4f51da120f63448059083e20f4446826517ba42828f6c28d1b39210675282891d064ca477484db24523bb414d91ef255247b416788d50a6a21028f7cedd0d423ad428684db1da247bc748867d04fe0a0c7418ea5265202a47748c3d1de147be031864f04f248a496b8eed05ea1c6c33b89530d4a381446a88d323fe4074473887d0df6390c36381f31dd23a9417882891d0547ae721841f11a924fe3bc893f1c0a478e5d48e42a3bb0194034866ea3b3077c0ec8e431752397a8e3c3f90f19242e118822f0b7a242a8d6c02109f246b28e1c4f926490726007800b039146fe01992d09067195c864883326d5405e22496bf0f3d16d623095fb0b6a44da646c70b202e32328d9c4630bea59528ccc4611c71463e21e9062a24310f443888731f8a206c7d781d5041d1c7e236871e875f10e41d7405580aa44822a2c59f0a8934e621c8d388b9701ec2e5463380f618ca8bcc2072ac11a9e14686a69083192c420516789e24efa8a3c07b25e90a5e03d8296a25301ec95746bd80621af2651c60b194533ce2408cf29ae311c46b850198bd2406244ec29f1139324e2738c9286df0dbc959456380f64af220ac6650ac50b4616982d08827104c20a51278056502a1d7c3db075d44861419120a24b5294ab44e018c0e4d7216cc45f05b120468228810885b1bfc700415b885a056a806c47d20190dce2258372a1e7) (ReplayFast.packedGroup 6 0x22d45cc807f8fe201de80e88428083136c00e8eb5003e36740108ea50d220134020912d29f2397c0eb88b5232d01068bb8ea5003e367403a84db008101d66728ce7050e3a0c01e92bb2c7e0c1c1bf8fee80833674026801d1d6a008445a91930105007e030803127d60bd400f857902721af426d8509002e046c07e8ec3015638bc029918b0985007e03093eb0d22559c23c8ce50ac63a0c72f92c707a2007c26d85091d86015c0204055a2ee38ba020c01d1d6a130c446901d28d500a645b8ee8803f00c403086912ace0d5c00b842b27d633942b18e831dba007475a82a3014a0c6c00f8ec324463fb498d937a803f12f426f859915fa2e9c11c8b3e803b0074771801f2442367200ec0411d86007c6ce801d0052136c02a8e8300ea01dc447880300fe38bc029818f00be07b435e91ff0236381405680f704424ccc819857b073e02e4748827f048502e60208ec30cf600a426d807f1c5e007c6ce8075003a063c35e811b1da2017c02a8e8303da47fc70280ad231a0bd402986512452313405c418f803e3674020807f031e4a9c748418f8082007c6ce80291dba19bc72f80771126236444a884500ea015474184db1d86007413f888b048622ec752839f1de207cc1c5840881733bb442084c480ff015474180411d86007c6ce80291da201d4328801d007e01743b0812f1d22027c35e922903e6397c7768841084101de03a801f1b3a00a47688edd09b60104761867b003a46546498e5f1c5e04bc35e407580aa3a0c00f8d9d1da20104761807511a641f46498e2f0ec20a6c748407584f2015474186510052136c02090e51d85015600e818f0052136c0208ec30cf63b7402a8e5f232a224c46c8ed11176495c13c8c591dd10156338801f1b3a00a426d80411d8619ec00e803f19ca339c09c805f03da411c05580551d220a5404f825304aa43ac08d90ab06fe10d41e4822b293e38bc17a918c80ab007c6ce8029003a04e40f680551de2193402f84db00823b0c41d827905060fc475240558ada20e2020c01f1b3a469c28380291dc5007e0208ee3003e3a0c02a85291d85015600e80411dc6007c74192f31d4a339401f80551cbe0a5c748828102723b740f18ce709da01dc717806517524c9c70280b9003601d499a87ef0af63f548a9839f039a08b42b3930680ef007c74180411dc6339400e803f00aa397c14b8e910d124bcc7528281250a3814768801b00fd015600e80411dc63b7400f8e8325e63a940f1807319ca06340fe80551d86237c748863300ce24e202ac0411dc6007c2948e82803f007c00e80411dc600fc96c8ec31da20154748827d0d1201fc8998e2e80ab00740208ee31dba00fc96c8ec324e63bc402a8ea5003e0a8472b8e5f03b245dc698905880ab196c00f90ed06d20a1c98a404180823a4414c80290d4201cc28a404180821fd446c82850052136c00e92731de2193498f40418052136c03980411d06456c768876111690106020807700390106142802909b6007475288311d060d8c0208e0505ce4ee4778864d00aa397c5d484db00e622d48c0808686c719f401484db003a1fd446c91c9031d010602584db00810a66037802909b600746728edd1da20d8c77686770e36172c741828b003e1e4c46c87f5110238bc18492d705323a940f1876500ea397c5d48e0486c70d8c1d0c27922450d8e1b185351d490d8e76e801d19ca078c2e5830b1d06408c00f839f2656063e9398ef08053007401f8fd71de20e84014818f1b3a4104741801f25da40f446a836326ee3ba432b863106db1c747684363a0823a0c014801d1fae3bc41d0818f1b3a007c976903d11aa20d447d83690ab2195c31a418f831e007401f806106c63a0c33892fd052a09540bb80a486c73b740c78029074200747eb8ef106d20d8c2ac836d106a40f447d88d5074618d21b6c01d1fae3bc4976802506d90d8e00e818f074200fc9bb8ee906c643241b6d0e11c090d8e00e803f26ee3ba40c783a1207a235463782a5a4523bb20c7cedd074600a4350801d1fae3a4433e8ef10742193401f91c900aa2c0c46a88d91cbe40f43fa818f1b3a017c0f680a1054e04c47418e05004a4bb20c7c3d9003a2c0c76e807303c60ae403a89e525fa38140bb82e721c500a600e8ea500523a0c03bc2a507e100a6752818f00520a6474840299d4a00a40c783a1003a3f5c778864d19c619f41588d9d003e012c76e931f23f6235446988d9207a3f543fa8077047a098c042836306da119415d81d9251900a60c782b10051063e0c78d9d0cae0e84581418f8742007401f889d257e46940f98e911cbe011402e8063014e38bc76181311da238142738c93015a00944d7888d031e45321d0c01d04f20e8475283f11d060a2c13f8d9d113a3a421f8c67111e90e8613c801d007e0a3414482831b3a3a0c74891bf0ce24bf40bb825484ef19ec31b8ec28083131c76840298cae367200ec0291dc6390c6728edd0742367428183f11d8609dc7528637003a3a0c02092ff0b963bc4748864d050a46c200ec0291dc60fc476182771d4a18dc76e83a11b3a140c7218651051600748d88e90803b00a477183a11b3a0a2c32883f11d8609dc75286371c863b74281801d239a01bc14c8e5f22464b5c0248eed06123b4445a90cc8c6f19f433b8e911dda01bc29ac299224509de1f88ec30052)) (q (ReplayFast.packedGroup 6 0xa6c87091f920364b5c717839f021e3b740248e4310fa22243f0807500663a0c83b8ea5236e397c0278fe080eb01848b88017036e0d5c9d34049806215e400b813d0b2d009e00f8ee3003a3ad433e80271d0601241418ea501524ca47788ee91da230f476e404980923ba40138055a6523a0a024c0271d06007c771867d003a3ad432780490d52235480e869f1c0a015476182a7026238fa02ac01d1d6a007c771867d0c9e494c024c01f06da3b8a013c01f1dc609fc02488d5004d012600f8ee3003a3ad40168041a03a41ec7684027803a4a4475a401f803a3ad400f8e910082367402a8077004e3a0c03a8e43010607cc02491a5014e018c0988ec31c0a428c8a292ea8093007c74880271d0601046ce801d1d6a14240248ed0810701d472180271d0601dc0208d9d003e3a4400e8eb51d4a09ec76e80830a123b0c8a1883d1cbd020e0138e83003e3a44752827b00ea390c03b8055008236742bc8ae71cbd01d600f8e91004e3a0c03b80411b3a007475a8edd086221fc83e80830a1201d2041c0551aad009e0138edc80ff49d477640278082367402a92c31d864cc403b801f1d22007475a80831c864bcc985807f1de215ec2cc86590ab6428402f81390d7a22349be901d004d020e0208d9d00aa4b0c7618077003e3a4400e8eb524c6428a013c0271c0901fe752801f1d2201046ce805525863b0c3449331082a114c03b801d1d6a339c9858ef10ab62f9472f919d2666481c6254077803a3ad476e84f11da1015602082b51b39010600e8eb517ba0104752801f1d22007475a8edd00aa01dc721807f1d061994156926480ff012c32e827d0a6d01de02a8edd00823a9400f8e9125e63a0c159872b00fe01dc3918ee880ff0acc330926480ef09f400e8eb50cba012c0108ce519ce3bc42ad9157235a4ac443f8889039e076416782d31faa1fdc3f08e5f1c0a456c11e8139006e046c1ae8181030e0d0c109821505ea0c34182856f04c210d42a6839f0275015677680551dd21b1c00e8eb50caa007c74886831dba0104752804b0042338c03b92f31d0609f403f8ef10ab6455c8d692b110fe22240ec8fd511921f8413182650e7a08f417b952310ba0ec203fc01f1d220104752807725e63a0c77680551dd21b1c00e8eb50caa1a0c03f8739119221fc4218ed080ff0e2cb1c4077803e3a4476e801d1d6a015477486551c863fd4025853704fa3a0c9428e050042077c44487f713e1015676e80411d4a007c748804b003a3ad4010805504f209f474192f305e21cc49c682e91c8638141ae83890aba077c7788575248e2214444880f0fee000c04080c5023627041ff834880ab3b740208ea5003e3a44025801d1d6a015474192f31c8614dc32c8ef107124e3202aceed1da2007c748804b003a3ad439880411d4a0acc34180210ef24b847028e2f05da04b402a942f068501262a08ec28083010400f8e91003a3ad4010804911121fdc9fd8edc80930124741801d1d6a0aa49428e051dba1a7c9008ee919be390a024c0490fe2407402a8ed080eb428c7614055803a210c75a4049803e3a44025801d1d6a0104140802100e61d940418e5f1da224fc45a4041803a2f7475a401f853a007a014c06f2251007e00f8e43003a3ad40148d9d1da213d402a80491d4a342c7418041005645dc9428e2f1c0a011c05680810fe21fec89380c880ab45dc45a40498052367472b8e5f0092007475a84f50082007c721802b01021fc480e92471de2015470292ad10863a0a02ac01d1d6a4bac2518e830ab20e2437740418052367400f8e4303ba07447528e571cbd00a600e8eb5003e390c0158ce50ac6018474193eb05ea00a470291771c5e02b4768811f24523bb402080cb05a63ba465084db0a123f2476140418cba1ffc3fe88e511064dac9758ee909b63282014d1771c5e3b4401480411d86142487040419cbe013c00e8eb519ca158c741865d0d22559c1cf801f1c8612f426e8edd0cde3f82014c02f003a3ad467285631d061974348956700c2007c721932d1d86137476e912b10fe41f48ba82a4803f1a4400e8ce519ce007c2bd80291b3a0184ab3803124463b749f584790cde04e40f686bd26660f1400b8fe31f9a0b1c2e385bd0b9210d405d8213198e0e3c83740299da2007475a8ce500e6008427a80551cbe01240148e8325e618cc9858ea500ce3bc40eb88b50cb202043f8901d094900a602a8e5f003a3ad476884f500e61a446728ce700ea3a948bb8e2f116a00a413883b9076622dc77480411dda3bd48e7919b24b901d600e8eb509ea01fc3b240559da21a4467281391cae01aca7c8ea50c660bd403a8e831dba078c02a801d1d6a13d401080470242313c0428e050fde00dc40091a3002d007e00e8eb5003e4bcc7418ed101724fac96b804500c23b0c6ce84e3098601dc44640b9803a3ad400f92f31d0600b472b8e5f0172367444e81f31dba136c2848ec300ae130c446901d226a3bc4838838b064e103205cc01f25e63a0c02a8ed10053048400e8eb509ea0c2c7768029008351ac38c86ae803f1a4400e8eb51d4a007c6ce804122ee38bc76888b509ea02e403a8951065232841858b011dd21c6477640b9803a3ad427a804700424b5ca7c8ec31cbe075c8cb4041803e36747528ce500823b0c03792d71dba18cc03a8e8322ee007475a8d9d1da2) (q (ReplayFast.packedGroup 6 0xfc62c2945c87bf12dc80c43d1831a33521d0c7a3073e0e821e4c78d00390ee625a84b30016368a1d9c1612b990ec63e2862c8753132c7f243a385660ac428b43a18f1a1dc400e438f86a20fdc9cd4389899605046a1955d0aa2154c394966d0dfe12bc86d4381a16206c41bfc5bf18c50db630285eb0c550d8e172830d81d208a49a7882b0ed2248cb0583078996458cacd43058bd6189a17bc5851b950bc6acd87ab22150bbe3c2859885d321ec56942e589963312155c60b26bd0a9e226909e854b1834aa242a388c60aec21d8d0085433da46f882811e850a7e2f6902d0aed0a6e232933e853316ac9c183a9122e16dc4378d1e852f10fca48954a852b0a541ef83e317410a564ea83db13bd0a4e034904a811309ec04442778c3e17d42fb8ac484e716142c08e6484cf04c4131c2c7017509861cc933103fd094e1298dc504fa3c22129c27b0502369a0c0c0170302061c069967c843b115c10e4251869a4d2211ec87910de21c448d84630bea177c689806e845b016413390a2845714fc9e642199cca39a42c08e66842b085c10c8419042716f411941e38bd646820eec4391b71075e03e9410831f36bc7988f1104fa37320accee504fe3a4a09ecd692aae3c141428f1e81fb1b6c39040f788da362a066c46d0bbe362a064c7e9100a04a205cc5f719c102a629f8cec8107177c9a993828103114c77f407f8bd242c203bc18d2bed01d6489891910b221ec9c5406f8bbe31e2024cfc5123658ac9b9945c808f38c467e8e0680834aa401e85748057159c25893e6805340ac8194021a036382200dc24729a5001e1e483c50869000e66582a92586000c6ca852900523aac0038e8925e64c2c0258e991d9e0a048e18ec6800f0aa47558e3b19964b0c0018d9500523a24025800725fe3b1c76781df005646b2003d2c31b2a332c00180291d12012c71d8e9903ba0a040244003807a38ec2948eab258636549428dfd00363b1c02384f90042077c2ae8ecf0aea44d4744887f11062214444804b0ffa203c3fb80810082001c03792851bfa1994001835d04a20b3c066406f818a59045d58247168501267638eab008e46b4767404785523aac76392c3008e00847444047a58636540258eab1d8e4c2c71d855d09f21a3c02388890fee00ac8de40478cca4b048b68eca8043365401084f9250a332c037863322ee38ec71385550aba077c02380810fe2407496088b71d9500ae13c868f005501063e780bf02b100ae33286bb0e6a3b4a013c135009e1f3a00fc04f015a48ba00ec01f1dc6007475a802709e63b42013c01d1d6a007c771802b1b3a3b4401387f1203a19d2013c0491d4a007c00e802b004e14447688eb51b3a008402080748093007c00e802b1d6a36740108ee30092235480e8cfa8093007c00e80491d6a01049268ee280ab31c4119402b8082007475a801f1dc6193c02a8ee91da21c7403b86a91a22484c46a802b005a381480e8e431d060b9c25093b91de2156c76e4077803e3b8c33e8677054a3a4202ad3291d06015477692291d22007c771867d003a3ad4016804100ee3bc462e8edc80ef1c9c36686670dc9015600e8eb526523a0c0168041003e3b8c327867700aa1aa446a88d3203a40f483e88e704760b3c76892131c0a00bc09892932c5a38bc8ba908f1d863a4434e829b2ace4a6c76e827308f2317489582f51de2390c37d866703e6107c36286470e8a0f4202ac01f11ae3b8a020c0411dd2015403b8d9c80ab01547488279003e3b8c6728ce7051a0a2c75280831d0501de013801f1dc600748f74055803e3b8c142827f00aa3672020c027003a007c77180411d220a1403b4041804e007400f8ee300823a0c1458077a3de3672020c02700ee09e400e8eb5003e3b8c3278ce50082448c77686770e2e0a4c01c8e0524d61a7a03bc01f1dc63a9442091ec808309e400f8ee3003a3ad46728ce70022002c033806100de38bc6ce8ec3051a3a94172804105ce0b74702869700fe1a7a020c2e5049e094c1bc863b0c7a20b413882cd11ed009e0138d9d008201dc76840838cd60ba49c98251001a002c1c08379122220b432082cd11ee09ba03bc01f1dc60a2c74182851d2209e403b871b0e3a3bb477483a100164e4a03bc0771d86007c771801d1d6a0084253808311a901de00f8ee3051a3a94024828b1d060a147488279003a3ad43278ce519ce01bc96e83a105de3bb41558e048083007475a801f1dc6193c03b80a91d86010431b86aa8083007475a80271b3a008400f8ee300822352054c01d1d6a009c6ce801f0aae3b8a03bc0271b3a007c771801d1d6a02a403b85571d8502a6768801d1d6a009c6ce8021003e3b8c3f88083a03a41ea03bced11d4a007475a80271b3a008400f80759dc6193c44086a71c5e397c2958eed0cee1c6c355895311aa381480e8edd1fea478a024c01f04ee3b8a013c02700ea2c0a013c075003e3b8c0248ec30cf6009c748801d1d6a0a5414f8e831d4a01dc9d588fd23d501de72f8057003e3b8c00e913b1d6901d676e80271d22007c77180751d060a24752889d1c8648a477680491d8619ec00e8eb510fa21fc83e919522ea397c71781f120c101d60248ec3004e3a44019801f1dc6007475a922921c223347768e051c5e3b4438d889e8093009c74890730af61a74a9c8061003a3ad400f8ee30c9e) (ReplayFast.packedGroup 6 0x22dc7f888ba916f177c469923d116a159430e8949117a246c4cb8fc5116e1da4265962b273221060c6884091a722d441ac9970bea1874463887b12f624ec7d68972844b115c112821b044a03a430987c70142234c41a88cf8dde3bcc4c6875712d50896112806908ae518446748e18f8e3b7a469c4cb044b028411288d311ae51b40bd88dfa3e2441246bc6130f8e5a9476f48358142177cb5288350aca187445e8fc512921044a10897c919b265c629897a844b03a422b88cd11a60894a3685ed02e205ec882821f21ba034c4028598844b0284112860b194e3f640d888df0eca15442a9859901a61e2c62488e0844b15944a488d70ed216640c68225105326344128fcb1051237e65385bf0439235e9a7899691a7028422b88d311ae0194a3048d78a960502466c4db0c261f1c050857b11ae034c06d88cd11be058c402856691c318ec34684bb0a25237ea4288cf8c261f1c05088ce91af4e5464588d38c261f1c467cedf116b22d44c648cd975253c47628e6100ba019c6cf8e930d12428448388951d4e1fdc1c3915b1d0922ee4b58c69131922e61a883d6916f265c629911512bd22d62d5893a8e431c84150489f997a1882408d4711021227603d957e9117118c2368b629103034c4404889ac8e0e6a442d0db0aa646ac0a042998a76301a0a8c1510531220e2e7959a9103036c9ef487f8a762f8243ec5c10175210e43d838c8f3310e43cc4805836a20123ffc6070bea3114b58861f117a1bc407494630b9e4bea3fec21f0fd7034ca7e436393f216ac61740a1984e1fac3fe80a10ffe177cad383628fff115c3ff85db0bba087424880d3182a152c43e902c8fff115c43f81870c0e088441d9463099622f4b49827681431ff43f5846f0c261ffca4295a72d42177c3a08f3f05b64fb43b486f1031a03a48eb84d70996210c0508d768fff177c22b87ff10ff152c2f6816902f612440c0887d89ae20ee3038141278a164a3ffc1871076599c45e47fd8ffa177c3ff48418de2475a3ffc7eb10821d941b1c46f0bee08843ff88bd04ee0d8cb4947ff8c0e17dca318c8f0b7e154c26b87fe90c716643b4934f01d25572420c4570436184c3e38841284203a4421cedf05ca5a9a0c3c4570b7e154c10e849101b6061a420c8251f9620f65f39383173d1fae3f58ab28fdf3fc454547eb885220f43f588410fde210a42ec43f0bbe36e2421d3db080e184c3e38ea713aa0f8c5cd4841907a4f6c3f5861306ba101c1ae87c70dde3a9c77983e90fe120f65ff883d0853115c0b4817b21b610a241ec83d0fde2e8241ec7eb2d4231a45f9483b8bea5a8430e48398bba2ab241ad3d5036220d23f5c7eb156520d629a816f0ace4e521d6c25b075920c69b491d3200120b63ab8a9490534e0c4b548058356005a401d0e7036a350a3ffc01701a608723fec7651fd2058c9ca85bf01a6005c3fdc1b50b2d1fc63ab89f2885305ec21447ef8a6a569cadc90db037e4f7c85586aa8a8314d42a047ed87b6253a3f5c7650fd34f4c21193d503620434ae683b3274d1f8622b8eb28f3f4f4c21181b120fe56e23cbcc7b01e220a23c9d6e31dbd072e1a883f722f24f5c0d7847b0396504a135c20707ea09041a88eff1ffe09acab895f88f1f30d49a68bd68ef310fc1b593e8845f05bc64c410b86d62f2202ac47f0582115c3b28055045e042c90295bd1f9901560d3816100a91abe23186ae8ecb115cb3d43bd9f820ef23b0d0e9119d1d1606985bf2b9a48140a1473d976e1d5c61447398f7a4eba31cc7ed0c711cc62408d168e4f42449ec4721851a36fa38ccc850e32574238dc5f70fd631ea38cc6652b3d1c5e0b781f88df71b6c5a246e782da036c9cf46e587d22eda36cc79720a11b2e0a791648d8b11f43dd952e8d7b115c65946af88be2e42355c51f2b751aa645f88c706d6444a353d4b50f1d1a96ad280968d3f0f8ca53469d8bbe11845698c79291221c432986d9123631fc9cc873b0cfe232a0cfc3bd033e1d62174c2e9118d1a6e224846f0bbe187c82f88bd117e246c7e5945d1dee1e7c39d867f0ca61b6446540b9887e02e234bcff720b519ee12d8f308ceb4e84137806b247d19ae23f8cdd0466069c085465d9fe63faca2b4213ab4e3fa49ca816f0b7e034c90282130846050cae6465bac1e245a32cc4631f7e4dfa32bc44b1b71195602780f30c9f206c22585e72b6e084409a8023259d0106127933b008109a61a883f504d108f611e8ad28a9b15d42a696388c9b3cb4b3c464188fa1e1429b463d8cc6314231bc47d2bb518d638490b28c67152cb334631887a06742fd8cee8b971e1467940b5816a005a29bc60d0a6d08de30593df046d16de43895fa8b37347430f459789ae05022bcc21b08324f4a2bbc6db202d15b683a821a8acf02c40fb9527005e005a2b1c16f02c64e5479681b50abb022c0fb43078f4a1e9c3b486f1060d10a6305854b0bda08141188fcd13c64f7c21491b48aaf115c9ab45238f0a5524291859c8a83569c86d45378f6a1ee438187cc8a6b154c0dd8167246d14a60d481b31e59144648584c7820247f2262c475299508be23f810b045d12ce08093d08963114465944af8bbe1872253c45108ea32b2252c0631b46166a251c0632415128623a8213248110c63df862c8843443c2958af2883f3f2c40d95b71a4a3f7220ac5ff2261)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5340e780710af6177c26984db09964214026839f036e41b463185531dbe3b147308057000a130c4318891073a068c7228189006e02547038d9f02462fbc08e96b0800b001402b8812809b421426984cb029a01c42bd808518c6154c76f8ec5009a10143a541ab98c615442658599035623cc6a141ab98c615442e985d10b9e16fc8878885012a148a042c4cb0bbe15ec0c681ab03623b7c762804d080a3a9c3a38347204a239c41f8bdf0ffe2f0a026c4db039e09e404e8d9f009a130c44a87f7010a46f400c81891c891d2e0fe81f9012a062212bc3db0e9505360388613030a095c3f6814d0f963912401c53f15810dbe80e903d248e0dbc75b93071d091fb630987ed27b6095c2ef87cb1dbe0d8cb5096b90ffe14fc60985ab13d11ff606f806500be011a3f6c2570c261f8620381872a791be6695801684af184c12b46e18f5614c20a6c927128624dc0a689688d07198c25d463d8f2a0b0480845238996566ca9a863d0a2901c6038898889a7184c68e8d5287830f043f6894c87830f9c1f08966852b101c0c38e9a84af1f340e1422f8bee5aba112cad714ea316c5864181830e101c74c4169ad263a620afc6090a4501c6038860908ae057c2f6817b02d251b40b89105044a12ac10f80d3100a44c49af90df09a61ff20b4c07102be17b40bd87a308ae184c2bd948502d2124410e8181008a135c0e187cd0e2a1c0caaf8407030e3a8474b86810992223c47586f90d8e0bb474f41c3a0da235c0c3c8b5052a2f0a0afc0710c121b8411785df02be333418e81870e06557c0e196a72d260f0412b8c470c3e17dc55541c38996200a0c3c07102be05bc117845711bd057e2ef822f0dc201c4b5087e102be5ae418e81870bee1c0caaf88b5188e187cb4984cb18c6070c298415f8fc21b84b50822f00e2057caaf88b482bf20a4038822f02be120c3f086ef0e2a1e8c30994d70e06557c29b954f080e1dec3c0842d0c921a0cb4983890996220485d821c8d073d747ac8f5b1e4e1b1c34186f911d2221c3a98751176920a6117941100e11f8611780710e06345c03e88d30f6233d421183d90ef64e1c21695950e6d0f062d48b8b046f02e455c422f80e2184c3e6906d046e3334a2585df078223dc1178a871a5e3464371c82d1571144e15c93070a2508be37086130f9a08dc038944b199a177c1e088f70dc60d1c0b78e4f07b209e4120822f0fc239f488c86610cda3e6c7bd84f725691b8e11b86130f9a01c4a258ccd0bbe0f0447b8f5f08020d1a1e0caa5085217dc30f88bd1f8a31ec5ba423780e2184c3e6906d0dc25a8437182372d7202e4a2588b8846f01c430987cd20da1b84b5086e3116a120c073941b0ef6535c628954f1172117c68c806f0e9e1b5429a8249046e0f02371c6e12d421b8cb5c85f70bbe239c623861e8dc71b8403886130f9a41b424180e728361deca6b8c512a9e239c46b8535046e3d7c124835d0c920b3c2058e7d1e7a387c012823f208609e415982b11f364c5c6f346e180e2115c41486e107b21b8c45d831d0bbe2424aaf88fd156610440788b6b07b62d82485c87b20d22a2a484c5df16ea241c30e85f7153d241e45e8fc518f62a9247ec07d1a2e05bc880842305c522ee41480710c261f3445d944b1da623de29f88f68dc71b84414807111f20c74371955f11fa22d614a88b491fb01f476f46e38bbe1b8caaf8d17065e116c3a393ed01e22dba47cc6131aa6239e29f8c228dc320a43708c470bbe18742fb8ab291af41b4b3b46e191ae1bbc30985650dc23bcc3e68ea300e2557c2028ecf10fe1adc04e96528dc3235c2b286ef00e2184c3708ea30f9a557c20348d7905201c422b88d702de239c46f8c6d0c26512c47bcb8301722ac2473c8d702de01c422b88bb11bf01f43818d17220233d4211877b085a09246d8839a91af01c446988bb18da308a469c07d2abe554c75348bb8c261f342148ed2916b276c1f48b9a905320a40388ccd106b2ec44f58151182920a65f68071199a120c3098535105222d4a6b85371a2e553c3bd87cd01ce314411b82490bbe22e422f9489106a01ba45ccb6b07c6273a45ac071105214d45f684830c2631b4a6b85371a2e553c3bd87cd0bbe2f6c073845d18a208dc124829726e220d63a786d5078120a6241860908ae55243c2923d04d60704392d11711711b8e4ef8ba102a22fca370d06d080e3db22b2cba10eae2fca11bc0d301b6436c11b44298a7e2faa1e0c45728e60bcc91682c329be0ac486b94f082bf120c37086e3199e42cc392949a8143118c45e9519118d01c6038815f02f60284112c8df28d902860af8071044a02842ef82fb078248f42b294850c3a231c43d897b129224ec8cc896a87830bec2ef883482bf01c405088d680e3089422b88290bda05ec214946d02e24414336821f01a6201403890dd2c2e057c9d387ea80e305ec22b85ed02e2087c0698805220a058c3fe875b1892134c0af8071078207ea214c82902f617b4050845708521594a42816909220604269897b129224ec4b584611c7221c46478996885310a4414c2250142081445a93d51292265c46988290996265c64488ba9053265c0c688292c55234e2658225040a028445a93d511761da40af91910ff922ee4a4910d031a218a3fec45702de058c3fe48b78b7e4b1245ac6130bbe22d44699543132e) (ReplayFast.packedGroup 6 0xccc24d8607103a1b0414a92d70986186e2ef8adb0e3629ea30ac32b000515462a8878a8ae300d401885708b3b017c031935e82bf181c2ea85310a5e476c2ce815f0f0e08922eac4cb23d1174635a84ba852b181c298852f22c6147434990a8850f181caf2425384a60a1c14a85d104f636cc2ad8dbc8ba336b42ad8da4850f0a1c1408f031dfa156c77c42539e0e1744129827d1b8117467978f290ab63c922e5c4d50d1656622d8ce510b620a0caba45b19d0209ec7464523806a3602150c2a10e4237341428f3089a339f4268828904f63cea268cf5704fe3c9a261cec91d320a0c74444c1a1f6360c6c781e11b2d0f06639800286b705a41ad43af8c7649ba0c5c8251f8a206c7e588bd03150e7674c8d9505023a221c4c1ab0e3631ac11743639a0e3b6c2b08eac86b7177c0d5871b15a90d5610488aa85f717dc30d8c7a852b094c6db42258d9e1c4a0d5ca7d14de35b453c414b8bbe05a40d5814b044908b62e8835b0869070e2ea959b01b906fe16186aa837714fc5c141ab844a26b40a88ace8297052c4d98d6d136d05a629f8b068297054456f8d6d15c504660c384071c4501c628184f71b9d000e0018bec80b3112c48f92c91245000e00189888053132c6a1400391f20c7403881190006016447c814b075e118c2fa8029278e0c1c48589248297181c229870300fa345c67a9549065e1ec4211877b085a09243ae839b072a05dc20541198006016447c823527b6184c0eb87c70c16152c2bd81190052136c2658c6322163b140dd81bf2382014c74988930d1223640a5875d0eb6591c37f8e0109a212b486d414b89b61c542298ef324b23b9435886b70f16102c1aa8cbb2c5e1be208cc54b08a605dc0b181b127a6441cadc82ab0846091c34c88888053184c01441138c26512a064c46308ba2a7202cc11300b21a5c559405982320c740d5811300b24f6c21e8f2b091d01669ed81ab1e56184c3e381130bc221cc40d8ae5018602fc7d8887910de3f2c08c80710af603240b4814b0a76070c08f84cb1c623b1419793a100a63a4c44680590fa506ae08c81d70005032660b85f50c3e2dfc06481c2823308d408c41698c42157c6994119822610f40d5822d022610f408c848f0253118c22f8b968233044c2f0843d000621cc40d8ae51f620a5408c81690252047c6dc4295887a178468e82719b72309a0d5c113087a06ac116c8c710f635245c241aba7b6044c21e81ab091e072e22e845f16d506ae88780e902263334094c87310363ec443b880711ce1884563812882d3305c0a789ec829b0c1c04241198996081c22981b1194e06ac2df85d106a248f40e590c11109044e0388a5881930c1c7de9068810b29442d48a5e803318242e54005977a130c617400393120014001822d003204640428a9f278e2fba042c005000608b400c81190c2601c42a58c6309961f1c3fe831d0c0e0ebc873883b0de228048d98a90803308b4001854b0c0e132c2c98c63000a136c2ac831d194e07048e084d3080e061c743814d1d2e428c00c84ad111a485474a4003800625ec00180c9000a177c43f831d154a2dd42fb89070c3d000e0388085000603242ef89490bee187445f88c710f625143bc896a810b000cb498ec680072624309800300531f1cb498ed280072624002831d0192177c5d8800308720214769400380e20014aaf84c10e061e8c064822d176210e40428ecd00061dec3c09387065e3b2c13884051d123a643a383e707b61bf4b584003aabe1c0c2a5860722620a942c980290832109407490af23be410400140858c2a565c29d808480075ac40018eab1d9213dc5554029836a152c303853323ea147c40280290ae200d401d855481932fb40b480c9045a152c30987c70bbe134c88381130ed223320b4c607045a044c17d81b126be135c26a854b220e032400286130f8e05a4064822d0a96044c17d91070ed2001418e80711e5625144b58d5b132d044e064822d0a96001430386130f8e134c0d8910726be135426b811302d348f43bf810d0a5610b49c3902b0e6e36c4b1e41138a96441c3b4831d065e0e72064cbed000a443c086811301d208b4aaf80c9052a40ac197840503fe01cc4c49693113d0326002870329361da4038910f021a044c11685df2abe0c7419780c90782101417d902b03fe545c01a8f190ae903265d8832f080a05a42ef836301d240ac0ff80732a2e00d42ba874f2912032422f959686c7289451e838914210c3626596b906c617dc230830d1989134e9ed8407030e3a9a261d63b14d908b60388c151762594452c41c38532070c11641198e06566c28f84cb0a62350c032831d023113062038169830e05a21d7c3af0d2e2ad21d7ca27017228121cec5df073a17d49c28923124a21bc43d822d0c3d0e765d98b8717a22c2c1c4c25b075d0c4e96d848e845b41a4acb41c38bea177c43c886f0c3e14ec525844b25b630020a6c4cb0c0e0e249ef810d1a5502166708aa8800b15ec00285590a96421404281cf00ae136c2658c63036e3b7c76285b100a502162a5861303861f8402b84cb1d8a136c1cf910b18c60f2c7498689045a453417a8279068d014e26190a30982014c74986811c620c4c7774005800a421446740579a3a3b4a026c04d00ae138465a40579d7a13ec6c9404d9d523abc2778d90806f00d401f81f6800b)) (q (ReplayFast.packedGroup 6 0x2bd4018847527b61274204813b2b36458c34681688277000c029805700ba0cac04f8af504860094b3893db274204ec2c6833302b2052a0b4c78b2c8e52b202bc057000605a4029917728ca2bd40748025048616340d041698006015ca32805301d20094121858d06660cac0b4817b07f24e847728d9f050a3a4a0bdc6070d9e0a8202bc05301d2000c01282430b1a015c8bb817b15ea0686199832b19d2367c74981690502325475382dd2c7e125478b416982d20e220bdc00306660cac02b805322ee0094121858d089e11d409d93db050e127420482470296239c67c8d94829728340a540578006090c199965300ad04ee85693db0a821022076c80518c5014e0018333004a090c29884cb00ad0096012852b0486000c227832b00a6519457a80ed0d560174849942d218e04ec0bd92650e46501a0bdc3330c0e1434b3590d3228212ec2a59097178e164a09dc3f907fe12540f8813a81db000c199832b004a14ac14a80ec80a7000c19583330486113c029817b2ad643420bdc02500060cac295817b014f029c02e8f0a82f70094295817a80a70094001832b222e0ccc295805321a205ec02e96710bbe239ca62814a82f71454001833301db090c02b405380061254012832b222e0ccc3038243089e41b43da8053081209240bd8723230e03b402e88c3118a00c48f040ed992a03b20bdc24300060cac19980ed02b3239ca6240ed82d23b4a06dc5ab1829014e23b8634808b03b407587da804b000c012946506660cac02290d324ca05ec02982e701be448c06d405380a6000c1958333008a434c932802528ca090c2278d891c0e015c718955b023a132c0d586c31b3d014e001832b06660114869926522820094029844f05e61b3484d88d10e261a4c0ac8d091aba16c20bdc00306560ccc02290d324ca450401294650486113c373821b1b121d7caad911104aa036a022c607000600940298243089e1e5423b906d0f6a1c243bd8ccf008a05ec0d093a319d242d20bdd397048641b400184770666113c0bd824b04922014674813b00ad05ee9cb824320da000c23b8333089e0bcc334849d274633a402b81ef027708b4631404586660cac22782050dce086c21a93a3037e2014116813b0dde318c9cf86c1096a0b9c1768672803702ec00d82f2804b000c199832b004a434c932804502f60b9c06f95a3224634240ac417b80060cac199802521a649940bd847508e21254aad81ab80060ccc19582431d4e015c7188ee51d26381c2658283023e06aa0bdc00306660094869832b0486113c0bd849d19d238c470390f304aa04740198d9e82f7000c199802500a6113c21982f282b3177c0a5c1690df90116001832b0666009486992650c0e207402284712ab61e0417380da808b000c303881d06560ccc01290d324ca014c121804505ce036cadf92d70a3a14ba06dc00306660cac1218e8500ae0564265816903550116303881d040a0cac19990d324ca113c02282f300f610d40a580db2ab64b5c1e383c50e95052e47a939e81b7081403d8435272e434c06d889d0036087c26b91e881b709540bd80330542052a022c3330865009630380030656090c227847720da1ed44188709199e0114a1b8249004a000c19580df2b460ccc1218c73192a186a012c2430e12181c00184770f6a333c227832b20da50dc124864906ba000c1998024808b090c001847720da0cac418879500a60ccc22782cf0af6081421a878101b6034c11f96c1008a135c24e82051ac20dec1be94851d8a015c77986891c8a132426d836f111908fe001832b048641b423b844f286d014e212805305be0b0c215823e83df07c40f78043100908fe12180030666113c24e8e0700ae38c408e8d9f03e607c49d38c4880a70b7417082df058a000c199832b04860f041ad835d00a6434c38992650d2635c477580250c963b92029c35d05ba0b7c162842500060ccc121906d21661924012c2cf0af6381c7428057004a136c265823f1d8a20bc83e80528f03000c19982432026175402b43c1aab641b4adf435b85ba000c199832b04861e04869926507823a140ac835a8c3705a430d4781884a000c1958243089e41b4a1b477f86d23922121c0030632090a0d5c5df03551de681581fe8713177c1c4474baab6475c973912321a64c42177d2d72ab606dc177472185c635aa37fc467045d1bf658b8b151ada2b6a0d5ce370c3e22f47e2891b03561c6c56e925f2c564e643b488408d0310ac0a190aa8c2b1824aa442958a2a143c33190828487000c19982950dfa017430a86ff0d02132c30380030936090c3a5946521ce239c26193210e411d2e02e86ff2ce2239c390ce892cde3a62121c00309360a5437e805d00e6185437f80e90d02132c30384db0af61c84a3290e702d23ae4744889f1d32090c8bf839f216e0072390c05d00e603a426d809f2ce200d401881691bf2227a37fc60727424f6c36746fd8006125c34086150c261be43e1429580060ccc34084cb05291be626586070a2a54d4ace917a81c34c1c07046cfa5ae445c03390e68d8700cc1ff8d5d04aa1ac631f86c28d575634a3280a68d0318540018333092e126c34086b12b1a1aac19986c109363a647648d951d8e0a348a746b18c0e1b0400194652b524f6c053826f2ba24274b778ec68d031a04355c00306663472340c6150006) (q (ReplayFast.packedGroup 6 0xf940f441c180fa08d40e041e1930e4f0c5a441c19566070400181e10bee308c4c480a916950efe52c934b17610e7611a807c87131c4497d437b88f2427a0f0c32700f9076e21e81e109a64fa440c81db18ad07867d8843d09a607849f4435b865201f2186c43b13f50be678783eb21dd0bb653d823915050a6e18d807c83830c9403e415f89363d120a8c18d22c9049e236968680fb2e142ef89eb024e01f40af829b0c0e26240a885ab182a1484253871b156505464c489810006070423b815118460a1e29f865b0dd905463038b4914fe14fc40e84a701d22d0c14393cb02a202f40bc8b208537057c093800313122d2c6118255a8f6296211fc923060d057e03e812702be574c0e0cc270c0e07044c4823f0b560d6c60a93c7094e2aca11fc449057611b42fa86070af6445430e8f3f085e22f445f86f50dee1b747e2884f1f9605f468a874f0e762acc23a881d094e03a4143889b11461ddc41a829b2bea0ff4584415f80fa049c0af41c180062d2a0afc0032ba62624613846d169629642fa93cf27860d6c12a8818824f2e142ef807d10a22acc4f5807d0382308c23585f7024e16ac1ad8c15212e063411388251f961bb41988b4a824f07046119243024e0634b4c80e903823b1c29c8bcf02be3012117c5e114b107beae98a6c83a70634b0e4077899601da0e0c33d00f905a63518b7c8253434c91a407792363f1430390292c5651742e7807681b709e49d0849b073901f606d807d17da27ac1ad8d2d1565036e2ef81d3184e01f40e98bed02d22aca03ec1d300fa07bc30987c7047e302c5f681d3025227ac265822f0382425c2ef8c2701b605043788882845f2fb421f81d3025253fc24688711236309c2fa830683a7184c3208bed045e0a444f58ab3179e4134a24411983a6390203ec11917da01f44f5843f0bbe2acc17c8c050b5e43c208cd3db13d62fb4a7f811913d62fb403e8a59061a07bc1bd8299020e48f4176437b904e0d6e2d78c0485db184c3e3833b17a22e1caac840b0cf62c2a08ccbed13d62964176807d17da04a44f5843f091a349c438891b182a152c885876918fe309a03ec9eb061a2fb421f85df2abe04640e58a5929fe123467f807d0bee134c68d407d8e062a449b8807d0daa3a9c39b82b308150c364f58bed03de0d6c186837b077e0e241e0437b86b60c3417c8bec861b07bc1868bed06b60a4430989eb087e1904a7f848d10e23f141b79097031a3ebc559436f94b2349c60a435b93d6177c5f681ef06b648f48878535077e0f042fa837b06dd14d61ad910f0049149652b853914950a6614c898a84d7114c135452191ce262228ec4670c61135e007864c876705b41d944d38bc2448204fc09f2ab513261ff87168987167c65442a788e20a9a1d0c57b074112962d18d588193118406444958006306a219c50709490abe15792c2881310f4694440788c233ba1e3c44b25b50f1622e8d5e8783301c29c8c24877f2de429c8b82871317d41b785390b5e2ac4a0c8a5686f714e42d78bcd14ae0f8c21e935486df300c525843d0cb10d6e08381be861b301429c8c2285f32acc2ef8169184d0bb69ed94fe804b5494012869318190a4622f8461151509c622f846308c22a3212ac91b060d05a62318169278e0c3206dc0db1e7d092e2f0843d1a3508beb4481bf0233184c3208255023250420b4d3ed1e7e03a40b441ef83de2e12116c5e1144507be2ef82ed0bbe09c423581ef04964f0430f88bd1f8a089c0c6822f01d21c6c1168bff20be35e437882f90ed225ec8eb8e8906764b5a116c24b0459057e265927702bd092e12582910bee11841ad85df0c3e22f44638fc510f6089c0c689cf2892118471c824d07b22dac31b8b6086b7177c12582ed852217dc30f82e1a8be231a148c1ef1565092e309864104e2177c125427183de2a92125c5f70c3e22f47e289df20d62f0a0f7c1ef04965a2421f85df04e10956241810704a90a061cd86d528ed092e1258b7484ab1c0c85382a4849707bc2ef8613020e48f4b4487c717fe11b482f86f11c6614c481182f91e7907be9ed81ee8487117cafd423f843e134a116cbfb1ada2ffa112c43b121d087e3058535043e035406784c727be08c210fc60b0a6a05e428893df098e06aa0bcc45502f2085a0f7c1191da5070e611823d184d06fe001834483573f34212887d13c5068629086d28303111487f41198006184c1a287ad00060cfc13c83450e6a1cb43998187080e068408c80e303023a7474f8ea11bf6192c41981ab052239e208cc60700060d1439681a121763eac203818702320cfc13c87350c2652e43e38419054a5004667864903573a7474c8ea12b963a1a0d0c407030e000c19f8279068a1cd439687330e2a068407181811d3a3a7c7508dfb0cee20cc9098e7921c63a520d0c1190a4a000c1a2872d0386081486288348233000c1a286130f5a000c1a2872d0a62408ca928187080e04647438e991d420be4acb896082f71a3c2c941698de254920acc49b0985052e2c981b72b0104ee2388d0e8007000c4c4409fa5ae47541df859880af00d425d40538de6325a012c4cb24ee132c30395250baa476c112400380060c6401240318aa21662012c00306560094303805300ae1aac02e84cb00625194873403180060cac02980570d56132c02e802504861634227809f2ce2) (ReplayFast.packedGroup 6 0xd3489c822485474b5c0748cc884d70f6c1a682a284973f4c9c241eb86a20e6a0e1cf751f2213e46f041bd881a0dec20541958a2e1a3c2874179826a162a0a3c3d9049903be10284570c7902de05b8019183603bc5e785df0ce6231c43d8fad17d903be0bc81e108ee00640dc80b70f2a06f4103861101de443c8a495a9294a072499394d3273e0bac89240ef94b2078405b81790372006460d81bd01de177c33988bf1f963f743a794170daa206cadb8145281e02f40a3922d1f65051e2d385df0ce6230440b8989032a2c22077c5df0ce622fc7e5881b0b4e17cc1ae8a3912de080493c93cf281e56dca0b8fdd164e02f405f80c3028a051c36a86530e9e0c649168b6715d201e40e1880b01de00243ef95d311f62f343ac86d70a8e146c45041c38a7e075c5e641b982f202dc0f08795003206e40e18c1b077e120c308864d2292443c6a295a9294a0724b6181e98c960b320dcc0b70032070c60d81e9037253fc5f641b98b4e17cc0dc41e9816e2f3a0e1c851037b177c00c80b71836169c5e79243156505e61e0801903d6306c0f081c30c22129c0bc41b997da11741258a5882f312c45d840b7816e06f40f483eb0bbe00640f08c1b0ce6231c43d84550f2a312c17482c70b5651e458440b7837a07a41f585df003202dc0f08179183619cc45f8fcb06a2081423e879503ae14d413591e482f34524259910f03723cb40bc84c687d702dc1e0c01918362fb42d385f3176212bc1f48c4685d341a45c240b783c207a430881bd040a1e548878451094e20d41a883f3054e02dc31a963502f107a61e081c3037a08140f0879500320ba40f48aaf153e177c5588673117e231c7e5887b0dda41a43f78a7e83d30f0400c8c1b0bbe07a466c43c195660ba42cc83c1117a3f14a1e846b117e3f2c25243c18bbe19ca174c3eb03850b5e36d86ed21d20b5a0f4c46117d9070e2ef801905d2306c0e18673117a22fc4638fc51f9621ec25086ed07822a4454f8a7f20d207a418d8a88878319cc45e8fc503c2184ca2583c08387306c2ef8673117e3f2c55981c3094b308c5c286ed06322d2a174c01905d2306c1dfc5df077d0ba6ae981e0837b29642ef801903c2306c33982e903d6129445f81bd117e3f2c5a58ff3184514d65f586ed166512960f582e903ae07820dec351037a114c12042e98bbe00641748c1b077f19cc45e8fc5077d128655882cb17d50fae31b81e087830b2c0e18b6e877f2fb41658ab285d3177c00c8c1b0ce622fc0f58a59073e1a4a0f5c5df00320efc60d41e183c2309a0f4c5a71a720fa4636894683c3177c17481eb0032184c60d8673117a246c9a281e103d21f2434e8673117a246c2d388bf1f96308c6b786ed047a2ccc5b783c1094107a600c81eb05d2306c33988bd12364d140f48bdb1ade08d45b341e983c20ba40f58019183619cc4608817117e3f2c45e891b0b4e184c2528d6f0dda1a2429a86ed03d208d458c41e986560c645af896115aa01e41f581e88d130cc434444a58c2612945d7853587e63592252c47508a212946598c1283c300640f582e9183619cc45e891b268a22fc0f085350d3b2efc11e8bcc8a6b3f2c40d8207184635bc376823d148214d45b78b3306a23fc4229807b0481078600c81eb183619cc45e891b268a22fc7e581e114722f347f98d6f164e0c645b341e183d6006460d869d0ce622fc7e588bd123607846b786ed0ce622fc1df844d07e60d445a5831926b6288a0f0c81b14ae07849a5844f187e2eba34ec673117e3f2c45e891b0662308c6b786ed0d130c9458c42e98bbe1a242cc41eb8bbe07aa117c243169507ae61381eb0032306c2d38e5483d7309c11782e90032306c3398551117a246c5598bed268a2f3c19e81ea8963129460a44a1894220f2174c019183619cc45e891b268a2f3c00c8c1b0aa22acc23d8bed096220d2117c22f00321a7460d82e9184d1a76117869c8d4b0e845e746a3889a343a2d7c46d222a21b43b5876d0b5d1a7e4b780c5164d1a762cc83bf17da296433988bf117a246c61393450d27113461f8bce8a6b14d452043bf8ce622fc40d83be8d131544559467b820e33548fa8531294a510c03694f08cef08e46fb46738be632e2326c45701b2193232dc44f037a0fcc941464b8622192a326d149221e07247f182168c975864a4d42419f96206ca6641bd84821e542298c4b058611f41a882072a3609241239493037a526c3928cf68c6f11f468b4635837a4522318c6930d4d186e163837a8bab2cc41218b6c843b036422b95a7043a085c25985c302ce42ac62545af869e226a174c5a705d2513a2d5c35107ea54c40de9458894311ec35e43c1840a358c7f84195832a0f020f5c4750c1e56a422883f306721a9485641e983d607a40a2818d0941166600c8c1a8b1b25dc5e1455188de33622a0c76d29310e769a28a9a86b721445fb429b90a2291a0edc85117fd070e2358cd8803300644f5407d88c611745e84019873a076c1ad81c300fa076c14d82f50e2a00640018c2716961a74559429b80fa361c0ed829b06b710fc5598bcf0bee118434f429b83b60704309835b0f9a41b4613846305362d2c2ef91371845070e0e081db0c261f3483681c283b707045f64119887a17842fb846103b6187468d811905b514d69a58b9e89a710ec21e8a1487fb3f2c37643c180f2)))) (q (q (ReplayFast.packedGroup 6 0x131404b80330b610886259822089af0ccc3e144b394b211ee23a93a30c263fa49ca82130f8616f440e911d012d08865238bff042605bca2185bd1fb20884118c78d0b1a0072110c45527a61fa421190c1067d087e23a844d0c1e207411995a9021a53c49cf849f2506554210ec0b713d507269a289d6826f11b415d84470bc20804a228f3f222a10bc45e88bf118e1bd43b886dd10ce206c2d78137041d059e29d93cc80df059c5b0806f2d1201bc0e48167043a087c51981ad820e183ca1c8cd50832069c0d68f2d09ae06acae6421f976610f42fa8659175d08760e4816700de087424396912d1a33540d381ad03d20cec19a8f2d141243fc51a8a2f0f0e28a210ec06f0392178421e845f03d202f481741e9a872109466a943b26f61b320e4c1c92d1201ba0e4c16703c227520b3c16700de07242a480fb171e2dac1d09689172d07261ab80188373184424195a922920724a69910f08aa5214b5581e929e503ee23d835127ae0fdc0d79573096603ea0b3c06f2d1206e40378167184e177c0e7845f090e184c19a87c92d1a193466a809101ae091c196938f1b3e381c742885d1caa31e464a84ff25c5059e0b380b713f1059e0dc806f04421ec410e821f0aae0364ad381670a22131cab68132844306e403780b70bea10f432c833513d106e603781b904423fa49ca80d5019e08c2110c06f044206e21abc6cf02e61b3c0d8809103ed088608394392d225a34211841904422d6c2ef843f0bea19641ab8a191426286c3c3833b140d0d5e2fa845f06ae1bc4691874d123e0f649ad43578bea117c8fa927d091e21cc1e383c1168508862ef843f08be090c43888731236206c61381070c1e33540d694390832108c2438d230de247d4299927d0a3e544c9028091218204cc1a080bd06ae00ec04b8211190e297a0dcc06f0372087ca4282210de2087cb45867a844302dc2ef845f0442270c4e389c10b3e3cfa110c0b708be090c438891b1a4627b20dcc06f0f6210fc08d8107044206e44e242218c1e1784100845f04420aec1218fb710e221cc427881b15ca008c06087810da61bc42998019016e279c28c89ed1caa372c2f9857d112d1b4e17e86d305fd1e06100813710cd01be0378b848a9302dc4e7406f80de2ec2296c0b712750d16843852c855714fc4f4424196a216a45a040e78a6e1f34b0c80e680df26243c9806f08be121c68c874f042658043c0406f8f260aac24a800308be177c2f9843f200e0b3c831819f20d221cc40d859f1a321d3c03786d508a6073c52c8fb70a922b940a280bd23a2090412383450fba075c61643458c1e547c6d090db0a66309c3818c228557117c21f87930bbe0aac60d85f3200e29647dd819f16b6075c5ac42ab88be10fc2478873103621c448d848703621eb415583450e6f30bc536945516b50aae0d884870c260aac39b910f03ae14aca2347ad8bbe117c2fa87a710ba1bc429d802919851e4e3d6879308be006460d85f30bbe10fc803906324d2169c0eb89f8868b075c1a24793890e184c3d187c7290a00643c947ad8f5a1ec605b89a48f5b1eb424a85f3087a178422f90630b4e27aa3d6c43d0bc2117c2478fbb10f221bc00c8c1b1e3651123d0c771268a22a47fc478787c2192a3c0d3612bea55023b7c5e108c63ee23acc5e1087a401a0cfc4630bbe39542cf843f0be6123ca44806f10e2246c0cf4549a0d221cc40d85df08be17cc21f90630b3e5224037865310f221c41008fb726b62b941a580c3017e219c15e86df11ba238c424880f10d615240ae419f8ca6372c3d3876b033d1d2e4c7934512e1190e32193948e6f10fc6a4887310362d349ec8a5a891317848c743b58d8e0ef214bc5f508ba10fc2ef937109120a5c3a6865310e21b1c48d8c7f0e761dbc46541e98f2a081c1da81e908691cce220846b05091c962288e6285d3118417442d58f420b521bbd3830eae055c1bb47238352592232ac46120d221c44398fc504521954113436188c20d7e2f3913685a319cc099428585761b6c142835f05a24c62142c84b06c2584c16a427d84fa36b478e82851e051c4e03887128517003c00581cc84ff04bc887427d84fa09fc1458dbc84fb3d0413e8dee80e31c8c03881c28e4713c427e84ff1ba5076671e8e3503b2360a38bcde1196e13ac6eb47139ba2377a37ec03f096d071603681c48def3b2c77084f31d611b9e196833b0dd51b4e02892308d9f4f540b184c6846348142df85bd046608c42118101098e34d40a146cd81224812361c1f50d7b0264b1443579c520394815952882cb0d5c0b293668d570fcc1a889dd0d7650343468d708d4f049c48f469381323f7a0aac13502aa007a344c40103e918c604d81fc81f703ec04c951303e9039e103910f0906506c07391730c6119ce08180168c9b50e466a8425034e06b43e892048c97118cb3442e9887a0ba231ed32703f918d609691f48827104c43346238802188a2d5c08b002d088e074822303ed162e0c695788a8f208ca4142c385864dea29ac77113b5146e26590bc89631114225899a895f33540838cf123ea482c8f444a586da17ac302943919aa041cb45841913c6124406a80cf02724f7caf9872d0a610bc683c85bf0b820bc431644a18de635521f5c5e90ae50f062258c54877f0f844ed42eb8bce3ee2174d63b07ce472a112c45f07b6) (ReplayFast.packedGroup 6 0x3f14a418faf05ee2f7a18acac5154a352c54d428d843a0ffc2d741f5833a101a035c613062a16ac297821d03fe05bc0b98fdb03fa0c5476f8d9f1d4e07d4291828d00d509d680d82750d221452297c235043a07fc0b783150c2616ac6cf852f043a255409096d71c61148e23c81b70d46148a2d5d6230f8d14be2ef852f04ed162e3ee96b70b3e561c5ea426d86a209b42c59512862b08740ff81731fb607f424085af089a16ac38891af2dae40d418a842b058e2014a57901f29b116be3098731289516ae10e835104da1e542c5951305c646ba297c8bf103614bc566406b80d63b922c5c20b0c3514d69ca80152c5a0732133ccd118ce1724082809104ce4812297ca1127b22552291cc1b0c261f744818fa10b3e118c2f089931f722d4214bcad3052e514c43840af8406187445e8fc508de3cfc3a094212c561b1c33f876b0b0e226445080af10a90e4e502894b27862a1211fc23f13e90d0e2748f88854313ec756424580663c52035c06b20ad07260e489e0847f15ec3c6801d0a6a27e2110ce6f0b123e0a0fac2a12576063a0dfc4470bc2083a0dcc75d0eb61c3a018c0310b2905fe39b899682fb14842f985df0c3d04ee226813a81ab2adc3768a80819f22fc7e580b395821bb454140738dda2b02012cc1b037e009419e802500322e1411681bf2bc6177c613898908d617dc0be871b105608fcb494025837e00641ff822d170a184c03980b30a5e308c05985df019e0ffc2a48ca5013606e401240cf80a6309a059c3ff0166113423b93a3066e0cc4067817702fe3f6c0fc842b012204c49bd8804819f11dc52c9021019e152404d86f8819f046c11040b382c605bc9ca80cf01aa3cb4402808b03e901ce00c822d037e01bc5c280730bbe000c0598989072617dc0be882510364f645ac40b38bbe25141c98a6880e7000c3098fe90b824e54a8092fb00e6450486994690f861d7c888407380064e54059962d017a1bac7f485bd02de51a410283ff089a11dc1c7903706861c3438494b50c8e587c12282b91ace01cc04e85230f2e25fc4ac86f68ae70f04412417f82ee05fa2abc0910b5514be0bb8fdb0f8602446584527975207f223dcf63279d0a1e1438ac086270aec3b086ec845f10f42fb845f048616dc43983c71f8a206c0bc8fae837f306c1168bed170a06fc297847b00320c4c5c2846b0bee08bc7e282291f5e03a40c685270c66309a293c1770a961824293422f90e208ba2a4cc150b523012189c5f7087e2e142358a5906263052297c0190bee10fc67085631311149e89887030ef647d4700875d0ae5062e225818a85f714ec17d4519985e16a4607451188d617dc69d44a182ee54da24fc0b1002d11ee19a8494861b418c244830c87e7243448b8fc5103e089c2c595b687571b6c22484a0872714fc38d42ab9fce4bba110c5e108d617dc16d93ed0c3a013c07988bf1f960aaa0dfcb85045a06fc1108bed08d617dc52c85e1023210f47db848f10e221cc7e2881b04523ebc57280f301ea04d401183c71a7d0c4607f852e85573fcc327422d80de2aca110c221045a513405b89f48443184c11087cd0dd63bac37d8c18845b513400c42218032058c0b7939501aa033c796880501161a241a041bf837e306a0a8cca5013605140a881fc812f14fc04b421f86a211540b793950a521b0a109c43f0bbe0eaa0aac5e108c217dc45e88bf1f8a206c7d782291f62055457241bb8bbe1bb429c9352837305cc07f863c82ff1af47ed41798452056e0278179041d039e2fb8fc528a63ebc114842718be065c011801e812f067441f406f80de025c0bf806f012e056c5b08b7508ea519460d83ff01ce0cac10983332af619d411680db0be611d4308910f01d225940dd880b00e61c6456a40e7843e039c23a93a3221e1ef407481b91631039e073847b1449039e23a93a307fe1134103879529ee443c07387bd2a9e10d41a18a25290a05bc9ca8643093e447488c961f0571087ea3281d7abb2036a0dccb95043e25920bfc85116e9056e04b854881b72e3c3c6801d172e1dc45b540979762025c241943901b5039e8878611090645cc18884932935036e06d8097199a039c0bf8483221e53dcaa783ff04260cac19984530c22184c262950f048e46e41c9815b0eba567c12385b11611056e3089119295e526c293815a82ff01bc5f640e7812e036c24180e707fe4e8c88787bd06861314a87809303fd039e04b80db00de06e4073910f01d205fa073c613199a291c308848308aa3f6407341b983ae025a0bfc97b166e087c5fd40db812e5a2404b8221037202dc49d80b70a32443c08691490006113424a80db06a20fcc32d8fcf02fe144206dc0b70656452400181d72ce60aac88789b101b63b4a28cd10f021a120c30895a90f2a569ca7896c305be4e7a288c5f32dc6177c30e88bf26b626920dcc52d012e08840dc80b703ae144210fc53f120106e6887810d09061844ad481c129e2087c1f981b88a2327dc4e2947b134908c61438a6882b717bc0ad422180de02dc4ef40fb8a7233b204bc06f043a025c4288bff01f65a441184097843a01bc1108bed012e2622259c3a112e5025e23a93a328ca306c30987c30bc2025c23a93a307fe0ce439a957b0cea2c5cae885b10066131204bc0f70742025caec8bda812f11d49d183ff06721cd4abd8aed0cea)) (q (ReplayFast.packedGroup 6 0x17dc02c85f704822d6c18381b883170c340c543898896206c7e59563041d0c3624385ae82ab118422585f70c3a104416d88bf103605540ad418b810a01cc059c95d064a2cda042c0b3010a08d40c5830d1caa2b12186c30d064a02cc11a8aa483171cc40c5430d816601cc186418b846a01cc04280b3128e0c9430987cd204a3d8c067c5df019e1872059c18b065202140c5832301650c562fb861d05cb231c43d86d0831702142ef8073089217dc30e88bf1f9643c43768995064a2faa042c23515662964042818b065201cc4c6418b862a02142fb818b065201cc4cb8d0305c90c56398808485cb01cc10e96a5002e100404e81fc852f17dc1e386d0810b01cc14b808506960b9418a890285cb0d2c08482e506c2308a172d6a705ca2ffa042c017010a09a44cb434b864a0c7c00b4297852e065ca95431586c230b42cf8c32852f08741c78085032f0c942d740858bee0874b528973002e0274233840107e63fcc4ca407382360c541c9811b032e021418f8072810b046c0cb83230712087408d81970696021404e840107260bd430987c3063e07f429182968713120468b811b032e184c18f944a86970e4c2fb834b279a1cc4473434b87261a5c08d819706960c7c481434b8bbe4f0c40c83930d2e046c0cb831f2d4e01dc5ff42978bee02a45228a6b052e2f6a18ac017063e177c1a585f70c3a231c43d80730da20c521a5c235069617d41c483950b5e28121cac5af08f50e262d78a8486970e245414287ac56007ca1042318bee4f649e688190a7e3f14619948317b506e63048b5481d7240c60d86971f4101ce50e8697166d01aea2284c3142d005e4c48197290a005a023d46917d9005e10e819702ee01ac023801700e617dc5f6844d07fe0d4ca72874f043a177c77b9359122e21bc30f853b0462292a00bc21d032e05dc035804706962cdc22683ff08e603ac1a994e52c521d3c21585df03720a1c60d854b0462181c071859d021e005c2b885c12b9e03a459d853b0dfe2cba143ca1d165e151c7ee4197816601ac0238235043a184c143845502de065c2d583ff08e63fa49cf84c92c5212742df85bd223a0e5429a45ab843a240cb538163012a31242658607237634aa1cac021085656bc2d54287808e02cc039839501d60a1c10e85f7046a02a4319816304621522319cc1b0b3e162c30dd5d318590a1e10e860918360a1c12046098b3e2d42075c21d008e184c0758ceb064e236a1cac0b300d6011c10e89032d4e0a1e0b182319892038c087407380d608d45528a8314064f644108919064e01ca059c06b016625ec19386eb12b23b5a059c0b3290a02cc0358047046a08c414385f7043a05dc1ff85df0c3a22fc7e583950bdf0a3477b43958bee177c30e88bf043a05dc22683ff2c520d441ca846705b617260c681f8872b206c509869f281d0e269e78a02869708d45414231953e17dc18a40b3808e02cc118821d02de115430983ff08e63fa49cf849d223a16ac136c71123e908c630985af11c1065e0b7845506a20fdcb1440eb87fe11341a8826d2c5102ce05985f700d6011c18a80eb279e0c9c11840eb871208741ff844d0bee177c30e88bf01d64d6c50e40eb8bbe119c9f680eb05b6065c2fb861d117e3f2c40d820305ea0d2c1938a1d16b2112ca0794170dae1f640618045057d0e26239821d07fe11342fb85df0c3a22fc7e588bd07124f3c77b874f147a0d4464e839500f609b21c4c21d165e0d446da962916b61e541364315966e4f3c52340b380d6011c11a821d0c2620e4143845502de02cc2f98c1b0c120ffc2398fe9273e0c9c24e85c1223a0e243e140b38c3a405411a8aa5064e02ca143c06b046a2a945418a03279e0a1c23d85f10e7101ae0359485046a172418a894908c217dc21f96a5091e21c47e28faf04520634074961d2a551726035948507260c542978c1b0bee1184697843f091e21c47e28faf04520634074961d2d2514be2cf8c14872708d455943159a5a0874035816f08aa121c0238235062a5214243861a862b0f643a383512c5101ae0358988861b08d44a4406b80d61a5c52c42f7a12e292a035c06b090e08d410e85df05ee121c5018a830a5e1dbc3a3838f15890bde10e96b702ee17245018a8307b24d64146c74f29c901ae21f806b0bbe43c424382351caa16bc4a5406b887e0a3403585f5090e08d417b8c1b043a17bc3a3838f140a11ec54242f7887e17cc035828d8bbe43c2035c487046a177c186861d08c60e4c45f404785ee087403583f707fe0f6411a828d008e05bc7f4948503ee17042ed818d15660c545e196a712f620fc3218428862b17dc18a4047843a01ac1ff83d90c6617dc31e817703ee063418a897b0bbe08740bb81f7031a184c2d787c701c6367c0238e0701d2048c4ec463d8c660a3417b821d00d60ffc1ec863d2d4e16bc2658bff10760d242e786438e0e566a31ec5f7087e1184126840710e221cc0c68fc5103607dc114814501d23ec4b0e80848c67087403583ff07b208d42e4428d843a01ac1ff8613051a238230dc839081e21e443785af289e2ad2304c5af278117be11a85df081e21cc1c9c81b0b5e0e4a2e4ca030bc214ba18ac43f080d0bde10e806b07fe306c1fb83d9046a184c2d787c71dbe0bdc18a452f9406252455288ed15050bde17b8bc32b0e2ffa17bc40f10e2) (q (ReplayFast.packedGroup 6 0x18742d4815482bb4f4c22d81b127aa4f6c0378799091a17541ec85f5270a1da465181fd02b7024426341558d2607f404d8afc82a31e645b48243165503ae42882352d225a2c0758a64826f0f6c51e40cf846a5a2c5b88bc1019e564a084c8511485041e1ed864a81fb214407e969117d103f65ff968b19aa06343d08bbe80d701ac53640eb809e041ca1c8cd508b6063453680fd10e21e840758a1281fb246c4538d230a8a1bc493840eb8882288c5208a3907b6243a073d5d9131e25c4353874a81cb167c1e640cf966a049c5e040a1851638a481c80e480d71dc451e4059889203f2027c23500dd009621786dd015d005e012835d002e08b2012c04f0bbe0092027c04f28820872012c35d002e00945c2821d039e2d2c5f6822f14b100961ae8017043a013c0bb80250af601bc22683ff00b207fc0fc809901160d4c568962880b3013c1ae821d28d2005c01285df089a2e1423585590be6073c05091510e9e016403589451dee208ca464059943a112c02c8fdc814351a45a5806b147a2514ac38c5b03de29a2035c0eb1311013e1ae801700de2acc1ae8017004a177c29780a100d60d7400b8b8508d6013c01285f3043a187416d88c7033a21ec0678a5f0426291a067c21f177e090c59740a180d60d7400b80250af62e142ef80a12a5602e448140a186ba005c5c2802500d617cc30e8981118e25ec43d824312b901ae027835d002e00942bd821d07fe01ac0508fb50b4a167c0b78ca518110286035835d043a177c00b8b8508d6013c01293ed05b603a40c6819d014205bc51e8613089a36246b58c9b066e0cf496b86e10f8501ae1ae85df002e0094297821d002e2e14235804f13020b6c4a2818d0991013e1ae8017004a15ec0378b8500d65adca2288c710f62a0c1218aa506ba005c012857b00de01acb5b9445117e206c2f08a831b1a0514027821d089a0ffc05080cf06a211c464e833705c63f9ca7c83ce819f0d7410e8017004a15ec027806f00d65adca2288bf103617845418d8d028a028445e891b0be60e741458cb1158a1ef4067406b809e17841ae8017004a17cc2bd8b85043a073c235806b01ce16942cf8c09045e240c1ff815081cf01ac1ae8017170a0aec23585e1004a0874309944505b622f445f88c7031a0674427881b10f63634121814501422f0c1fb813717fe11f41db8d1704b21f34a8586f105f901ae1ae8017170a00942bd806b0372144459b406b841a0d7400b80250af606e403588bf10362e1423585e105b6063410e8c3b01430ffc0fc404f86ba005c01285f30af601bc05096b7009e0422050c5e106ba005c012857b00de2e1410e846b01420d441fb80e701d654aca2282db117e231c0c6881b10f63634121814512f6113439040eb8e4e5232073c5e102a9028623585e10af6028407380eb2a560b6c0ce897281d715ec0ad80ea81cf15ec07340eb8bc20834075898082b717842bd89812ba6162a0aac57b037226044ae410986ba005c0378a8281cf039c118897281cf17842bd8613033a0b6c1188992814311ac2bd81b913020b6c0ce8956802f005c1c9404fa79e252200bc0170652013a02cc90d122e3f1440f8178809f177c02c821d009e0fdc0bb815d2882028423080e72bf621cc7e585ee81cf28742ef843f08c217dc1ae821d02ee15640e794e50e9e1e740c581551219013e0ae846101ce0d7410e80592882156417a81cf02b657ec43888731f8a3f2c02781090bbe44dca418a6282b705741ae821d00b2510421f8461014217dc2ac81cf0bbe41347d782290316056c50e415d802e0c945f640e781420d7410e8059288215640e784a101ce118421f815d0bbe44dc0c58a690bbe11842fb85b702ab055462b418b843a05dc40d882110e624641268d3307b20a320aec43f08c217dc2ac85df209a3ebc114815d0316286c5968acb02b63fec1e2418b8bee187c0c684610ab214e41c6887110e6206c0aa82f682bb210c46340e7843a016400b9441064a156459b844901ce243448b881f06ba087419285df0bee3f140e78a4702ba05e60aa822682bb11bc23385af178905567e2817881430c8400bc0170646028207cc5210c3d02ce03d92828143087400b85f700b202842c785df0b350286463887b071a22fc7e5801701f2055413480a1069602ca0aac0f9117a3f1445f821d002e10042fb805902ee055423385c9044d05567e581098dda2f6a07cc34b166d0216084826c80b308d4559821d00b203e404293891fd103e60428323002d02160428197010a005c050c31f0b5d021602c8235043a02140aa80f908de02841a5890302ba3fa42ed818b043f0fdc10f418b8b161e3400e91370f1d057607c8235002e306c134858a8143021407c8155043a016411a8563002e09a40ae843b0bbe11bc2fb80a117b6401c4b940a18142148413b415d810a087402c856302aa17dc1a58bfb015225ea07cc21d00b205bc28c80f90fb9055610e805902de06e412080f98ac6188c00b4085843a0164042834b01f2547418a40f98bee177c30e88bf1f96039e3768bfa81671bb45fe4085869634b459b40738bc21a5c23080e6809f1a5c2f084610bee57ec7db887110e63f1440d8faf04523a2c0278135018e03040ae80f91002203202cc235010a2a0c0428a1d010a2d441ae821d039e0bd42ef8073010a062c059815508c2) (ReplayFast.packedGroup 6 0xdc2039c0170dda1e7406a87571525007e00f8bec805306dc014401f80e6007c06085f701d211841148fc510e2351a063c1a902c901ce00f80e9019e17dc23082291f8a21c43688a1c803f01cc5998039003e01cc06380e3002e2a7c2fb897b018a4f346fa887f11de2e7c04e809515e2093c33b40c7948e01ce52c80730d2e0302039c989003f007c5f640258b4a009200fc0c7003e04d40398a59170a2d2c38191f524fa178412183c110e501ce09a80c1002e134c52c85e1170a43c45d88c2700e62d2a09ac329018f056c5f640538bee178430e8053117a3f14b1588bf103617840df8e8b018e04d47e2828682b7308c5a580c106c22962093c3211629030601c8ab2803f007c5f3801f002e03040938821123220f2093c15b02b904167e2891b01eb0fc4b1540c1948e007e093801f020a030407a8175aca22d4207ac01716450306082817902ea3052039c073087a178423085f7048658944388fb704223f1448d8153029203047d782290f4a161407a921d034501ce101826b0f3201cc4384179820a005c14b8baa820b28740828a5e82ef0f6c0fa4105820a013c6558242809f0ca4512401f824e177c0278177003e05d45a1401f824e177c027801f185a177c027817502ed007e0bb843d08c217dc08d86d110e221cc69b8fb71f8a206c29c814502ae054c0a48faf04520844600818d003e026c0fd961d05ea30441a0948307f62f2a0bbc017164217dc00b82e50c3a187c5dc86d10a7221c45d58ba51f8a167c7d781d31759013e50a85df020a013c17285df0bee187c36888711f6a14947e28c812c3905d623081571f6d0576b1d8b1e82b706fc5f38157173d04de1908a10824f00e409380cf2ca22ab2093c0171521045e23e83d6819f00e4501404f887243c201cc0170072033c023811728d2574c26280e3024e3474027412782ea12b404a804302b6145a027c0cf008e045c11a803928d2519460d8017221e049c21081370932013a09bc0e32092384470e85811c2d045e02384830c221e5401c8207002e04dc15281170af217b47ec910f2b524edca658493295e043401d90df053e173c1a285d8822f011c2418137054a005c22c910f022e013e24193d309061e54103914929ee069c027415b83fe0ab425685752676010a093c0e32092387a027d6190f224c12023c047009e519460d404f8072011c60d854b0362165c00b93d5021a40ac9ed81f703f21e7c0498404808f049c0278039046a57640378047021304245e74155869a0f6c85c4127809e00e42ef80cf276e086c20d907f086e10640b89469002e08d4aec953f0076049c14c90f90a9a29ca093c5f317fe3cac832404f809e2d34aec83a1164d013e52c8c27009e4f6440c891b268a57645e7404f819e265c02780cf128a055410080cf268a247c093823512c90556aec897282a314fc2f08656826f033c60f4105802e28ca073ce711f32160c7c340cfad12041401c96910ada039c52a80cf18390416b458bce819f0d6cb488017176e033c5aa40e781ce04142349345123e04dc100823500de0d3422187d910a22dd415d8b36826f039c01c856d053504160ed80e7984e1dc49a2892110be08d403783d11165033e2f0820108d20f6c0a8826b084e02f45c0810504ce04ca01ccc15007245240c68483199a08d403780e7183617cc2cf80cf2ba6148404140cf8c2614dc3b48ff90fca23042614039982a033c00b8613184e08d40378137183651940d886ef0f8e1fa40b68215007243d2007c00f02da159c10a413780de57649c1890d12364d145e740e7835a033e09b8155019e51945f940cf819e039c09b8155131a306c52f8b510be64f3c115861b1205055611a8137019e26345a88a5f0bc23eec5c54137826e08d4b28806e826f0554a328a4702aa5194073823500de184c32081371956103a0aac23500de306c07ecc830985039e07e81550bc2039ca32823500de110c0ad815d0bea05dc59a8b7127b24f3423688190a76246c1838be282ef17d42f084630ede2c6c6a488711b52246c29d8307167905760ae8bf481cf055407e80e702ee306caec817907422ca20bcd3d91032246c9a28bd482ef30ac5a985f30fba4f3a073c23500de055410080fd019e258c4c880e712b505765a98fbb1719056e07e80cf1319055652f80fd819e03f40ad81550bea013cb1d88191036246c45f84c3115a08d460d946502ba0c1c2368b7482bb5194b534155802e055440d88bf0986306ca328bfe82b703f411a806f02ae056c2318fb682b701bcb1d881b10e610f46a48b9682ab58ec4b69455164903f6aec80fd02aa519452341558bba29b42fa8fb50c3a22f448d8c1b029b4d1451e40fd8c1e3f6411a806f01fa16e42fa8a1f147e089451340fd846a01bc0aa8439019e123c439881b10e2246c0ad8c1b0bba03f40a6817e82b717742f9859f01f9055622f8463144d03f621c906281d70fec9da40cfad125a2c07e823501d62144b4880ce82a34f4c21181b127aa178462f8145274e056c0fb40cf840201bc0678c2b17a62d3c5c4826b17e1033e1008151019e2fd20a8cc17179604269a28fbd0f3103f611a806f01d62984b458a3b01fa5a4452e40fda68a249443d8799021103ae11a806f01d658ec22188191036246c43988bf01fa130c03785dd02ba1abc0a8848d1fb206bc1ec83e70be2))))) (q (q (q (ReplayFast.packedGroup 6 0x4860d4923281e7009c10e40499f8a246c024942105464e6206ac7af099e5b02065c88b16ee11945e24027803e0c6c00f833117da04845c2846b0bee03542f08005023610f42478fb710e221cc7e2881b1f5e08a457280f30046032c01387f8826b59446164121803e040c559410b888622fc7e888c68207193406b81e881f7042c55240ed80ee19ca075c55301d9035652c801f01b2115c10b81610eca4ce403b82d081a3040c09940cf8bce0e22060c44d0d5502de2f18250813f15ec2c64005859e0012041c1cf03c101de06882c280eb073c05b401b8856006a01cc43900e9007e5a58005803e03042fb8005007208ac9ec88191f8a31ec0908c228073262400f833d003e00e404d80c1000a1bac19285f718462e1436d86ed08d63bac24d83f2800b007c002946914b101062fb80a8807330140608041007217dc0b389888083007c002946914a2177c02080390182007c0029469128a14ec07581ee808300e406085f7003e0014a348077003e03042fb800528d2010203bca4f01522502020c0fb14d100e600f833d003e0cdc61186c1003e005c01c8ba500821bb448a884d160608e474090d9064a05a2020c005002e010201cc0c10bee03ea014c6bb0a2d00165a58c15003e005c04181350dde001404f8bb10eae4e0c486891310b200a477987bd00ee309a014c01f007200a454d80d5067229ea014c4511b121cb4014409f800a04d4041801f013e057c9c1890d122e207c9ec80cf00ee07ba0afc5dd003e00e400b815f14664f0c40c95d300ee2ef20afc9fd105a4d62002c135003e00e400b8c1b000a03f42cf85dd152a26040904005800a262209ac0c10bee04d40548c22826b00144ca81350eae005c00286ef0db61bac2908f9c826b005c002896a813f005c002896b2ca22512041cc05013e007c2ee85a9018217dc17d808302430c9c5c240838a7617742d48619117e3f2c00b80830dda2ee204fc0050072005c4a4896b0bee4f8c6058082800b007c19e800480e7149c0ff40059846005c03980050dde305400f840307f21bac2cf8121013e1b6c3ab849b1f51027e375801702d62b845db8b851736027c12d815e82430c9400f4073803e005c0028135013600e419281fd00e62b0461682030b3e2ee45ca8c3308824e0c15d846b036e0482039cc15003e01cc1928017000a04d437586ef013600e42cf8165066e1c940bc844102fe0bbc0bb8203031611ac36d8757050a3daa0c5cadb0db63c020bfc4410dde5adc5c78b1104061cf423582852d0905e6375816b15c22edc1778f0082cb007c09a809b03fa01cc2288325002e177c01c86130f860cdc6c48725271e063c53d8adb07562c5a09ac549000904868408bda80e7007c09a816500e6048452f85f7031605e41fc840302fe026c61784770df105e604d863102f206dc2338bd4831730b407d8c0882ff30b41928b7f0f522f2a0bcc5f703fe07f40a2818d22ba06fa090c165026a001400f85dd0b5205e4b28817f07f2100c090417f8c6206dc19b812082f359445284073826a007c01c833700e5059609a80051f6a056eb288c14826b005c5d840e585da0592002c005003e574c00b801f0dde039419b86eb0e4a04d461186db1612305411c815a82ef2b041768ab90db6056e3ab8f20826b005c01c813481cb007c19b80170072039400f81350bbe01cc2fb815b0bbe29a409081bb07f206dc3188a5080e711242ef8ac114060bb40398ab90db6055c489875710b20dd416a41358bbe04d454a406780ce09d2002c01f067a0012090c4410ece28f450880d5200a1e72002c01f0072005c3098005064a1bac3e183370e4a2acc2fb817702f2048458a4179847205e479141778c261f0c375801702d63baa090c6ed121a2c2c56a891b26fd001600b86130f8604840bb86ef02363bcc002876682ef177c09a4121803e0cdc2ef80e5007205dc1fc81b70c620c940904177802e280c54a844714f608e490d816586ee2ae2090cac515822a2c63e8aaa81cb007c19e81211836005c5d88c15003e308c0728145273e02f418982d7170a05761908b088243007c19e85df0072005c09085f7026a29640adc61d2ca222fc1fe8c2c826b17dc5dc87e30dd9048654a8ab91576280c0ab80e480a704e40e640058bee177c30e88bf10360014b1d80531859007e00f8bec81d717dc054871b0d350356220823901a9007e00f8b4a804b06dc7ef401f804a007c01c8ab308c203ac882874f1a3103ae00b8039156611845d88c150eae3462012cc1b01d610ec00f8039002e17cc0128ab3176205dc5e78121131233845c24121818e05c48c485290aba3cb2012c5f3003e03ac0b88025087600e400b8ab308c2044c3828bb102ee2f3c2ef83150b4a301463c8d190daa1d3c30682c90aea12ac3a140eb9836059401c8abb002e00e4b5b88390be6056a012c43b0072005c55e802518362acc23086d119c221c443b88791f8a246c423886f1f5e08a4a41818d01d2309c082939918fe1884378876917622e145e7812101d63ff409a8b08804b26240ae8c1b0072007c5598abd0bbe05c48c4843b184e0e840128bcf180a14a404d81f682f31b6c611415d802e184c0ae87c70dde1cf4779415d802e00e40ae81658876177c29790f082bb2af441c96b702b7187445f8fcb0dc634ca09ac25904720f9c14740d587ba) (ReplayFast.packedGroup 6 0x2fe231810a8153016c72a80d280b701d408980a9018e125460d805b27b61a5c05f40c78032031a054c019127a25f40548c8d02d1044e0898075008e007c001831d0be600645ff8161187104164988799125d034e0028a46818f32344fc40a9803224f408c894a80eb0014063405b800a0064524897d16724f3c0018019046a4f0202cc0470b3101560b68002800b0064041800513d5010611a8002800b016402d80750152000c00f8055008e0014082804101a61c540cf40d38bbe118c4018d790ee22a62020c1050006007c16084570082081406941058152000c00f80550bbe000c18e880303b9034e0b783f7250601ec1bd40cd87422a6a059c01f063a000a054c003003e01540b68a9e80eb016c001801f00aa062a02dc0590bbe007c001831d00ea016c08d8521008e17cc30f88bd020a34b203ac003003e0c645f6405b8006007c18e804700b601d40ce883f0a7e05e203ac01917a1016e02d8003003e115c102801900ea2ecc0b78ff107ee02ca03ac01908c2011c2f980a91871016e001801902da2fba023c01f004e1252001c0190106016c03a801901a6033442884950006011c4e540d380b615ec4e7805b024a01d2066c0cd00b601d400c80d302361254023811f13a1034e07980d2819b006404180cc824b00640eb411f8032011c4dc89990ede272207bc5f508c602a2069c05b02be24aa037c84504c9016e00c808313d6007c03a806f00b6576408d86a5092901be037807510a224ec037807510a2016c00f95d909661252037c9eb00b2046c02d846d0bea01d40378005003e12542ef80f717da063c4948c791b9621c43a987550eda246c3d386f50779016602c80f30a59033603a814913d5016e00c808302fa016c00f80190c26135c03a801f0656006458b844f08ea362424e8bdf0cea05da02dc027003e1254002807500de0334092805b01a503f600c8c2681a7009c08940cd819a054c0be40cd80ea01bc00c80f30006306c07e8c2e818f0064536407581e601d205fc019010626aa05cc9a7191a2a3a03acab3170a02e42cc80c70172033403a8c7b1056248c2fb846b0f4e1bd4078934f0cfe2094101876b0bbe26042a8857d10d202fc4d040cd817201d40bf85df0aa224d205ccb85131202e406640bf9f96206ca078fdd017e505a05cc0b9003e0ccc5f640c7970a05fc063801f0439031e08f80c728d20872063c11f01a6031c29640d381a63f1c5f640d3803202e45f740c788ae059c06981710bbe044cac3897b12e610fc99b80c721e2302c3f58105189206cc438814703f5049600c8bfe817f02fc3298638823f04940018c1b032e2e140018c1b08de047a0cbc5df170a00642eb8980824b033410e801f0666000c092952b1a4225ea03ac07502fb00644f6411f81e214bc9f740cd823e2b040be811f031603345c2418f887235220c5c019158905f64a4811f823e308a0bcc0191849047e5c28c5b1311044e00c8996815310e48034019803202a40898017023e0c74037411f822600643988b8502f2062c10e80271292047c0bc843f022608740138019002e12542f98973033a101c1f0832f12a9047e08986370031044e08980a900ea274a089c0a90226063c037411381e602a454a817d0226047c0bfc0031835047e23080a90bbe33644ea41138226047c00f411381522e140be817f01722a42020c075152201544e9401980320104089418fa9ae007a0bec04101522e8200cc0f300ea02a45c2801908be01bc0be821d1292200c00f9067092905f60548019170a063c24a817d05c22e120c7c5f7002e007c4dd8e77125905fe054896a803303cc054806f0082177c00c8aa5170a010462d897a82c3177c29f86a90c3d054e818801e8293058400f401992f22a8c5b984290e35000e00c8003003d048e00f89bd279e267a054c075015227aa08fc041024502a608f80410152048e3099025063a1f3208fc0a902fe05840bc80270152000c60d82cf13122e1402dc5f3088a177c22f9069200e21c4439887918f25224833906310361d543a98a5904023edc108815302920d9405f8123023e1f6415e86df11ba212446487cf112e12fc12f857f00b505fe0bc80270152000c60d80fd02fe40c45c58237131905fe0bc8027131205fc0c5c0b9156505fe5458697144905e60208bec8153007c4f5404181e601d40548319008102a600f80191836007cae9893b13ee17cc00f80a9138903e62f980f882db0c6400f415f892a007a020c075043a2e140b695d3008201bca7b9149031a519460d85f32a9e0cac0bc80590a7e177c30f88bd10b62f3c584834d08ca057a0bccbdb162a1e6c0bbc25b1ac105b64f58b8500b2574c5598c5b184501660138988808301040378611003e005c02c81c1094e1bbcb7187f11db50166020801f2ba601644e68999137251ec428892a80b30104428801f137e0104037816d003e005c25885df0db61bb415d890d1276534429f80a900b216e42f986f12682268c8008785133905b600f95d313ed010600f95d301e605b40bb89cd137201044954177803e03cc4fb8c5b127505b600f89a882c305dc0b083b302da00443f541778eca532c2118457042e1d14248416d8c1e05b40b083b321b606aa0b4d3db1835003e9ea87e90362003a035c06b14c9059e2f69680813f027c5ff4165851600da0afc3dd0759)) (q (ReplayFast.packedGroup 6 0x42ea09bc5170a2a4c1c267951303fe07dc1fb828b29a636041cd413586620cd40158005024a4d9401c8bec8257001401583350662049617883b0824700a4179915919b500a69838249005100ae0158335184500ae0158004823f10fca88402b86622fb401590790bb64d9407d846114b210f4247887110e63f1440d8118805700ac559411d8c5a0cd419887c482331184572820f017a0514111813282270424085c5e90009042683c800481f7001419a833101f60ec2083c0390ac904162e0922a81fb22dc83c40fb8662001419a9379013604bc002862d0122022c8f4915f00ee1eac9058805116d03e69d689ea81ef118c125402b8056001207ac03b243d00aeb4888510e2a00aa04fc58d013e2fe2079c7152d1218b442887c4816710fc23185f907da349c1d2874d081202cc6e540e584124234b418722800f0c0400340d3863e2e12066cd9b1c06047471540c9969a1b6c61240c78db6285205fc6db14fd01d6360804700e902be23e85370f061df43db842d0f9902a601f84ba812f035c6e340839fce446a03fc11b0f9204f403f8097015202bc04185fd0ca90226285908880030e9c39d88ff0eee00044828845011102e6301862f0c4d02de2fd81930d9502ce363873b0ca61502001c003168d02c600185b2815f000c56c40a9800629da04bc00315ed020e0018b1280ff000c507407580062bfa02dcf0d03f900c601887011a850166058812b2c99013e3dd906c80571814257804e8023004428f802a809f18acb4487c4809301244384039800a013c01c82cf2d12180c21d8a5917624db402d805906421d8c03a405b840210ec14880591516016c56040598ec6020a027cc1b009e4cf49a88039087601fc02c8201012e2ef45cb8bdf185e0aec1ed834d268202a204bc04f17624d4466a818d02aa2f3a02cc43b14da28cc0838a3c809f0164027408386c204d203aca7b07ce039202dc2850cb901665d8926702b5013e01c8a6d1466280c02c8a25009e1f1403a8136809f28cc02780598406118c300876314be20241f3873314220cec534403980b2016c01c8c3714ca000c61886032ca21d8c6144039800a016c02c808300724cf4b44935103961c543e28bdf0c520f6c4048c2e8073016402d8097015e180c01c86030ec60c6c0ba403982361d8c01c80b3150500e608d876301662ae43718157270600e41f3832d14f502ce2fd96510caa2e2a057c11b158a2d6c2fd865506362e5a04bca1d14da025c0818a02812f180c230876314be20241f3832d1421020e02d80590106025cb44810316b502a642b8372812f025c054936d16b102a630187632ca20cd46164097958a30e419d8b1705d218043b18c2e810729a419a8a1c80e319bc73f801c80b701645198bb7177a016cb448a9480b72c8c08d85fb00e101663d180590e2a1f1402d808314ca000c6189651220630a2041c05900b62964001808318424d440844083800617e43d187150f8a046c0418abf16ae195418d8b92810717e421c86590106594418d910316a1020eb289103171501d60018a6708c60f9c404910314bd016e5198bb71646016c2fc8b23023601c632a831b16c101660018c2100b22c8c19a8bb880b7040c54a405980b22874b28926716a1016619a84630f461f145348c330bce040c56096512c8630b440a85e91dbe171c2b980f480ab1eac0d08cce808f1c4c03882a1038613d47be404196f62d7405b8b64804f1814335401f98261b6c5a14019a722001200bc6db166500166108003800608d4002801700060c7400f821d008e00640668005002e087400183190032007c02395870d3900660018005002e0b0418c84530032184c3e48ce919d60dea00fc0050006005c18e8075000a005c10e80030632184c01380470be600643e48ce919d63fc400f894b15862a9c0648758803f001400b821d00060c64309802700321f246748ceb1fe201d42ef8047003e032434b8975209a520a00fc005043a011c013801700060c6400c897d17fa025c5e2400581e600640418005003e274a002c0b3043a015410e801f177201040028059003e05445cf4005803e0014518823d1455010602385f3003e0014001801912da28d40208bba80b3007c4b5404197461a5c3ac8a9708ba53a45ce401f81e6087402a821d0006007c18e80470082178407c8bed017e03f2020c041000a016c02c859880b7034c00c80050006007c4a285df14da03dc18e8a6880b3169c4d2404181e6016c05480b90bea01042f0861d117e206c3858059015e03ec49d40598bea178430e88bf10361c2c463887b117a246c0028019020a0dac413812303921252020c05900b602e42ef85f50c3a22f448d80a9000a4d144ce8551008227fa05cc05b0152031c03a40a98006007c18c80470152511445e891b01724d1445f836b104e2f0a05cc01f00060c640548047288a231c43d801917be1e645ff40a9808e17cc00280750bbe187445e891b0299016e02d80a90172178400180c70bea187445f881b0e1624ec18c80fba79e2712063c0c70b3102e605480050f6102be18c80028153015402dc05b0bea03ec054810b0bc217d430e88bf10361c2c7e58005088a000c4988123085e3f7424a8755015e08d405c410b88c6122207dc0a900b617840239445117e231c43d8fcb000617d4222842f1fba1d5405794e901f5) (q (ReplayFast.packedGroup 6 0x522a0d3cd75049a21c44398fc51036522c07481a9034e289a0d4c105281e02f41318b8681ef265c23085fb040610fc126840701ee1d3443989450b0e1db43b585e7074a102443486530d8e18e20d3c70722bd002600280090761068e76a85851cb5002604d898917da0f6400280190342306c0d190790bb6147447680091845068e2fd8a470c0641e46ba85c1123a03a429987111449068600281f1033f0dfc83c419d8bfe141c0688594833718041884197a41603fc8af4193880a12141be83850869050eb6a9233080902460f981f1000a064c0f981f1000a0244302823308fe109420c8033005e04dc19f91df0c59024630282330846489c04884c701a2050a0c9c6050466108c83c969b2b71063e0b08ec68163136c058408789b6021a0c5c4f91809061627d8c0482ff13dc602417d8a7a30120bcc4f5180905de2798c0482eb13fc60241718b4230120b7c4ef180905b62768c0482d313ac602416789d230120b0c4e71809057e2728c0482b7138c602415789c230120aac4df1809054e2818c04822b13f460240a5814a0452000c27b000104a6394812882a3073c17c414d890e00e20a4c62d0009032e79580ca8113198c04440f381e600120a3c44905a904f62788c04826f0d040098346823f16b460240a5814a39cc2c48fa280e301c463b41159cda3e242c28f8e817f02fc558410183fe13044f5404383ee010a06ac115008f011c28b8c0480570354602401b803600ac1df89de8037006c4da40d78a2a035c602404d809a301207dc1ad094903162d1814f03ce571a056ca53018a2d0a021c04313d5008e2c18ec08013179c2fd8461040610fca99848f023e31e4a44887110e61b5c7e2881b044e503c0cd8199015a008c004864f0fb61f5cb2f82bf10aa1f64434873f06ca0d3a076c4b7277a12d206cc60b0202555206bc0d701da036407d8dd8826b30e49a68bda825b18fc8654123961e1d5c570410d98461b6c564404180820f7a075c4dd1809016e88480048083406401f88f0806309545a540018d0e0002007c10d00b600c40028137026a51440d893d5001e03ac020410d80b600c49e9842327aa06c40fb93a70219010683c85db26a20514a87812d03fa0f6409e8041087e048c51b8a2d2a06293209ec2b3008d04b60f9813d180a0ad4096413d97620f6c5e7405b87020012018c005026e003c9ea8ccd26a25a440d894650c1603f41d880310d62407c09e950f080a016a09ed3d30832108c9a881b128ca07dca9d8e3f0736101209bc60b0ec504d6a328bec821b024c86d40eb999a06c401b81b127aa043486d855301d6050426a93db194645f4651907f0d6212e2096c12d1e923d2c27e8f4c825b04b47aa84f31ec104b627b84f11ead04ae21e8123993e352208ec145022f114ca448c790e9e0a0208ac6bb032a1b0207dc0ed09ce37a2076c0d701b213f42728dda81b3140427f834281af1c5c65b850309da3e12068c5bf256d02be22981ea815309cc7a940a58b02160c73a409786b2403203fcd09161101de33480a880eb04bc8f484a323e900ae1f683e5177d006e57883e315d9004e1988bed002604bc0028fe500c641e42ed86010ec604149b2813100560cd4196831b00ea10fc6118291091e21c44398fc51236206c7e58a5913d621d4ae48bab155a2dfc22982cb273a598c3ce8c11182e1b543a782f10036091405240758026001419a833104fe0ec2014cc1117961dc460b4013805627ac014802b066a0cb418d8331012e01d40a28077000a180483c87631022004c03d80af2d121b04023807e815f0474002407f80fe57441c38d0880ff282c5388aef08c2047a03dd2d7224642ea03bc0d900ea01dc04b80d129e101d604b845326ae010c260809700f600a408a845300560cd4196833101da01fc3ae875b0d82102c8e28d090786595c1d8807480ff035c229802900560cd4196831b06620b3c076875d0ad21b0420591c520f202bc03f40ed87360d4420540d780560cb419880d680f7010c260807b012d035eb45840a81ab1b04023407b88a600ac196833101aa01ec17382dd048e0de409980ed04120eec21a40d5805200ac19a832d06621b048e28d091022011c57d409780560cb4198800526ca18043b18096805300ac1968331005200149b286010ec627ac04bc185081a1302021c1d9008607440ef8e588087365c0ea8d84805300140158335065a0cc430090790c5a0ec44f582f12d12040c2678097026614ac01481c721aa11f4a5f84c0805341e43168335066218041d88097065a1d8c08184cd00520c6c96b84cf005627ac2e285bf08a60354260840b06a23bfc08b839b058a1a04897804281ab41e43168335066218041d88097065a1d8c08184cd0052133c2298077005603ec06a82f3007e498428b409781ae025a07dc32d066a18043b1907902061334014831b25ae0cc41d8968905e200ac4f5936505be03ec0994103852a42ea07dc425028a133429587b901f60f64081812317e62a9452380b717ed048e2a78aa482070a4421f848b10e6206cadb8a5881f70edc81d94de81ab17142e1845301025b0420587af2176133409140978b8a170c229807705be04b431a80d523d100ae0029079020604d409584530056044c07d8335065a01dc09b813d0a1e065404b84cf0052414ca699513073504f6331916b24ca) (ReplayFast.packedGroup 6 0x3ba401c80871b9237b46f983ef0cf21cec3b9886080731fcc3fa886511b20fbc7b386792ac9009628785d101ad005e0028099004a02344529513032e0fec7ed833b0026005c3ea804d280605e200bc8a50d26051419d81e0801b27ac00081d90132001409d8025272200e2000c005272200340008005020a18b409d81250e5a566a000c005001a17fc00083d913d6036409d80132212005c03886eb076203ec04c82b3080201d402381810dde1f5498481f7026606348d480e90a561ee422d809b0dc61594a76848a81373e747d381151f4901c6002862d002601c200bc0050c5a004c00b807186760ca403887352ab6011c954807e802f001483c85db07b2036409d8013002e02fc063843f081e21c44398fc51036046404c81a680eb01d404d816902de37aa04dcddd02a63e2a032c5ff2036008463a400d800227ac032800c80eb37b47cf816d1f190036002800d01320acc02380d724ce0ee2006c13b01b20014004862d001a044c25a80470e6a00aa032c001000a27ac09d809b0c5a019403a80470e6a02e203ac075000a026c00992a90cc6035c80d80fb26da076a05cc0f7026d01d609d80d9000a026c316800d1a0a06548aa8046801b0034005828b03ee544c2024065800227ac06c83a300ca0594029406593d60004200814d07460cec09d84ab0cda19a408380171dcd014e6828004800300044f580750132019406c81fd020201b40294065800227ac03a8099000a03640fe8101027207340328fe480030014316800524ce27ac03a813b06761f1400986eb064202640f3800503fa06d4080857b017207ac3ea8179204600040798deb1baa05fc6f640f381e63dfc0a98f8081e706140c58f9e80033ba419d82a9055600047c980f31bc507ae03a833b000a04ec09241e9a60e141415c40b9820242fc2c881790a26143c35a803f017105e63ea817883cf00149c88101028a07f40f0c18d03bf03640098017017e031c21f8461091e21c44398fc510365964113417982f237746f581551ba905e60bc8f7f02da3dba0bcc18b02b63e2a079c18b1eed000607981791b7636ac0008df282f305e40ba8f7e81e737240bc8f4e81431f54023407593d603cc0508075025e06860d0800480eb026c09d800500ea4de20cec133033a3b620eece7d20ba00b46e740a181e600144f580d903fa040409c81cd00da028431681d78e6a035a050c9eb01e6028400285eb02764de2050c1fd01b2040409c81cd00ca004c050813281f704ec07d40f3827603cc07dc13701ee0012079c0050c5a4424396873501e60404023851b0fa903ce00281050bfe4ba206cc13b03ae4f6c079833b01b227ac1ab93d5080a04bc80540d9827603ec00280f303ae036411a93db067609bc88496890196073c205801b03b2349c7438b7f1796096c58241d982762fb2079c0f31845075eb4581d703b1076e3c6801d1a12051a0ecc0f32d1204d41e441d3800a1cd431640fbad1203cc07d8a69000a074c1b640fb800a03ec52c4147828e2c420ebc0050c5a1cb46a841d596960d7c52c41d382761f12063c0c714ad005e09d8013002e2faa0e0cd990382365a0d5c1ab1d6d074614e8d7083573b7c0c58d9e835306ac0d441cb8bd600120e4d10b0786318a073c0e7044216142c08e6a838f0d9c72641c39c2205a470c41c182fe36420dfcd9302aa36420ddce0b1c3205fc70b41b98c0206b4905923a835b48e484a41a3880200220a3caed0ee22c5a0a1c09d001104ee0a181a3035a06c409d8c270e3e006452c413b800a467c3df81a303621b6c0a182bb035a0cf400986eb066e0c9452c85e702762ec411c81470eae440c60a413b88ee1efc09d87b31a1a2f3a0d8c013169506b619b8b0883470cf4611419d8d2a14ac26c81939c5204ca0a1c325170902a610c80a91ea216247b240a98b0602a207eceff07ea537a07bd079010a0ec2024c04904850246a5b95c880130024041c005093618b2038c00900471f0400240098046068c00281ad24ce4db40f98009012201c41fb8023000a07c455c81af010657fc7f3815701fa0f52011c091035a002400c800503e207cc1ec80f726da03440a18c490046064c163925500e20fdc08485c3157206bc3a795ff06fa0e1400e80fd086a027c035845b081101c637781af1571008e00281ad01a24db404a8091001207c40f98507033a306c038812d0f1a18bc1fb868507d6008a0c9c09b001202440f981f1000a06b4068814326da03dc047809507b2064c1fb86010ec6189c37186ef0bb606bc5508271195d064e30087630c4e170c55c81af032642ac19f41af8a860d8a0d6c009000a07c41d89149156503de10582091891008e3718edb00463972004c00901ee068e00286010ec60e4207bc1a301ee002436041a3834e00240f88157223e007460d81ab0345055e0ab8ebd1daa055475741a783e6001400481a701ee1b040d481f3000a00240d381ab835605dc0bf8ec683573ab408a8eaa83533b54757813d1d91069e01a80ec81ef03dc5f6415782ae05a40bf8ea882af3aec0ab8eac81ef00140f880f720f222dc31687690f760684074934f184d0686055862c81ef00141ec8c1b0bf618b448e80e901571cb48af4009803200140f881f307b2026c0d08c1b0bf600249b680d1028631240558bed01ee069c21f824d0e9a21c43788fc52752)))) (q (q (ReplayFast.packedGroup 6 0x15604d80d10b2605240b18051020e025c02a80771892143a083c05b013603442c98cc10d1a0374064878b020e1d2409486bf0a1e00241cc839708a64cba094c401065e098206ec09b02e603442ca81ed01b2143c00b40d98cc6014a064c1b7008303440a04011819203642a5809b0ff6318c81580dd00220102075c07700ae173c2e540778136015c027817a80cb0ae4191902280a30524032813100b6014403b80ea80cb016c0288077003606a2028c0510cce0194094812f00b604cc7ca8a2082674ca409440518252016c028805b035e3052032c12902920194098c72f075e498404e805680cb016c3778129025e32fc02880d10352025404e806526c616c40d78b0e825f016c028800902860adc0d4412980b604a482296530252016c334904503fe0524068809b0a0a1cbc81385928253052402380eb8e5e197c1d795350d7100967568ebb01d63b1a002c025000901960328004824f067c0024125a4aa0012090c1b90009047e0d68004823342f400240ed81da0012020c041000903460688004820b0414002410787620012080d0b1000903fe362800481fb10c40024027804e001207dc51b000903e620f800481ef350400240f398c20012074ccdd0009036680c8004819323c400240c7a83e001205dd36d000902e68af8004816f3f9400240ad8c5e0012055c7630009026e2ff80048133180400240978f760012046c6030009022e3028004810f189c00240858c4a001203ac0751d720554755407582be04f475440719d72045475e406f82be05a47644069871615bcaf6401b80360012006c00d1311015e36080030d71005e00b8d971d76056c756400ba096002c90f40518cd2015a027c6c10006400a026c5f908c63efc9c2403988de02da01bc2cd22e6483a016d16f000648d2012c7bf2ad5006e1d4966d0a35004e9048004801b05f46114003856a198c00186b50355000e00d80030cc2197c159800d0cca198c35986b50c9209e473e8037005a0ad401281dd00264bb441b87f5007200044ac40399eee3e4c5cc8de2805b0ad400086b50cc2198c00680130cca192415980390d66197c00d8003006e3aac016855b130900e633086631a7a000a01bc03700723dcc016cc231cfa09e4167823b106e40fc4178f551f2e0da40168f931a9e12a45d886d70ea2114c07e88c9053a0c5c5e78f3904ba2e1201cc7bf1a7a00e44f58049823e305201cc0190072306c0078c1514b22fb455980cf10e6351a01cc171182900de69e8c230032046c73e80e3169600dc169924f015900de36d8e1a80071acc3e680370d660cac0014037801a198c32f86b5006e3dda00dc65f001a006c7654037856a378c0c58f9280371acc3e2832b0d6a1acc00680c90f8a006c069831f0de604a476640259e923d540c58dc28027004c7bc401b8d66308a00bc1bf031605b475440139bca062c7cb400d8d66308c00086b502fa2622000c001001a306a000c0050bfe1d8c0098329000a17fc182813b01b2000400b8bed05220dba00bc13b002e2fb2009c00520f2052409d87c5010a004a00bc00107da005a009c13704f2076400b800d000203640028013006e0a44012803906761eec0f18b110fce006a01cc013184500de1948126804b005c06c840f10e2246c584833b006d006e5878d271421004e0d88013002e00142bb85e322123052009c01b001a000406c801315762d545ec81910b69006e0068c1b02ba0e7c00d87850c2a1bc406c8ab300262d2c00d80d90522001401285b50db631e40c685e3082a2e2a012c017081e21c442787a301b20a4400682bb05fa0bfc028801d0eea1a1c03789048037005c20788711236036438a8036802f003400081cf01b204ec00983d903b2005c190801b02a229ec5668b1108f20d4436888711b6a2c5c3c286150616413a00bc00103b20fa400b83d9001a073c06c813b00260a4401286e51772061c5918a9516c20aec101843b0da221c448d884f273a2ef423e87850c2a1bc4209402583b2005c012403795662e14611939d184d009606c8291002600145c28025230607546114025984602f40098b4b0db60b6200bc13b06762be4000813b0676073c00d8329000a0f6400680d9002629ec5668adb1622013c0248b16801b0364559813b17da00041658fc510e2004c3688b4a800327ac000800d002e009400c800500260134034812f008e035c87192d7006e18043b186ef029a04ec0838038806f03440db910903fa00dc0e484b480d30014316813b009a02ac09b404d865203ea012c005004a18b201cc27d15f1005e006800113d6005c0458131025e001400980d1020a00e42ab9513024100e61fb83510176098c212841d2c5207b4aeb401793d600041fb800501f200340fe81011fb606340d98017224600e4944915e807300143168173028a004c06b86e90e6a077c0bc86830071005e1fb800503fa06cc0809513020a066c1fb800503fa04040b981b71fb6005c01c9307097649cc66d904f01f64db40964039800a18b428b80258e6a03ea00bd073000a004c00b84d90c02067434c80ff24da0f4a00bc06903250036000800d000a03e41ae89eb01320fec19d813b0236023445286931fb6544c0a28173031a005c1d886e703be1e8c01280390a2e03fc14e86b510a6025a01cc9eb07f609e41cf84bb24e614140f486490796) (ReplayFast.packedGroup 6 0x42405b850f15ea02b200fc0070042002400f401b800e0084004801b003f040c084401b800e004400c801b0012100c19581ff028a007a010c00900aa015a00dc011001203f4027812d238e143c0ff803f00a5001e00880090d1e006c2828149003203f4003878d025a1e2423880d50c8a0cac04c81090b8a126418f86d90ad600da003c68f0012001c375832b24c1001e00d8011010607f40368099015607fc09c814501e614140048007039a4264262950f22ee00f4377801f065600740a382530051007e079801d026a3104575806a800f006c0a48499010607f403681090b8a170c04c80ab03fe04e400081050a0a0024aec80250dde105c0c4803d000e481c1798021063e034c57a801f0055008600481cf005a3c040254007800e415200dc68f0012015a008c027001203ac00480270042100c00d801101f50086013800900360082016cc85021900ae0668988803f256405f816b01e2324400f8e2d0ab63892013c113005a009c01580510721009e04181ff004e00b4050402783fa06d4013809b0216152c0208778805b0144b2940278b860422012c1d10181005e5e78771184d004634580572106198ca9a400f93d6002605d800900462fb2004c43f00322964008800b0012309c02684610e2a003a004c0090022002c00c8715158a17e42318a03002e179c5698dcb059e31e4a4488710eda1dac329891b076a1e9a00bca0305d62a0a007c43d091e21c47e285fb2a6652040cc8587087a123c4398fcb103621ec10085e7291251fca0794170b76194c06180450d92239436f40098012008c00c800f0116576408080ab01761e342ed8017004a02740478095004e032c137801d01b601ac04f81470256522401481450e9e157c0d780891ca5009600b81010bb602ec00795d90f1a008c00c81ff028a009403980e9003a01ac04f812b01b5009600b80090176003caec808b015605240058735008e035c983855500ca019c0ed40178012052408085db0176003caec878d011602ac005802300320f640a18735008e4c1c00e806b013e23b420788731036503cadb8b4b00ee01f405e811c8023003c60d400b80022622004c00b029200440eb8009056e01ba008c00b001e005c00882b10011005e0a48293005a02e2008c00f008e044c1dc400b801e005c012801120e6410400592170571004600880170002006419790488023005c0088061056a01d40e1815f022a3852030c06100e238440b68d7c80e305d40af8d7a80c3385c70981671afd009600b800f0032004401280c902ad00960008025065e017e82481bb01ba045409e8e0e804b0a4c39a872b018d005e0078017004a2c2402f800120e6011c71f85b080bf488c39a81aa804b009400bc017001e000460d80711612074c06b8035096e028c02f8061025e02a40528161022a0a0c79a40718002025c8b4800f20e6410430b4033a0e600040238e3f09a22c2200bc00f00020344038801700fe07e40929509006639f401289831fce0e640588bb080ff00049d2806300ba02da00bc017008e07f4036904a80e3003c60d8071007e487c03f81fd01ae048c4c1407f8002025c86780e713de01ba038c00103fe00d4a84406f80e201bc094407180e23aea008c011005e003c000801901be016409040118022005c07a80d68023003c00c800101be1364825863b0706011c02c802f0241003e00880d900b60e44804800f096a41040d0800115ea0c24191807e81b300440e980470057049c0ab401180560044010c1ff0996035c287803f01b1004606881490176025400884bd028206dc0838020824f12f4008402b824e050c0db965300461adc0158404825f04b407f94ae816302c49404129831e3b5203ac0751c2d048e31d86fc81db0704076818502a63ab2076c1c11daa062c75740dd9c1a05dc71040759c260584710402580ea009202ac1d30d820154064c2b5002d01560e9863b0d820acc15a86fd03fd0146011801b012a004425e809b01a203f42ca81b70043026c04380d10a1a02b435885928037027400884bd0136034407e814b0b290046010801b013a024c07684b524e607b40084041841647da010c01b013a0ad40d4401b8082008406486a10035010601080511d5e034404d804100660abc06e859280830154284804080ab026c068802100b600242c985951e8e3c4c81a8cc103da3ccc7b8839904f6048a028c09b00420144068805b0af6073c064801b0a12164c6608eb91d763afc02a8ec0820f1ca407d40ddac7e19940158023230903260108041035102c63bf81c68083052439a80ea8043016c01a80210ce2014a010c001012e39ec0108001012e002474b40218112000404b8ebd01ba022404d8001012e00d4004857b039e194414480412a1232fc0fc80b101a222c401088d9019219f4ab240418002025c02040dd8002025c06e8e4b008307b402040dd8002025c0448f89051200d4004814520ee542481e88d500a23e0c7c5871d0d59032679b8e471df641dc45780b0812f00d403185070145015602a916680ef2f3c5f68a59182a095c5d8404b9b363ac47478ed700963b9a02ad00f0161012e02591ac80570154265802a80ab00ac34781d300ad00ae06e805b013603440a485930056198c80486230e6a4612015c09b01a2164c0a480dd01920154b0f86b10006068c04b850f0055)) (q (ReplayFast.packedGroup 5 0x21cc40d80cf15ca083c05e81450ac2045c9838eac800f118422f8ab3046a2e12000c02317da0264043800103962962000c00101fe001c1978099001e02ac0048c2f029e17940958011172d002604c80ab0016118c00482eb16a10026231800f0016001c0a785e502563ee41918b1c80032f3c011800113122fb400489eb0132004c00a805b07c611741b74015873e001c0048c1b01761e341d0823f003a0f8c00c806b1a9a0cbc5ad40138396021a008c323000f00040e980130e0e02640048007004243f4b168015008e004400b8532800f004c18e8019000200244f5801b0132004c0e9801f01ee41240558dff0092132c0034021863a004a00fc00100261c1c00480d7014e14c200dc2350027008c00489eb1612004c05d8bed07da0244a3c8873182a309c0d280f90166306a009c01b0026296200dc01b0e5a052200dc0010012007c04c802101f6042405581190172072c57a94a30306006a010c1d3003e02640238021015612d2010c00115ea02e200fc001001256440d0401b838a010a00bc001002a00ec05a40118076127a006c07904f2073c08d87150106102c09b8349081a11e41a882c1002e58dc0089221001a1f14046959d2b3e020407790530cca174c2e28069015d003620684530582003200bc2c1188602047f887c518c9004613c8715069204dc13c81cf081a114c160840b0e2a00343e280810b9a335c669871d199500366758ce90379001e52c8c15184e2acc01c8c1a8007004400480030002020c00c814901fa125c24c8c1b0212170c003800d00360c64071810f189203943c680170039006e004801f01fa002c6118ab3184e3f0c5c24007813202ac008800300020064003802f01c6016408f8319065610cc91192d70049001e04c80ab0022000c00c8007017202dc914843300c6488c905809d0049001e08485c50b86026405581490932125c00880030106001c18f810f061e0c0c08c84350866488c00d8032800f007c04c80ab021203f40088003000200640048af50042027400380270232143486980ac804f000c02e81090022000400c80990156007c010809d00f6002407e8007086600960a48ec702b23aac587811114210086ac68391056a0cac02f401f8292125c07e8011000600040418009046a532c0498095006a001c006803302ad006e6248355027e07e2003d22321a20462001c0110032000c00381090292170c2e2810b008e035c24d84cf03fe07f409c803f098a06240e680e1054d001e04c80110006001c00d8085093607fc0fe89830c761bf4076401b8022000c08583b901d9001e06b800381a2006c00080072bb2008400f8003063e) (q (ReplayFast.packedGroup 2 0x408481cb006204240038001170a072c085844f0656002c00189eb14b23054584945b001a20640028fc5184e0024a598ab28013002c00189eb00f2053c2259297031a079406283e518364f6c5e740018002308a003c00118462fb40058109039610fc08585db182a2964b28947b17622d2c003848f2912) (ReplayFast.packedGroup 0 0x1090396001c000800300160c6401840038016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34724 : (runProg 6 (evenMask 217) (s34724,get4 s34724 0) p34724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h38 h60 h62 h64 h80 h88 h102 h103 h104 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4609 u38 38) u60 60) u102 102) u124 124)
  have u81 := (R (R (R (R Z4610 u38 38) u60 60) u102 102) u124 124)
  have u33 := (R (R (R (R Z4611 u38 38) u60 60) u102 102) u124 124)
  have u97 := (R (R (R (R Z4612 u38 38) u60 60) u102 102) u124 124)
  have good : Claims4 f s34724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5064 u38 38) u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1453,(R (R Z5754 u38 38) u102 102),Z1453,Z1453⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6940 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z163,Z3633,Z163,Z163⟩,⟨Z997,Z5215,Z997,Z997⟩,⟨(R u93 Z1594 93),Z6132,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z331,Z3854,Z331,Z331⟩,⟨(R u88 Z1175 88),Z5378,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1837,Z6408,Z1837,Z1837⟩,⟨(R u103 Z2819 103),Z7496,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z506,Z4861,Z506,Z506⟩,⟨Z1344,(R (R Z5553 u38 38) u102 102),Z1344,Z1344⟩,⟨Z2197,(R (R Z6733 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3042,Z7754,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z724,Z5105,Z724,Z724⟩,⟨(R u93 Z1488 93),(R (R (R (R Z5808 u38 38) u60 60) u102 102) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7016 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z189,Z3690,Z189,Z189⟩,⟨Z1024,Z5261,Z1024,Z1024⟩,⟨(R (R Z1733 u33 33) u38 38),(R (R Z6234 u16 16) u80 80),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨Z2628,(R (R Z7440 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z360,Z3883,Z360,Z360⟩,⟨(R u88 Z1233 88),(R (R Z5434 u38 38) u102 102),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u109 Z1917 109),Z6512,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7558,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4912 u38 38) u102 102),Z535,Z535⟩,⟨Z1362,(R (R Z5605 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2244,Z6793,Z2244,Z2244⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7820 u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z920,(R (R Z5139 u38 38) u102 102),Z920,Z920⟩,⟨(R u29 Z1505 29),Z5968,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z255,Z3760,Z255,Z255⟩,⟨(R u93 Z1070 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6308 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2679 u124 124),(R (R Z7458 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4758,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1249 88),(R (R Z5470 u60 60) u124 124),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z6576 u108 108),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u113 Z2921 113),Z7620,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,Z4959,Z557,Z557⟩,⟨Z1395,Z5656,Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z6829,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3581,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z957 u17 17),Z5177,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1556 29),Z6020,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3813,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u88 Z1125 88),(R (R Z5349 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1821,(R (R Z6340 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2764,(R (R Z7474 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z486,(R (R Z4817 u38 38) u102 102),Z486,Z486⟩,⟨Z1311,(R (R Z5518 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2156,(R Z6648 u108 108),Z2156,Z2156⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7712 u108 108),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z581,Z5011,Z581,Z581⟩,⟨Z1418,(R (R Z5708 u38 38) u102 102),Z1418,Z1418⟩,⟨(R u45 Z2333 45),(R Z6857 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3397,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5075,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1463 u124 124),(R (R Z5771 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2420 109),(R Z6985 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z167,Z3641,Z167,Z167⟩,⟨Z1004,(R (R Z5226 u38 38) u102 102),Z1004,Z1004⟩,⟨(R (R Z1627 u16 16) u24 24),Z6164,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2591 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3866,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1180 88),(R (R (R (R Z5387 u38 38) u60 60) u102 102) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1854,(R Z6424 u108 108),Z1854,Z1854⟩,⟨(R u103 Z2827 103),(R Z7515 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z510,(R (R (R (R Z4873 u38 38) u60 60) u102 102) u124 124),Z510,Z510⟩,⟨Z1348,Z5566,Z1348,Z1348⟩,⟨Z2209,Z6770,Z2209,Z2209⟩,⟨(R Z3046 u124 124),(R Z7776 u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z748 u16 16),Z5115,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z7075 u16 16) u80 80) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z193,Z3719,Z193,Z193⟩,⟨(R u88 Z1028 88),(R (R Z5268 u38 38) u102 102),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6256,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2651,(R (R Z7444 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4734,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1237 88),Z5447,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u103 Z2021 103),Z6528,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2871,(R Z7581 u108 108),Z2871,Z2871⟩⟩,⟨⟨Z541,(R (R Z4934 u60 60) u124 124),Z541,Z541⟩,⟨Z1370,(R (R Z5614 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2253,Z6800,Z2253,Z2253⟩,⟨(R Z3237 u61 61),(R Z7847 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3524,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,Z5147,Z927,Z927⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5976,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2522,(R Z7240 u104 104),Z2522,Z2522⟩⟩,⟨⟨(R Z269 u38 38),Z3765,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1083 93),(R (R Z5318 u38 38) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z6316 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2687 49),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z465,(R (R Z4781 u60 60) u124 124),Z465,Z465⟩,⟨(R u88 Z1253 88),(R (R Z5477 u38 38) u102 102),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u45 Z2096 45),Z6588,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2934 113),(R Z7689 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,Z4968,Z562,Z562⟩,⟨Z1403,(R (R Z5669 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u109 Z2319 109),Z6834,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z967,(R (R Z5187 u60 60) u124 124),Z967,Z967⟩,⟨(R u29 Z1566 29),Z6036,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2554 113),Z7351,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3820,Z300,Z300⟩,⟨(R u88 Z1134 88),(R (R Z5354 u38 38) u102 102),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1825,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1825,Z1825⟩,⟨(R Z2783 u102 102),(R (R Z7481 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z492,Z4831,Z492,Z492⟩,⟨Z1322,Z5526,Z1322,Z1322⟩,⟨Z2179,Z6664,Z2179,Z2179⟩,⟨Z2999,(R Z7722 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5025 u38 38) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,(R (R Z5719 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u109 Z2356 109),(R Z6863 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z695 u16 16),(R (R Z5085 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5796 u38 38) u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2424 109),(R Z7001 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z178,Z3647,Z178,Z178⟩,⟨(R u88 Z1016 88),(R (R Z5238 u38 38) u102 102),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6192,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3875,Z343,Z343⟩,⟨Z1190,(R (R Z5405 u60 60) u124 124),Z1190,Z1190⟩,⟨(R Z1867 u104 104),Z6436,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2833 103),(R Z7521 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z518,(R (R Z4891 u60 60) u124 124),Z518,Z518⟩,⟨Z1353,Z5576,Z1353,Z1353⟩,⟨Z2235,(R (R Z6783 u16 16) u80 80),Z2235,Z2235⟩,⟨(R Z3050 u124 124),(R (R Z7797 u104 104) u108 108),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),Z5123,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3730,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1032 88),(R (R Z5281 u38 38) u102 102),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1758,Z6276,Z1758,Z1758⟩,⟨Z2660,(R (R Z7448 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u88 Z391 88),Z4740,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 Z1241 88),Z5453,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6542 u108 108),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u88 Z2879 88),(R Z7587 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z545,(R (R Z4943 u38 38) u102 102),Z545,Z545⟩,⟨Z1383,(R (R (R (R Z5622 u38 38) u60 60) u102 102) u124 124),Z1383,Z1383⟩,⟨(R Z2266 u60 60),Z6807,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z931 u81 81),(R (R Z5154 u60 60) u124 124),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1529 93),Z5992,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2526 49),(R Z7272 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3773,Z276,Z276⟩,⟨Z1101,Z5329,Z1101,Z1101⟩,⟨Z1799,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1799,Z1799⟩,⟨(R u113 Z2720 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z4789,Z475,Z475⟩,⟨(R u93 Z1281 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z6604 u104 104) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2952 62),(R Z7698 u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z567,Z4978,Z567,Z567⟩,⟨Z1409,(R (R Z5679 u38 38) u102 102),Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R Z6841 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩⟩,⟨⟨⟨Z139,Z3614,Z139,Z139⟩,⟨(R Z984 u81 81),Z5198,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u93 Z1580 93),Z6060,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),(R Z7375 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,Z3827,Z308,Z308⟩,⟨Z1140,(R (R Z5364 u38 38) u102 102),Z1140,Z1140⟩,⟨Z1829,Z6360,Z1829,Z1829⟩,⟨Z2787,(R (R Z7486 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z498,Z4842,Z498,Z498⟩,⟨Z1329,Z5535,Z1329,Z1329⟩,⟨(R Z2184 u108 108),Z6680,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3018,Z7738,Z3018,Z3018⟩⟩,⟨⟨Z599,Z5038,Z599,Z599⟩,⟨(R Z1439 u60 60),Z5732,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2382,(R Z6873 u64 64),Z2382,Z2382⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨Z35,Z3451,Z35,Z35⟩,⟨(R Z719 u80 80),Z5096,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5803 u38 38) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2456 u64 64),(R Z7010 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z184,Z3665,Z184,Z184⟩,⟨(R u88 Z1020 88),(R (R Z5249 u38 38) u102 102),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u88 Z1647 88),Z6216,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2615 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z347,Z3879,Z347,Z347⟩,⟨(R u88 Z1229 88),(R (R Z5422 u38 38) u102 102),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1871,Z6496,Z1871,Z1871⟩,⟨Z2843,(R Z7546 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z525,Z4907,Z525,Z525⟩,⟨Z1357,Z5588,Z1357,Z1357⟩,⟨(R Z2239 u108 108),(R (R Z6787 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7801 u104 104) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,(R (R Z5129 u38 38) u102 102),Z894,Z894⟩,⟨(R u29 Z1501 29),(R (R Z5870 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7192 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3741,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1039,(R (R Z5295 u60 60) u124 124),Z1039,Z1039⟩,⟨(R Z1762 u97 97),(R (R Z6296 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2675 u124 124),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4745,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1245 88),Z5463,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2047,Z6552,Z2047,Z2047⟩,⟨Z2893,(R (R Z7605 u104 104) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z550,Z4952,Z550,Z550⟩,⟨Z1391,(R (R Z5647 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u45 Z2305 45),Z6812,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,(R (R (R (R Z5162 u38 38) u60 60) u102 102) u124 124),Z936,Z936⟩,⟨(R Z1552 u126 126),Z6006,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2530 49),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z287,Z3799,Z287,Z287⟩,⟨(R Z1119 u24 24),Z5335,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1815 u97 97),(R (R Z6332 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u62 Z2743 62),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z481,(R (R Z4804 u38 38) u102 102),Z481,Z481⟩,⟨(R u93 Z1293 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,(R Z6632 u108 108),Z2136,Z2136⟩,⟨(R Z2970 u60 60),(R Z7707 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z574,Z4992,Z574,Z574⟩,⟨Z1413,(R (R Z5695 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2328 109),(R Z6849 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3323⟩⟩,⟨⟨⟨Z158,Z3618,Z158,Z158⟩,⟨Z989,Z5204,Z989,Z989⟩,⟨(R u93 Z1590 93),Z6092,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3845,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1167,(R (R Z5370 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1833,(R Z6376 u108 108),Z1833,Z1833⟩,⟨(R Z2808 u39 39),Z7491,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z502,Z4855,Z502,Z502⟩,⟨Z1335,(R (R Z5542 u38 38) u102 102),Z1335,Z1335⟩,⟨(R Z2188 u108 108),(R (R Z6716 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3024 u60 60),(R Z7745 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5055 u60 60) u124 124),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1445,Z5742,Z1445,Z1445⟩,⟨(R u45 Z2394 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5070 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1456,(R (R Z5757 u38 38) u102 102),Z1456,Z1456⟩,⟨(R u109 Z2411 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z164,Z3635,Z164,Z164⟩,⟨Z998,(R (R Z5219 u60 60) u124 124),Z998,Z998⟩,⟨(R u93 Z1595 93),Z6136,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2588 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3855,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1177 88),(R (R Z5379 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1838,Z6412,Z1838,Z1838⟩,⟨(R u103 Z2821 103),Z7498,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z507,(R (R Z4865 u60 60) u124 124),Z507,Z507⟩,⟨Z1345,(R (R Z5555 u38 38) u102 102),Z1345,Z1345⟩,⟨Z2198,(R (R Z6749 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3043,(R (R Z7769 u104 104) u108 108),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z745 u16 16),(R (R Z5106 u38 38) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1489 93),(R (R (R (R Z5811 u38 38) u60 60) u102 102) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7071 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z190,Z3691,Z190,Z190⟩,⟨Z1025,Z5264,Z1025,Z1025⟩,⟨(R (R Z1734 u33 33) u38 38),(R (R Z6236 u16 16) u80 80),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2647,(R (R Z7441 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z366,Z3885,Z366,Z366⟩,⟨(R u88 Z1234 88),(R (R Z5440 u60 60) u124 124),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u103 Z2015 103),Z6516,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2867,(R Z7560 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z536,Z4915,Z536,Z536⟩,⟨Z1365,Z5607,Z1365,Z1365⟩,⟨Z2246,Z6795,Z2246,Z2246⟩,⟨Z3211,(R Z7821 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3505,Z87,Z87⟩,⟨Z923,Z5141,Z923,Z923⟩,⟨(R u29 Z1506 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z258,Z3762,Z258,Z258⟩,⟨(R u93 Z1076 93),Z5309,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6310 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2680 u124 124),(R (R Z7459 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z455,Z4761,Z455,Z455⟩,⟨(R u88 Z1250 88),(R (R Z5474 u38 38) u102 102),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6578,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u113 Z2927 113),(R Z7622 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z559,Z4960,Z559,Z559⟩,⟨Z1396,(R (R Z5660 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2316 109),(R Z6831 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z959 u17 17),Z5179,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1557 29),Z6024,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2551 113),Z7323,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3814,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1127,Z5351,Z1127,Z1127⟩,⟨Z1822,(R (R Z6341 u16 16) u80 80),Z1822,Z1822⟩,⟨Z2773,(R (R Z7477 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z488,Z4819,Z488,Z488⟩,⟨Z1316,Z5521,Z1316,Z1316⟩,⟨Z2159,(R (R Z6652 u64 64) u108 108),Z2159,Z2159⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7714 u108 108),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z585,(R (R Z5012 u38 38) u102 102),Z585,Z585⟩,⟨Z1419,Z5710,Z1419,Z1419⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6858 u104 104),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5078,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1464 u124 124),(R (R Z5776 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2421 109),(R Z6993 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z172,Z3642,Z172,Z172⟩,⟨Z1005,(R (R Z5232 u60 60) u124 124),Z1005,Z1005⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6174 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2602 113),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,Z3868,Z340,Z340⟩,⟨(R u88 Z1181 88),(R (R Z5389 u38 38) u102 102),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1860,Z6426,Z1860,Z1860⟩,⟨(R u103 Z2829 103),Z7516,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z511,(R (R Z4875 u38 38) u102 102),Z511,Z511⟩,⟨Z1349,(R (R Z5569 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2211,(R (R Z6779 u16 16) u80 80),Z2211,Z2211⟩,⟨(R Z3047 u124 124),(R Z7777 u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z767,Z5116,Z767,Z767⟩,⟨(R u93 Z1493 93),Z5842,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7077 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z194,Z3722,Z194,Z194⟩,⟨Z1029,(R (R Z5274 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1752,Z6260,Z1752,Z1752⟩,⟨(R Z2652 u60 60),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z380,Z4737,Z380,Z380⟩,⟨(R u88 Z1238 88),Z5448,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u103 Z2022 103),Z6534,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u88 Z2873 88),Z7582,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z542,Z4936,Z542,Z542⟩,⟨Z1380,(R (R Z5618 u38 38) u102 102),Z1380,Z1380⟩,⟨Z2255,Z6801,Z2255,Z2255⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3527,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,(R (R Z5148 u38 38) u102 102),Z928,Z928⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5978,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2523 49),(R Z7258 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3767,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1088 93),Z5323,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z1796 103),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2688 49),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z466,Z4783,Z466,Z466⟩,⟨Z1254,(R (R (R (R Z5478 u38 38) u60 60) u102 102) u124 124),Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z6592,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),(R Z7690 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z563,Z4973,Z563,Z563⟩,⟨Z1406,(R (R Z5673 u38 38) u102 102),Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z6836,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,Z5189,Z970,Z970⟩,⟨(R u29 Z1567 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),(R Z7362 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z302,Z3821,Z302,Z302⟩,⟨(R u88 Z1135 88),Z5359,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1826,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1826,Z1826⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z495,(R (R Z4835 u60 60) u124 124),Z495,Z495⟩,⟨Z1323,(R (R Z5529 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2180,Z6668,Z2180,Z2180⟩,⟨Z3011,Z7724,Z3011,Z3011⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R (R Z5026 u38 38) u60 60) u102 102) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1427,(R (R Z5721 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u109 Z2359 109),(R Z6864 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z714,Z5090,Z714,Z714⟩,⟨(R u29 Z1473 29),(R (R Z5798 u38 38) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,(R Z7002 u108 108),Z2435,Z2435⟩⟩,⟨⟨Z181,Z3649,Z181,Z181⟩,⟨Z1017,Z5243,Z1017,Z1017⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6200,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3876,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1193,Z5411,Z1193,Z1193⟩,⟨(R Z1868 u108 108),Z6440,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2835,Z7522,Z2835,Z2835⟩⟩,⟨⟨Z519,(R (R Z4895 u60 60) u124 124),Z519,Z519⟩,⟨Z1354,(R (R Z5578 u60 60) u124 124),Z1354,Z1354⟩,⟨(R Z2236 u108 108),(R (R Z6784 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3051,(R (R Z7798 u104 104) u108 108),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),(R (R Z5124 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),(R (R Z7151 u64 64) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1033 88),(R (R (R (R Z5282 u38 38) u60 60) u102 102) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R Z1759 u97 97) u102 102),Z6280,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2667,(R (R Z7450 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4741,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u88 Z1242 88),(R (R Z5455 u38 38) u102 102),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6544 u108 108),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u88 Z2881 88),Z7588,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z546,Z4948,Z546,Z546⟩,⟨Z1388,(R (R Z5624 u38 38) u102 102),Z1388,Z1388⟩,⟨(R Z2267 u60 60),Z6808,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z932 u81 81),(R (R Z5158 u38 38) u102 102),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1531 93),Z5996,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z281,Z3793,Z281,Z281⟩,⟨Z1114,Z5330,Z1114,Z1114⟩,⟨Z1800,(R (R Z6326 u16 16) u80 80),Z1800,Z1800⟩,⟨Z2731,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z2731,Z2731⟩⟩,⟨⟨Z476,(R (R Z4790 u38 38) u102 102),Z476,Z476⟩,⟨(R u93 Z1286 93),Z5493,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R Z6608 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2953 62),Z7703,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z568,(R (R Z4982 u38 38) u102 102),Z568,Z568⟩,⟨Z1410,Z5687,Z1410,Z1410⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3319⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨(R Z985 u81 81),(R (R Z5199 u38 38) u102 102),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u93 Z1581 93),Z6068,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2574,(R Z7377 u108 108),Z2574,Z2574⟩⟩,⟨⟨Z314,Z3829,Z314,Z314⟩,⟨Z1146,Z5366,Z1146,Z1146⟩,⟨Z1830,Z6364,Z1830,Z1830⟩,⟨Z2796,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z499,(R (R Z4846 u60 60) u124 124),Z499,Z499⟩,⟨Z1330,Z5538,Z1330,Z1330⟩,⟨(R Z2185 u108 108),Z6696,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3021 u60 60),(R (R Z7741 u104 104) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z605,(R (R Z5039 u60 60) u124 124),Z605,Z605⟩,⟨Z1440,(R (R Z5735 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2383 45),Z6875,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3452,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z720 u80 80),Z5098,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1485 93),(R (R (R (R Z5804 u38 38) u60 60) u102 102) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2457 u16 16),(R Z7011 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z185,Z3668,Z185,Z185⟩,⟨(R u88 Z1021 88),(R (R Z5255 u60 60) u124 124),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u88 Z1650 88),Z6220,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2616 113),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨(R u88 Z1230 88),Z5424,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),Z6500,(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,⟨Z2846,(R Z7548 u108 108),Z2846,Z2846⟩⟩,⟨⟨Z530,Z4908,Z530,Z530⟩,⟨Z1358,(R (R Z5595 u60 60) u124 124),Z1358,Z1358⟩,⟨(R Z2240 u108 108),(R (R Z6788 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7807 u64 64) u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z906 u17 17),Z5131,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1502 29),Z5956,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨(R u29 Z1044 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6298 u16 16) u80 80),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z2676 u124 124),(R (R (R Z7454 u16 16) u80 80) u108 108),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4748 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1246 88),(R (R Z5464 u38 38) u102 102),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2048,Z6564,Z2048,Z2048⟩,⟨(R u49 Z2895 49),(R Z7606 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,Z4953,Z551,Z551⟩,⟨Z1392,Z5649,Z1392,Z1392⟩,⟨(R (R u45 Z2312 45) u61 61),Z6813,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3298⟩⟩,⟨⟨⟨Z113,Z3572,Z113,Z113⟩,⟨Z941,(R (R Z5164 u38 38) u102 102),Z941,Z941⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨(R u49 Z2531 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3800,Z290,Z290⟩,⟨(R Z1121 u24 24),(R (R Z5337 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1818,(R (R Z6334 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u62 Z2749 62),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z482,Z4806,Z482,Z482⟩,⟨(R Z1304 u81 81),(R (R Z5507 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2150,(R Z6636 u108 108),Z2150,Z2150⟩,⟨Z2982,(R Z7708 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z575,(R (R Z4999 u60 60) u124 124),Z575,Z575⟩,⟨Z1414,(R (R Z5702 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2329,Z6850,Z2329,Z2329⟩,Z3325⟩⟩,⟨⟨⟨Z159,Z3619,Z159,Z159⟩,⟨Z991,(R (R Z5205 u60 60) u124 124),Z991,Z991⟩,⟨(R u93 Z1591 93),Z6096,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z328,Z3847,Z328,Z328⟩,⟨(R Z1169 u24 24),(R (R Z5373 u38 38) u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1834,Z6378,Z1834,Z1834⟩,⟨(R Z2810 u39 39),Z7492,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z503,(R (R Z4856 u60 60) u124 124),Z503,Z503⟩,⟨Z1336,Z5544,Z1336,Z1336⟩,⟨Z2189,Z6722,Z2189,Z2189⟩,⟨Z3037,(R (R Z7747 u64 64) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R Z615 u108 108),Z5058,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1447,(R (R Z5747 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u45 Z2395 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3393,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5072,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1461 u124 124),(R (R (R (R Z5758 u38 38) u60 60) u102 102) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2412 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z165,Z3637,Z165,Z165⟩,⟨Z999,Z5221,Z999,Z999⟩,⟨Z1604,(R Z6144 u108 108),Z1604,Z1604⟩,⟨(R u49 Z2589 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z334,Z3857,Z334,Z334⟩,⟨(R u88 Z1178 88),(R (R Z5383 u38 38) u102 102),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1847,Z6416,Z1847,Z1847⟩,⟨Z2822,(R Z7500 u64 64),Z2822,Z2822⟩⟩,⟨⟨Z508,(R (R Z4869 u38 38) u102 102),Z508,Z508⟩,⟨Z1346,(R (R (R (R Z5556 u38 38) u60 60) u102 102) u124 124),Z1346,Z1346⟩,⟨Z2199,(R (R Z6764 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3044,(R Z7770 u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z746 u16 16),(R (R Z5112 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5813 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7072 u16 16) u80 80),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z191,Z3710,Z191,Z191⟩,⟨(R u88 Z1026 88),(R (R Z5265 u60 60) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6244,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R Z2649 u60 60),(R (R Z7442 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3886,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1235 88),Z5442,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u103 Z2016 103),Z6520,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2868,Z7578,Z2868,Z2868⟩⟩,⟨⟨Z537,(R (R Z4918 u60 60) u124 124),Z537,Z537⟩,⟨Z1368,(R (R Z5608 u38 38) u102 102),Z1368,Z1368⟩,⟨Z2247,Z6796,Z2247,Z2247⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7824 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z88,Z88⟩,⟨Z924,Z5144,Z924,Z924⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5972 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2515 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3763,Z261,Z261⟩,⟨(R u93 Z1077 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6312 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2681,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z459,(R (R Z4765 u60 60) u124 124),Z459,Z459⟩,⟨(R u88 Z1251 88),(R (R Z5475 u38 38) u102 102),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u45 Z2084 45),Z6580,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R Z7626 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z560,(R (R Z4963 u60 60) u124 124),Z560,Z560⟩,⟨Z1400,Z5662,Z1400,Z1400⟩,⟨(R u109 Z2317 109),(R Z6832 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z960 u17 17),(R (R Z5180 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1564 29),(R Z6028 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),Z7344,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3816,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u88 Z1132 88),Z5352,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1823,(R (R Z6342 u16 16) u80 80),Z1823,Z1823⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z489,(R (R Z4823 u60 60) u124 124),Z489,Z489⟩,⟨Z1317,Z5522,Z1317,Z1317⟩,⟨Z2170,Z6656,Z2170,Z2170⟩,⟨(R Z2997 u126 126),(R Z7716 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z5018 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,(R (R Z5714 u60 60) u124 124),Z1421,Z1421⟩,⟨(R u45 Z2336 45),(R Z6860 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z671,(R (R Z5079 u38 38) u102 102),Z671,Z671⟩,⟨(R Z1465 u124 124),(R (R Z5783 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6994 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z175,Z3644,Z175,Z175⟩,⟨Z1009,Z5234,Z1009,Z1009⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6176 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3873,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1183 88),Z5399,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6428,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u103 Z2830 103),Z7517,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z512,(R (R Z4886 u60 60) u124 124),Z512,Z512⟩,⟨Z1350,Z5571,Z1350,Z1350⟩,⟨Z2212,(R (R Z6780 u16 16) u80 80),Z2212,Z2212⟩,⟨(R Z3048 u124 124),Z7782,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z768,Z5117,Z768,Z768⟩,⟨(R u93 Z1494 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R Z7079 u16 16) u80 80),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3725,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1030,(R (R Z5278 u38 38) u102 102),Z1030,Z1030⟩,⟨Z1753,(R Z6268 u108 108),Z1753,Z1753⟩,⟨(R Z2653 u60 60),(R (R (R Z7446 u16 16) u80 80) u108 108),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u88 Z382 88),Z4738,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1239 88),Z5450,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6536,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u88 Z2875 88),Z7583,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z543,Z4938,Z543,Z543⟩,⟨Z1381,(R (R Z5619 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2257,Z6803,Z2257,Z2257⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z929,Z5150,Z929,Z929⟩,⟨(R u93 Z1527 93),Z5980,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),(R Z7269 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3769,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1091 u81 81),(R (R Z5324 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z1797 103),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2708 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,Z4786,Z471,Z471⟩,⟨(R u29 Z1255 29),(R (R Z5480 u38 38) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z6596,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,Z7691,Z2942,Z2942⟩⟩,⟨⟨Z564,Z4975,Z564,Z564⟩,⟨Z1407,(R (R Z5676 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u109 Z2321 109),(R Z6838 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,(R (R Z5191 u60 60) u124 124),Z979,Z979⟩,⟨(R u29 Z1568 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2556 113),Z7364,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z305,Z3823,Z305,Z305⟩,⟨(R u88 Z1137 88),(R (R Z5360 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1827,Z6350,Z1827,Z1827⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7484 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z496,Z4837,Z496,Z496⟩,⟨Z1325,Z5531,Z1325,Z1325⟩,⟨Z2182,(R Z6672 u64 64),Z2182,Z2182⟩,⟨Z3016,(R Z7731 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z593,(R (R Z5028 u38 38) u102 102),Z593,Z593⟩,⟨Z1430,(R (R (R (R Z5722 u38 38) u60 60) u102 102) u124 124),Z1430,Z1430⟩,⟨(R u109 Z2362 109),Z6869,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3433,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z715,(R (R Z5093 u38 38) u102 102),Z715,Z715⟩,⟨(R u29 Z1477 29),(R (R (R (R Z5799 u38 38) u60 60) u102 102) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2440,Z7003,Z2440,Z2440⟩⟩,⟨⟨Z182,Z3651,Z182,Z182⟩,⟨Z1018,(R (R Z5244 u60 60) u124 124),Z1018,Z1018⟩,⟨(R u88 Z1637 88),(R Z6204 u104 104),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2613 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3877,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1200,(R (R Z5412 u60 60) u124 124),Z1200,Z1200⟩,⟨(R (R Z1869 u104 104) u108 108),Z6444,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2840,(R Z7524 u108 108),Z2840,Z2840⟩⟩,⟨⟨Z522,(R (R Z4898 u60 60) u124 124),Z522,Z522⟩,⟨Z1355,(R (R Z5581 u60 60) u124 124),Z1355,Z1355⟩,⟨(R Z2237 u108 108),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7799 u104 104) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z774 u80 80),Z5126,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1499 93),Z5859,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2496 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1034 88),(R (R Z5284 u38 38) u102 102),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6288,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2670,(R (R Z7451 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4742 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1243 88),Z5457,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6546,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u88 Z2884 88),(R Z7598 u108 108),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z547,(R (R Z4949 u60 60) u124 124),Z547,Z547⟩,⟨Z1389,(R (R Z5635 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u45 Z2297 45),Z6809,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3559,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z933 u81 81),(R (R Z5159 u38 38) u102 102),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1532 93),(R Z6000 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2528 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z284,Z3794,Z284,Z284⟩,⟨(R Z1117 u24 24),(R (R Z5331 u38 38) u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1808 103),(R (R Z6328 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2734,(R (R (R Z7468 u16 16) u80 80) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z477,(R (R Z4796 u60 60) u124 124),Z477,Z477⟩,⟨(R u93 Z1287 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),(R Z6612 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2964 62),(R (R Z7705 u104 104) u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z569,(R (R Z4988 u60 60) u124 124),Z569,Z569⟩,⟨Z1411,(R (R Z5690 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u109 Z2325 109),Z6843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3320⟩⟩,⟨⟨⟨Z147,Z3616,Z147,Z147⟩,⟨(R Z986 u81 81),Z5201,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u93 Z1582 93),Z6080,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,Z7386,Z2575,Z2575⟩⟩,⟨⟨Z317,Z3830,Z317,Z317⟩,⟨Z1148,Z5367,Z1148,Z1148⟩,⟨Z1831,Z6366,Z1831,Z1831⟩,⟨Z2802,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z500,Z4848,Z500,Z500⟩,⟨Z1332,(R (R Z5539 u60 60) u124 124),Z1332,Z1332⟩,⟨(R Z2186 u108 108),Z6704,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3022 u60 60),(R Z7742 u104 104),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5044 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1441,Z5737,Z1441,Z1441⟩,⟨(R u45 Z2385 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3454,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z721 u80 80),(R (R Z5099 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5806 u38 38) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7014 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z187,Z3670,Z187,Z187⟩,⟨(R u88 Z1022 88),Z5257,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1655 u80 80),Z6224,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2617 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨(R u88 Z1231 88),(R (R Z5428 u60 60) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6504 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2852,Z7554,Z2852,Z2852⟩⟩,⟨⟨Z531,Z4909,Z531,Z531⟩,⟨Z1359,Z5597,Z1359,Z1359⟩,⟨Z2241,(R (R Z6791 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7809 u104 104),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z907 u17 17),(R (R Z5135 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1503 29),Z5960,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R u29 Z1057 29),Z5302,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1765,(R (R Z6300 u16 16) u80 80),Z1765,Z1765⟩,⟨Z2677,(R (R Z7455 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z441 65),Z4750,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1247 88),Z5466,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2049,(R Z6572 u104 104),Z2049,Z2049⟩,⟨(R u49 Z2902 49),(R (R Z7611 u64 64) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z555,Z4955,Z555,Z555⟩,⟨Z1393,(R (R Z5651 u60 60) u124 124),Z1393,Z1393⟩,⟨(R u109 Z2313 109),Z6815,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z954,Z5172,Z954,Z954⟩,⟨(R u29 Z1554 29),Z6012,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z294,Z3810,Z294,Z294⟩,⟨(R u88 Z1122 88),Z5339,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1819,(R (R Z6336 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u62 Z2752 62),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z483,(R (R Z4810 u60 60) u124 124),Z483,Z483⟩,⟨Z1307,Z5511,Z1307,Z1307⟩,⟨Z2151,(R Z6640 u108 108),Z2151,Z2151⟩,⟨Z2992,(R Z7709 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z579,(R (R Z5003 u38 38) u102 102),Z579,Z579⟩,⟨Z1415,Z5704,Z1415,Z1415⟩,⟨(R u45 Z2330 45),Z6851,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3326⟩⟩,⟨⟨⟨Z160,Z3620,Z160,Z160⟩,⟨Z992,Z5207,Z992,Z992⟩,⟨(R u93 Z1592 93),Z6120,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z3848,Z329,Z329⟩,⟨(R Z1170 u24 24),Z5376,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1835,Z6392,Z1835,Z1835⟩,⟨(R Z2813 u39 39),(R Z7494 u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z504,Z4858,Z504,Z504⟩,⟨Z1337,(R (R Z5548 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2192,(R Z6723 u104 104),Z2192,Z2192⟩,⟨Z3038,(R Z7748 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5060,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1450,Z5749,Z1450,Z1450⟩,⟨(R u45 Z2398 45),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3395,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5073,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u124 124),(R (R Z5760 u38 38) u102 102),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z166,Z3639,Z166,Z166⟩,⟨Z1003,Z5223,Z1003,Z1003⟩,⟨Z1606,Z6148,Z1606,Z1606⟩,⟨(R u49 Z2590 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3861,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1179 88),(R (R Z5386 u38 38) u102 102),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1848,(R Z6420 u104 104),Z1848,Z1848⟩,⟨(R u103 Z2823 103),Z7512,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z509,(R (R Z4872 u38 38) u102 102),Z509,Z509⟩,⟨Z1347,(R (R Z5558 u38 38) u102 102),Z1347,Z1347⟩,⟨Z2205,Z6766,Z2205,Z2205⟩,⟨Z3045,(R Z7774 u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z747 u16 16),Z5114,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R (R Z5815 u38 38) u60 60) u102 102) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩⟩,⟨⟨Z192,Z3716,Z192,Z192⟩,⟨(R u88 Z1027 88),Z5267,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1736 u33 33),Z6252,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2650 u60 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4733,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1236 88),(R (R Z5445 u38 38) u102 102),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 Z2019 103),Z6524,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u88 Z2870 88),(R Z7580 u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z539,Z4926,Z539,Z539⟩,⟨Z1369,Z5611,Z1369,Z1369⟩,⟨Z2249,(R Z6799 u108 108),Z2249,Z2249⟩,⟨(R (R Z3235 u61 61) u64 64),Z7834,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3512,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,(R (R Z5145 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1508 29),Z5974,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7218,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z264,Z3764,Z264,Z264⟩,⟨(R u93 Z1082 93),Z5316,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1789 u33 33),(R (R Z6314 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7461 u16 16) u80 80) u104 104) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z460,(R (R Z4775 u38 38) u102 102),Z460,Z460⟩,⟨(R u88 Z1252 88),(R (R Z5476 u38 38) u102 102),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u45 Z2095 45),Z6584,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2933 113),Z7688,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z561,Z4965,Z561,Z561⟩,⟨Z1401,Z5666,Z1401,Z1401⟩,⟨(R u109 Z2318 109),Z6833,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z962 u17 17),(R (R Z5184 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1565 29),Z6032,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),(R Z7346 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3818,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u88 Z1133 88),Z5353,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1824,(R (R Z6344 u16 16) u80 80),Z1824,Z1824⟩,⟨(R Z2782 u126 126),(R (R Z7480 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z491,Z4826,Z491,Z491⟩,⟨Z1321,(R (R Z5523 u38 38) u102 102),Z1321,Z1321⟩,⟨Z2171,Z6660,Z2171,Z2171⟩,⟨(R (R Z2998 u124 124) u126 126),Z7718,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5023 u38 38) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1424,(R (R Z5718 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6862 u64 64) u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z694 u16 16),Z5083,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5787 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6995,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z176,Z3645,Z176,Z176⟩,⟨(R Z1010 u24 24),Z5236,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6184,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3874,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1184 88),(R (R Z5400 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6432,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u103 Z2832 103),Z7519,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z515,Z4888,Z515,Z515⟩,⟨Z1352,(R (R Z5574 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2229,(R (R Z6782 u16 16) u80 80),Z2229,Z2229⟩,⟨(R Z3049 u124 124),Z7785,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),Z5121,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R Z7080 u16 16) u80 80),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3726,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1031,(R (R Z5279 u38 38) u102 102),Z1031,Z1031⟩,⟨Z1754,Z6272,Z1754,Z1754⟩,⟨(R Z2654 u60 60),(R (R Z7447 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u88 Z385 88),Z4739,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1240 88),(R (R Z5451 u60 60) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6540 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2877,Z7585,Z2877,Z2877⟩⟩,⟨⟨Z544,Z4942,Z544,Z544⟩,⟨Z1382,(R (R Z5621 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2260,(R Z6805 u64 64),Z2260,Z2260⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z930 u81 81),Z5153,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1528 93),Z5988,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),(R (R Z7271 u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z275,Z3771,Z275,Z275⟩,⟨Z1095,Z5327,Z1095,Z1095⟩,⟨(R u103 Z1798 103),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2719 113),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z4787,Z472,Z472⟩,⟨(R Z1278 u17 17),Z5488,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u109 Z2116 109),(R (R Z6602 u104 104) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z7692,Z2946,Z2946⟩⟩,⟨⟨Z565,(R (R Z4976 u60 60) u124 124),Z565,Z565⟩,⟨Z1408,(R (R (R (R Z5677 u38 38) u60 60) u102 102) u124 124),Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R Z6840 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z983 u81 81),Z5194,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u29 Z1569 29),Z6052,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2557 113),(R (R Z7370 u104 104) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z306,Z3825,Z306,Z306⟩,⟨Z1138,Z5363,Z1138,Z1138⟩,⟨Z1828,Z6352,Z1828,Z1828⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z497,(R (R Z4840 u38 38) u102 102),Z497,Z497⟩,⟨Z1327,(R (R Z5533 u38 38) u102 102),Z1327,Z1327⟩,⟨(R Z2183 u108 108),Z6676,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3017,Z7736,Z3017,Z3017⟩⟩,⟨⟨Z594,Z5037,Z594,Z594⟩,⟨(R Z1437 u60 60),(R (R Z5724 u38 38) u102 102),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6871,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3434,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z718 u80 80),Z5095,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5801 u38 38) u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2446,(R (R Z7009 u104 104) u108 108),Z2446,Z2446⟩⟩,⟨⟨Z183,Z3661,Z183,Z183⟩,⟨Z1019,Z5246,Z1019,Z1019⟩,⟨(R u88 Z1641 88),(R Z6208 u108 108),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2614 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3878,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1228 88),(R (R Z5416 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6448 u64 64),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2841,(R Z7532 u108 108),Z2841,Z2841⟩⟩,⟨⟨Z524,(R (R Z4902 u60 60) u124 124),Z524,Z524⟩,⟨Z1356,(R (R Z5585 u60 60) u124 124),Z1356,Z1356⟩,⟨(R Z2238 u108 108),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7800 u104 104) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z776,Z5128,Z776,Z776⟩,⟨Z1500,(R (R Z5861 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2499 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1035,Z5294,Z1035,Z1035⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z6294 u16 16) u80 80),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2673,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z414 1),Z4744,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 Z1244 88),(R (R Z5461 u60 60) u124 124),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u103 Z2029 103),Z6548,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2887 u104 104),Z7599,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z548,Z4951,Z548,Z548⟩,⟨Z1390,(R (R Z5640 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u45 Z2302 45),(R Z6811 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z934 u81 81),(R (R Z5161 u38 38) u102 102),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1534 93),(R Z6004 u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3797,Z285,Z285⟩,⟨(R Z1118 u24 24),Z5333,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z1809 103),(R (R Z6330 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2736 62),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z478,Z4801,Z478,Z478⟩,⟨(R u93 Z1292 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2133 u97 97),(R Z6630 u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u62 Z2965 62),(R Z7706 u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z573,Z4991,Z573,Z573⟩,⟨Z1412,Z5694,Z1412,Z1412⟩,⟨(R u109 Z2326 109),(R Z6848 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3321⟩⟩,⟨⟨⟨Z148,Z3617,Z148,Z148⟩,⟨(R Z988 u81 81),Z5203,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1583 93),Z6084,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2576 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3843,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1166,Z5368,Z1166,Z1166⟩,⟨Z1832,Z6368,Z1832,Z1832⟩,⟨Z2805,Z7490,Z2805,Z2805⟩⟩,⟨⟨Z501,Z4853,Z501,Z501⟩,⟨Z1333,Z5541,Z1333,Z1333⟩,⟨Z2187,(R Z6712 u64 64),Z2187,Z2187⟩,⟨(R Z3023 u60 60),(R Z7743 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5051 u60 60) u124 124),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1442,(R (R Z5740 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u45 Z2386 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z722,Z5101,Z722,Z722⟩,⟨(R u93 Z1487 93),(R (R Z5807 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7015 u64 64) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z188,Z3689,Z188,Z188⟩,⟨Z1023,(R (R Z5259 u38 38) u102 102),Z1023,Z1023⟩,⟨Z1712,Z6228,Z1712,Z1712⟩,⟨Z2626,(R (R Z7439 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z357,Z3882,Z357,Z357⟩,⟨(R u88 Z1232 88),Z5432,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6508 u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7556 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z533,Z4910,Z533,Z533⟩,⟨Z1360,(R (R Z5599 u38 38) u102 102),Z1360,Z1360⟩,⟨Z2243,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2243,Z2243⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7818 u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z908 u17 17),Z5137,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5964,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2508 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z249,Z3759,Z249,Z249⟩,⟨(R Z1065 u17 17),(R (R Z5304 u60 60) u124 124),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1785,(R (R Z6306 u16 16) u80 80),Z1785,Z1785⟩,⟨(R Z2678 u124 124),(R (R Z7456 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4755,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1248 88),Z5467,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2050,(R Z6574 u108 108),Z2050,Z2050⟩,⟨(R u49 Z2913 49),(R Z7612 u108 108),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z556,(R (R Z4957 u38 38) u102 102),Z556,Z556⟩,⟨Z1394,(R (R Z5654 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u109 Z2314 109),(R Z6817 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z955,(R (R Z5175 u60 60) u124 124),Z955,Z955⟩,⟨(R u29 Z1555 29),Z6016,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3811,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1124 88),Z5348,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1820,(R (R Z6338 u16 16) u80 80),Z1820,Z1820⟩,⟨(R Z2757 u38 38),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z485,Z4815,Z485,Z485⟩,⟨Z1309,(R (R Z5512 u38 38) u102 102),Z1309,Z1309⟩,⟨Z2152,(R Z6644 u108 108),Z2152,Z2152⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7711 u64 64) u104 104),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z580,(R (R Z5009 u60 60) u124 124),Z580,Z580⟩,⟨Z1416,(R (R Z5706 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6856 u104 104) u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3327⟩⟩,⟨⟨⟨Z162,Z3632,Z162,Z162⟩,⟨Z993,(R (R Z5213 u38 38) u102 102),Z993,Z993⟩,⟨(R u93 Z1593 93),Z6128,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3850,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1172 u24 24),Z5377,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1836,Z6396,Z1836,Z1836⟩,⟨(R u103 Z2816 103),Z7495,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z505,(R (R Z4859 u38 38) u102 102),Z505,Z505⟩,⟨Z1341,(R (R Z5552 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2193,(R Z6724 u108 108),Z2193,Z2193⟩,⟨Z3041,(R Z7749 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5061,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1451,(R (R Z5751 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u109 Z2409 109),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34724 ok34724)
