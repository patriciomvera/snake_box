import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s16879 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1098963531162615828) (lf 155653) (lf 155653)) (node (lf 6936768500368374268044) (lf 1153049058962374692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5839167571) (lf 3416479)) (node (node (lf 13624254603) (lf 140748629696550) (lf 13624254603) (lf 13624254603)) (lf 103915996881045) (lf 123709622509781) (lf 3285391)) (node (node (lf 87421443301523) (lf 15838806024) (lf 87421443301523) (lf 87421443301523)) (lf 2056383) (lf 1892581) (lf 105565330604086)) (node (node (lf 8191210140077751713934) (lf 118757322850326) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 125358554284229) (lf 202317522337840) (lf 109964048269376))) (node (node (node (lf 2483200005) (lf 1098963531296833558) (lf 2483200005) (lf 2483200005)) (node (lf 105015240155279) (lf 140753327489072) (lf 105015240155279) (lf 105015240155279)) (lf 117112149942421) (lf 3522845)) (node (node (lf 11745222795) (lf 1044936279022436408) (lf 11745222795) (lf 11745222795)) (lf 101717107957927) (lf 1810643) (lf 3473789)) (node (node (lf 7896026205551422750854) (lf 8560081958509419560968) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 499757) (lf 15638241445) (lf 86871619387416)) (node (node (lf 126456052375686) (lf 130853024677926) (lf 126456052375686) (lf 126456052375686)) (lf 1646665) (lf 134706416484532) (lf 747682759421771784))) (node (node (node (lf 1543577607) (lf 16846094424) (lf 1543577607) (lf 1543577607)) (node (lf 4362477615) (lf 9076843028238220197958) (lf 4362477615) (lf 4362477615)) (lf 65426780905495) (lf 3375425)) (node (node (lf 46731190542357) (lf 1130537660042870852) (lf 46731190542357) (lf 46731190542357)) (lf 9076653868811560468630) (lf 14832803997) (lf 94568469331996)) (node (node (lf 119309428007049) (lf 9003056017858387312648) (lf 119309428007049) (lf 119309428007049)) (lf 4228243487) (lf 15638257863) (lf 7822320292945868685340)) (node (node (lf 7046897701) (lf 15839297604) (lf 7046897701) (lf 7046897701)) (lf 128107668906183) (lf 1144050110474928310) (lf 1098963530357309448))) (node (node (node (lf 13355901063) (lf 1044925283906158628) (lf 13355901063) (lf 13355901063)) (lf 16308953267) (lf 9076798002144061571222) (lf 3391821)) (node (node (lf 117108525670533) (lf 1108013062084804712) (lf 117108525670533) (lf 117108525670533)) (lf 864792845495992472) (lf 2089183) (lf 100067101294636)) (node (node (lf 846763051944411276) (lf 91268994875406) (lf 846763051944411276) (lf 846763051944411276)) (lf 1441187619047702584) (lf 15906726091) (lf 100067235512366)) (node (node (lf 11068262641749675245580) (lf 16510713974) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 22280699916) (lf 9445881521099197104318) (lf 972862741193359374)))) (node (node (node (node (lf 1138821) (lf 738675561106538518) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 8560118003799113007142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16309215443) (lf 3178761)) (node (node (lf 1946263557) (lf 891809493645049904) (lf 1946263557) (lf 1946263557)) (lf 9002857885867424759956) (lf 119311441666201) (lf 3195253)) (node (node (lf 100615985504407) (lf 6789140484234552836104) (lf 100615985504407) (lf 100615985504407)) (lf 1400987) (lf 1990887) (lf 116561118134336)) (node (node (lf 99517413499013) (lf 1153018271696814102) (lf 99517413499013) (lf 99517413499013)) (lf 125358554259588) (lf 16443662515) (lf 123158724870216))) (node (node (node (lf 10000343173) (lf 11007123492) (lf 10000343173) (lf 10000343173)) (node (lf 131404458746023) (lf 8560181070686570725444) (lf 131404458746023) (lf 131404458746023)) (lf 134705007206597) (lf 3522847)) (node (node (lf 11745353871) (lf 1130537659237564472) (lf 11745353871) (lf 11745353871)) (lf 101717107859607) (lf 1827027) (lf 3383707)) (node (node (lf 48929945346057) (lf 7305793433487435923464) (lf 48929945346057) (lf 48929945346057)) (lf 12953559197) (lf 16443547845) (lf 100065759117336)) (node (node (lf 2617548809) (lf 118759067680816) (lf 2617548809) (lf 2617548809)) (lf 57730333745223) (lf 69826975031351) (lf 828747552714588168))) (node (node (node (lf 4764852231) (lf 2056428) (lf 4764852231) (lf 4764852231)) (node (lf 532529) (lf 1153049062452035672) (lf 532529) (lf 532529)) (lf 122610110881991) (lf 3522881)) (node (node (lf 86321931657363) (lf 1130522267014070342) (lf 86321931657363) (lf 86321931657363)) (lf 31339772813337) (lf 8523620447) (lf 105563585773596)) (node (node (lf 7969822186296669536392) (lf 6493920523659648335884) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12953575599) (lf 16577781959) (lf 98966650126366)) (node (node (lf 7046832137) (lf 127556637229126) (lf 7046832137) (lf 7046832137)) (lf 13490495625) (lf 3113076) (lf 698139315498287116))) (node (node (node (lf 9740205143286557491204) (lf 828753601303609382) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 64325255864371) (lf 1777753) (lf 3424597)) (node (node (lf 7822230220957885309074) (lf 1099009161364930670) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 499755) (lf 193520556818520) (lf 139649520484396)) (node (node (lf 8117414155484147122316) (lf 17181032462) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115691389105) (lf 130307833233580) (lf 139649654702126)) (node (node (lf 97318390292621) (lf 135256305746036) (lf 97318390292621) (lf 97318390292621)) (lf 1827015) (lf 17249059008) (lf 1130485979774369812)))) (node (node (node (node (lf 1204363) (lf 1130500273559961622) (lf 1204363) (lf 1204363)) (node (lf 61026184060967) (lf 1153049059096592422) (lf 61026184060967) (lf 61026184060967)) (lf 64327403610181) (lf 3162383)) (node (node (lf 85771370446980) (lf 1130531061630828592) (lf 85771370446980) (lf 85771370446980)) (lf 1499191) (lf 123709622395033) (lf 3277175)) (node (node (lf 118209782161559) (lf 1153011673687425032) (lf 118209782161559) (lf 118209782161559)) (lf 4362575925) (lf 7852597349) (lf 1638472)) (node (node (lf 125355869642884) (lf 118758262374436) (lf 125355869642884) (lf 125355869642884)) (lf 1468229558448218118) (lf 9224480056519836713138) (lf 139652204838996))) (node (node (node (lf 11074117765) (lf 11812429872) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651726) (lf 1153040265016705092) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9003002018649834406036) (lf 3457325)) (node (node (lf 12013707411) (lf 972885282054144068) (lf 12013707411) (lf 12013707411)) (lf 135801968418967) (lf 1728715) (lf 3539327)) (node (node (lf 48932092846101) (lf 7969885227341442498568) (lf 48932092846101) (lf 48932092846101)) (lf 1564735) (lf 7047274567) (lf 116558433779736)) (node (node (lf 7046832167) (lf 17181311024) (lf 7046832167) (lf 7046832167)) (lf 48933166948361) (lf 140204310323415) (lf 891797947497889800))) (node (node (node (lf 9597689991) (lf 2097307) (lf 9597689991) (lf 9597689991)) (node (lf 12886352046) (lf 1153055660595642472) (lf 12886352046) (lf 12886352046)) (lf 135804250415255) (lf 3260741)) (node (node (lf 117108525670547) (lf 1044953871208480856) (lf 117108525670547) (lf 117108525670547)) (lf 4362543157) (lf 8523603999) (lf 139648446742556)) (node (node (lf 253979) (lf 127552744914956) (lf 253979) (lf 253979)) (lf 12819292319) (lf 128108541542600) (lf 7896161313535881281566)) (node (node (lf 11745468587) (lf 127557845188696) (lf 11745468587) (lf 11745468587)) (lf 14564270217) (lf 25502318652) (lf 1098963530625744908))) (node (node (node (lf 900803497552822404) (lf 891803996086911014) (lf 900803497552822404) (lf 900803497552822404)) (lf 101716973740197) (lf 53332287348761) (lf 3277145)) (node (node (lf 1237015) (lf 90169080578056) (lf 1237015) (lf 1237015)) (lf 1564861) (lf 23623114840) (lf 117659421818926)) (node (node (lf 10551960982613777399830) (lf 127553281785876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 869299194305118384) (lf 17114718443) (lf 117659824472116)) (node (node (lf 103915728511141) (lf 1062940782530707492) (lf 103915728511141) (lf 103915728511141)) (lf 16040681671) (lf 17248813248) (lf 792718756500865044)))) (node (node (node (node (lf 1409359877) (lf 972862741730230294) (lf 1409359877) (lf 1409359877)) (node (lf 97318524510375) (lf 7969885249331675054128) (lf 97318524510375) (lf 97318524510375)) (lf 12544182333624451366932) (lf 3277079)) (node (node (lf 1171471) (lf 1130511270958104632) (lf 1171471) (lf 1171471)) (lf 93696104730989123407855638) (lf 778323) (lf 3375485)) (node (node (lf 118209782145159) (lf 9002758780282980319240) (lf 118209782145159) (lf 118209782145159)) (lf 4094074925) (lf 6778560549) (lf 1753174)) (node (node (lf 100617059360903) (lf 96768163708966) (lf 100617059360903) (lf 100617059360903)) (lf 118210990497927) (lf 134706483601589) (lf 698140414741495816))) (node (node (node (lf 13221798021) (lf 13154607172) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 1153055658179723332) (lf 35737416622125) (lf 35737416622125)) (lf 1761367) (lf 3424567)) (node (node (lf 14161436819) (lf 138004548583492) (lf 14161436819) (lf 14161436819)) (lf 9076653869361651925158) (lf 1663131) (lf 116558433779736)) (node (node (lf 101715094462601) (lf 8560262102494514708488) (lf 101715094462601) (lf 101715094462601)) (lf 8523358271) (lf 7986798631) (lf 6641602571436743295004)) (node (node (lf 3825606693) (lf 17181376568) (lf 3825606693) (lf 3825606693)) (lf 128106595147973) (lf 1144050111280365782) (lf 1130531058946473992))) (node (node (node (lf 10134610055) (lf 828752501791981604) (lf 10134610055) (lf 10134610055)) (lf 12282405043) (lf 135804653068487) (lf 3211591)) (node (node (lf 99516071190661) (lf 1098997066737025112) (lf 99516071190661) (lf 99516071190661)) (lf 101717107974297) (lf 15101321375) (lf 1294366)) (node (node (lf 1269899) (lf 7969786150348663422988) (lf 1269899) (lf 1269899)) (lf 17114325151) (lf 15638249672) (lf 105564659515436)) (node (node (lf 1053937981860438154) (lf 15839592552) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1663051) (lf 141304358953199) (lf 738675560569667598))) (node (node (node (lf 109961364447364) (lf 1044926383417786406) (lf 109961364447364) (lf 109961364447364)) (lf 103916265447573) (lf 53332287234073) (lf 3490145)) (node (node (lf 30238650327059) (lf 107761266884616) (lf 30238650327059) (lf 30238650327059)) (lf 2056381) (lf 17248821469) (lf 109963242962996)) (node (node (lf 855771350710796430) (lf 1062977065341222932) (lf 855771350710796430) (lf 855771350710796430)) (lf 1153027620096901296) (lf 16040911023) (lf 109963377180726)) (node (node (lf 130304812916909) (lf 8560118002699601379364) (lf 130304812916909) (lf 130304812916909)) (lf 16040648847) (lf 3227907) (lf 972862741596012564))))) (node (node (node (node (node (lf 155659) (lf 1130537656821645332) (lf 155659) (lf 155659)) (node (lf 8707709976289488486564) (lf 1099008062457282596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430150867) (lf 3482023)) (node (node (lf 7453250302387237781643) (lf 828759098861748272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 134702322458773) (lf 119311441764553) (lf 3408241)) (node (node (lf 100615582834835) (lf 135249057988616) (lf 100615582834835) (lf 100615582834835)) (lf 1466539) (lf 1925349) (lf 1490998)) (node (node (lf 1351717) (lf 127553416003606) (lf 1351717) (lf 1351717)) (lf 116561655931012) (lf 24696963120) (lf 116561118134336))) (node (node (node (lf 4630683653) (lf 1130537656955863062) (lf 4630683653) (lf 4630683653)) (node (lf 131404458762415) (lf 1153056756349190192) (lf 131404458762415) (lf 131404458762415)) (lf 121510599237781) (lf 3359007)) (node (node (lf 96217938911367) (lf 1130531062167699512) (lf 96217938911367) (lf 96217938911367)) (lf 101717107957911) (lf 1810635) (lf 3506557)) (node (node (lf 1253401) (lf 9002803816279254106120) (lf 1253401) (lf 1253401)) (lf 499741) (lf 16443613413) (lf 94568200896536)) (node (node (lf 1035927981531652230) (lf 135251071254566) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 48933166964805) (lf 1103514964915290292) (lf 1130494775062216712))) (node (node (node (lf 2617319431) (lf 15570526312) (lf 2617319431) (lf 2617319431)) (node (lf 4362477613) (lf 1153049061244076102) (lf 4362477613) (lf 4362477613)) (lf 119311441748167) (lf 3408193)) (node (node (lf 46732801155093) (lf 1107993270875504708) (lf 46732801155093) (lf 46732801155093)) (lf 1515577) (lf 123160135106716) (lf 95667980976156)) (node (node (lf 828746454143238280) (lf 9076842994153359736840) (lf 828746454143238280) (lf 828746454143238280)) (lf 8523341871) (lf 15638257831) (lf 116558702215196)) (node (node (lf 7046733833) (lf 135253084520516) (lf 7046733833) (lf 7046733833)) (lf 128106595147913) (lf 2089211) (lf 1130537656016338952))) (node (node (node (lf 13356032135) (lf 1071946881670430756) (lf 13356032135) (lf 13356032135)) (lf 1089971177462849682) (lf 9076770979996205891734) (lf 3457357)) (node (node (lf 117110136348821) (lf 1130538761970434152) (lf 117110136348821) (lf 117110136348821)) (lf 101717040857240) (lf 1826975) (lf 105564659515436)) (node (node (lf 990878240020267148) (lf 96766553096206) (lf 990878240020267148) (lf 990878240020267148)) (lf 1441187619047702576) (lf 15906717924) (lf 7896161322331974303790)) (node (node (lf 11068316686594672508940) (lf 2097388) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 1663175) (lf 9408965512754617893054) (lf 1044920335231418382)))) (node (node (node (node (lf 1204357) (lf 747682760361295894) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 1153022670817132582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14430134419) (lf 3211529)) (node (node (lf 3020136461) (lf 972874286937866288) (lf 3020136461) (lf 3020136461)) (lf 9002839869819446395028) (lf 123709622493385) (lf 3277173)) (node (node (lf 118208171548823) (lf 8560027915313891016712) (lf 118208171548823) (lf 118208171548823)) (lf 2056363) (lf 1990891) (lf 1572928)) (node (node (lf 125906229502117) (lf 91270471270436) (lf 125906229502117) (lf 125906229502117)) (lf 1630279) (lf 16577880275) (lf 117661971955796))) (node (node (node (lf 11074084997) (lf 16845668388) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 1153030369411907652) (lf 131403384938639) (lf 131403384938639)) (lf 121510330671253) (lf 3195173)) (node (node (lf 783713206178758790) (lf 1130538758749208632) (lf 783713206178758790) (lf 783713206178758790)) (lf 135802102669479) (lf 1827019) (lf 3408255)) (node (node (lf 48932092846103) (lf 7969876220142187741192) (lf 48932092846103) (lf 48932092846103)) (lf 12685058221) (lf 16443547813) (lf 105563317338136)) (node (node (lf 7046750245) (lf 127555160834096) (lf 7046750245) (lf 7046750245)) (lf 48933166964745) (lf 13798700558169410289718) (lf 1130504670667014152))) (node (node (node (lf 2617434119) (lf 16375832692) (lf 2617434119) (lf 2617434119)) (node (lf 106114751783085) (lf 1153055659521900632) (lf 106114751783085) (lf 106114751783085)) (lf 122610110881943) (lf 3547567)) (node (node (lf 99516071190675) (lf 1044943975603830854) (lf 99516071190675) (lf 99516071190675)) (lf 4362543159) (lf 6510338079) (lf 109961632350236)) (node (node (lf 972878684850667656) (lf 1062930885315297292) (lf 972878684850667656) (lf 972878684850667656)) (lf 12953575583) (lf 16577781927) (lf 100066161770526)) (node (node (lf 7046897673) (lf 15839313990) (lf 7046897673) (lf 7046897673)) (lf 119310502109321) (lf 25502318652) (lf 792718755963994124))) (node (node (node (lf 110511187370119) (lf 1130504672680280102) (lf 110511187370119) (lf 110511187370119)) (lf 64325255864357) (lf 53332287348821) (lf 3539285)) (node (node (lf 7822230218758660702340) (lf 1108016360619688046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 516147) (lf 193520556818520) (lf 100067235512366)) (node (node (lf 1302559) (lf 82473304375316) (lf 1302559) (lf 1302559)) (lf 141300197744825) (lf 15906668716) (lf 100067638165556)) (node (node (lf 130304007577771) (lf 17181868148) (lf 130304007577771) (lf 130304007577771)) (lf 1958087) (lf 141304291655872) (lf 10403086356)))) (node (node (node (node (lf 80273610948740) (lf 1130504671606538262) (lf 80273610948740) (lf 80273610948740)) (node (lf 61026184060943) (lf 7305793455477668479024) (lf 61026184060943) (lf 61026184060943)) (lf 48933972254741) (lf 3244303)) (node (node (lf 94567463469188) (lf 1130537658700693552) (lf 94567463469188) (lf 94567463469188)) (lf 65424767508503) (lf 1008925627905638600) (lf 3449251)) (node (node (lf 118208171532435) (lf 6789149491433807593480) (lf 118208171532435) (lf 118208171532435)) (lf 4362575917) (lf 7047258181) (lf 139651399532616)) (node (node (lf 125356406513796) (lf 127554355527716) (lf 125356406513796) (lf 125356406513796)) (lf 12027736550504451858438) (lf 2007157) (lf 698134917183275016))) (node (node (node (lf 13221601413) (lf 16845766704) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 1062977068562448452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9002984002601856041108) (lf 3359023)) (node (node (lf 14161191059) (lf 1130522266879852612) (lf 14161191059) (lf 14161191059)) (lf 135802505322663) (lf 2056403) (lf 85772107743256)) (node (node (lf 48932092846089) (lf 8560181037701221892104) (lf 48932092846089) (lf 48932092846089)) (lf 4362592311) (lf 7047274535) (lf 117657945423896)) (node (node (lf 3825524745) (lf 118759604551736) (lf 3825524745) (lf 3825524745)) (lf 57729259970569) (lf 140204310323383) (lf 972862740790706184))) (node (node (node (lf 10134560903) (lf 2097403) (lf 10134560903) (lf 10134560903)) (node (lf 12886352044) (lf 140753462198382) (lf 12886352044) (lf 12886352044)) (lf 135804116164807) (lf 3293509)) (node (node (lf 86321931657349) (lf 1130531064315183192) (lf 86321931657349) (lf 86321931657349)) (lf 35737953542169) (lf 15101321431) (lf 95668115193886)) (node (node (lf 1286299) (lf 135249326424076) (lf 1286299) (lf 1286299)) (lf 17114325175) (lf 15638249700) (lf 116558836432926)) (node (node (lf 11611234443) (lf 15839461464) (lf 11611234443) (lf 11611234443)) (lf 15638012041) (lf 2089087) (lf 1107970729880502284))) (node (node (node (lf 109960357789828) (lf 1130512369261789222) (lf 109960357789828) (lf 109960357789828)) (lf 101716973740181) (lf 53332287332425) (lf 3359067)) (node (node (lf 30238650343447) (lf 91268592222216) (lf 30238650343447) (lf 30238650343447)) (lf 1548467) (lf 15101321433) (lf 1425454)) (node (node (lf 10551960982613777399822) (lf 15838904340) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1153027620231151800) (lf 140203773485231) (lf 123157382692916)) (node (node (lf 97318390243469) (lf 9002758795676143108132) (lf 97318390243469) (lf 97318390243469)) (lf 13624729743) (lf 3187075) (lf 828747553519894548)))) (node (node (node (node (lf 2483101701) (lf 1044920335768289302) (lf 2483101701) (lf 2483101701)) (node (lf 105015240155303) (lf 8560181059691454447664) (lf 105015240155303) (lf 105015240155303)) (lf 12544308436063486623764) (lf 3391773)) (node (node (lf 1215997189164187654) (lf 1130512370469748792) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 93696104703966975552176150) (lf 680011) (lf 3391869)) (node (node (lf 6715326495144419672198) (lf 1153012773199069192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094074909) (lf 15906709733) (lf 1835104)) (node (node (lf 100067236438150) (lf 101166210285606) (lf 100067236438150) (lf 100067236438150)) (lf 15503909063) (lf 134705544077493) (lf 10402988040))) (node (node (node (lf 7231862348606289805445) (lf 13288824902) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719405) (lf 8560262136579375169606) (lf 3288719405) (lf 3288719405)) (lf 65426915254343) (lf 3359035)) (node (node (lf 7748434236364146507923) (lf 1071964473856475204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653869361651925142) (lf 9224371956932425629850) (lf 1245208)) (node (node (lf 119309428007063) (lf 9076770936559321677832) (lf 119309428007063) (lf 119309428007063)) (lf 4228309039) (lf 6912794663) (lf 94568469331996)) (node (node (lf 3288637449) (lf 108864805060676) (lf 3288637449) (lf 3288637449)) (lf 14564270279) (lf 1144050111280365750) (lf 138004548091912))) (node (node (node (lf 11208351879) (lf 882795697320525860) (lf 11208351879) (lf 11208351879)) (lf 12148170899) (lf 135804116066455) (lf 3227975)) (node (node (lf 117108257235077) (lf 138004548878440) (lf 117108257235077) (lf 117108257235077)) (lf 106115288719513) (lf 1827031) (lf 139648580960286)) (node (node (lf 1279055281468424212) (lf 8560081960708442816524) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 1581121) (lf 15638233288) (lf 109962706092076)) (node (node (lf 1417261) (lf 134155988795496) (lf 1417261) (lf 1417261)) (lf 1925323) (lf 141304358953151) (lf 792718756098211854))) (node (node (node (lf 1138699) (lf 1130531060959739942) (lf 1138699) (lf 1138699)) (lf 101716973625493) (lf 12691792317210438565960) (lf 3514795)) (node (node (lf 47832447049751) (lf 108860778528776) (lf 47832447049751) (lf 47832447049751)) (lf 1564851) (lf 17248821465) (lf 116560312827956)) (node (node (lf 999886538786652302) (lf 9003056024455457079316) (lf 999886538786652302) (lf 999886538786652302)) (lf 5704851525) (lf 17114718383) (lf 116560447045686)) (node (node (lf 130304007577741) (lf 1153022670682914852) (lf 130304007577741) (lf 130304007577741)) (lf 1071978770662473870) (lf 3260675) (lf 1044920335634071572))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1107970730417373204) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8707655931444491223180) (lf 9076897052742051069988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16309199059) (lf 3514795)) (node (node (lf 1155085) (lf 1130504673351368752) (lf 1155085) (lf 1155085)) (lf 6936804533563976614036) (lf 119311441764505) (lf 3457393)) (node (node (lf 118207768879251) (lf 17180983304) (lf 118207768879251) (lf 118207768879251)) (lf 1466523) (lf 1990885) (lf 139650191573046)) (node (node (lf 3557138469) (lf 135249997512726) (lf 3557138469) (lf 3557138469)) (lf 125357748953220) (lf 7986913395) (lf 139650862661696))) (node (node (node (lf 4630814725) (lf 1107970730551590934) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971431) (lf 1153049060304551992) (lf 131403384971431) (lf 131403384971431)) (lf 134704738771141) (lf 3408159)) (node (node (lf 10671480967) (lf 138004548485176) (lf 10671480967) (lf 10671480967)) (lf 105015777091751) (lf 2056413) (lf 3539325)) (node (node (lf 13745439023113) (lf 8560117987306438590472) (lf 13745439023113) (lf 13745439023113)) (lf 12953559221) (lf 15906676933) (lf 7379508360984463310872)) (node (node (lf 3288653861) (lf 17181229094) (lf 3288653861) (lf 3288653861)) (lf 57729259987013) (lf 134705476960436) (lf 792718755695558664))) (node (node (node (lf 4764803079) (lf 16846225512) (lf 4764803079) (lf 4764803079)) (node (lf 401453) (lf 1062977069904625752) (lf 401453) (lf 401453)) (lf 135804250415315) (lf 3473729)) (node (node (lf 46732801187861) (lf 1130538759554515012) (lf 46732801187861) (lf 46732801187861)) (lf 35737953558581) (lf 1826911) (lf 98966515908636)) (node (node (lf 972861642219094152) (lf 1153049057083326472) (lf 972861642219094152) (lf 972861642219094152)) (lf 8523341855) (lf 16577847527) (lf 139648446742556)) (node (node (lf 3825606665) (lf 17181474884) (lf 3825606665) (lf 3825606665)) (lf 14564270277) (lf 2056435) (lf 1107970729612066824))) (node (node (node (lf 7305658333200028598407) (lf 140748495478820) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482805) (lf 9076798002144061472918) (lf 3490125)) (node (node (lf 6641530511650192507012) (lf 138005085782132) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105565532897432) (lf 17114587295) (lf 109962706092076)) (node (node (lf 990895282651873428) (lf 130851414065166) (lf 990895282651873428) (lf 990895282651873428)) (lf 1441187619047669808) (lf 130307833233580) (lf 116559910174766)) (node (node (lf 11068316686594672459788) (lf 135255903092846) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 1958091) (lf 141304358772929) (lf 1098963530759962638)))) (node (node (node (node (lf 1138823) (lf 1130494776001740822) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1062977066549182502) (lf 1433647) (lf 1433647)) (lf 1089988771796639890) (lf 3260681)) (node (node (lf 95118293049483) (lf 1130522265537675312) (lf 95118293049483) (lf 95118293049483)) (lf 9002857884217955877012) (lf 123709622493337) (lf 3309941)) (node (node (lf 100615582834823) (lf 1062939681140015112) (lf 100615582834823) (lf 100615582834823)) (lf 9224227824150015983770) (lf 133056612319460) (lf 139650862661696)) (node (node (lf 98967590576260) (lf 96768029491236) (lf 98967590576260) (lf 98967590576260)) (lf 1468229559387750471) (lf 16577880243) (lf 9371909876321398472788))) (node (node (node (lf 13221568645) (lf 11141341222) (lf 13221568645) (lf 13221568645)) (node (lf 7010555477762724118670) (lf 8560262135479863541828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9003002018649834406084) (lf 3326247)) (node (node (lf 1543675923) (lf 891820488761327684) (lf 1543675923) (lf 1543675923)) (lf 135802102669463) (lf 2056415) (lf 3441023)) (node (node (lf 31337759285257) (lf 8560172030501967134728) (lf 31337759285257) (lf 31337759285257)) (lf 12685058205) (lf 15369543845) (lf 7822320290746845429784)) (node (node (lf 3825606695) (lf 130853695766576) (lf 3825606695) (lf 3825606695)) (lf 57729259986953) (lf 140204310421719) (lf 882790748243132424))) (node (node (node (lf 4764917767) (lf 16510050422) (lf 4764917767) (lf 4764917767)) (node (lf 11879694508) (lf 1099008067020685416) (lf 11879694508) (lf 11879694508)) (lf 135804250415303) (lf 3178821)) (node (node (lf 117108257235091) (lf 1130531063107223622) (lf 117108257235091) (lf 117108257235091)) (lf 35737953558553) (lf 8523604055) (lf 116558702215196)) (node (node (lf 972878684850651272) (lf 107761535320076) (lf 972878684850651272) (lf 972878684850651272)) (lf 17114341567) (lf 15503777959) (lf 105563719991326)) (node (node (lf 1400875) (lf 135253218738246) (lf 1400875) (lf 1400875)) (lf 128106595131529) (lf 25502318652) (lf 882790748511567884))) (node (node (node (lf 110511187370117) (lf 882796796832153638) (lf 110511187370117) (lf 110511187370117)) (lf 64324987297813) (lf 48934106603593) (lf 3178841)) (node (node (lf 7822230220957683957892) (lf 81372987424776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 417835) (lf 193520556818520) (lf 105564793733166)) (node (node (lf 10551816850382935736334) (lf 101165002326036) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 141300197728441) (lf 1957999) (lf 105565196386356)) (node (node (lf 95119232770189) (lf 6789149506826970382372) (lf 95119232770189) (lf 95119232770189)) (lf 1630351) (lf 141304291655872) (lf 738675560972320788)))) (node (node (node (node (lf 1089541) (lf 882790749182656534) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 7969876242132420296752) (lf 61026049777679) (lf 61026049777679)) (lf 64327403610133) (lf 3277077)) (node (node (lf 94568470126730) (lf 1130538758212337712) (lf 94568470126730) (lf 94568470126730)) (lf 65424633159703) (lf 1008925627905638552) (lf 3187075)) (node (node (lf 118208171532423) (lf 8560036922513145774088) (lf 118208171532423) (lf 118208171532423)) (lf 4362575901) (lf 7852564549) (lf 1736788)) (node (node (lf 3691372583) (lf 135250937036836) (lf 3691372583) (lf 3691372583)) (lf 1468229559387742214) (lf 7852433461) (lf 698136016694919176))) (node (node (node (lf 11074183301) (lf 12349300792) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 9076843027138708570180) (lf 1450033) (lf 1450033)) (lf 9003002017000365523092) (lf 3424565)) (node (node (lf 12013723795) (lf 1044942876092203076) (lf 12013723795) (lf 12013723795)) (lf 135801968320663) (lf 1728667) (lf 98966247473176)) (node (node (lf 84122774184073) (lf 9076689871766028861448) (lf 84122774184073) (lf 84122774184073)) (lf 4362592303) (lf 7449927751) (lf 139648178307096)) (node (node (lf 7046897703) (lf 127555697705016) (lf 7046897703) (lf 7046897703)) (lf 57730333745161) (lf 140204310192311) (lf 1130522262853320712))) (node (node (node (lf 11208302727) (lf 747687708499165220) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 118211661586583) (lf 3342661)) (node (node (lf 99516339658901) (lf 138004548747352) (lf 99516339658901) (lf 99516339658901)) (lf 4362543129) (lf 1843423) (lf 105563719991326)) (node (node (lf 1302683) (lf 17181016076) (lf 1302683) (lf 1302683)) (lf 12819226783) (lf 128108541542600) (lf 117658348077086)) (node (node (lf 15772000427) (lf 135254426697816) (lf 15772000427) (lf 15772000427)) (lf 128107668906121) (lf 1720444884563509310) (lf 698139315632504846))) (node (node (node (lf 900803497552822404) (lf 972868789379727398) (lf 900803497552822404) (lf 900803497552822404)) (lf 99517816152213) (lf 53332287332377) (lf 3375457)) (node (node (lf 47830836387863) (lf 96766150443016) (lf 47830836387863) (lf 47830836387863)) (lf 1548459) (lf 17248821471) (lf 139649654702126)) (node (node (lf 86441664369572064459407374) (lf 135249863294996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1153027620231151792) (lf 17114718439) (lf 139650057355316)) (node (node (lf 130304007577765) (lf 1153012775078117412) (lf 130304007577765) (lf 130304007577765)) (lf 16040681615) (lf 3195139) (lf 882790749048438804)))) (node (node (node (node (lf 4630585349) (lf 138004548206614) (lf 4630585349) (lf 4630585349)) (node (lf 97318524477583) (lf 8560262124484747264048) (lf 97318524477583) (lf 97318524477583)) (lf 119311307530389) (lf 3473693)) (node (node (lf 96217938911371) (lf 972878684984377400) (lf 96217938911371) (lf 96217938911371)) (lf 93696104730989123407757334) (lf 1558297153620230170) (lf 3416479)) (node (node (lf 7895918115861830975622) (lf 7305703361494888349704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 499765) (lf 16443580645) (lf 2080894)) (node (node (lf 126456052433063) (lf 118758396592166) (lf 126456052433063) (lf 126456052433063)) (lf 14430036103) (lf 134706416615636) (lf 16845438984))) (node (node (node (lf 1105927) (lf 16845946950) (lf 1105927) (lf 1105927)) (node (lf 4362477615) (lf 9076770970644182138950) (lf 4362477615) (lf 4362477615)) (lf 48934106488855) (lf 3522875)) (node (node (lf 1220629) (lf 1130534361507938372) (lf 1220629) (lf 1220629)) (lf 9076626847213796245654) (lf 15101305045) (lf 139648178307096)) (node (node (lf 101715094446217) (lf 1153040260990173192) (lf 101715094446217) (lf 101715094446217)) (lf 4228309023) (lf 16040927463) (lf 7379508363183486566428)) (node (node (lf 7046832165) (lf 118760409858116) (lf 7046832165) (lf 7046832165)) (lf 15638012103) (lf 1144050111280234678) (lf 1071941932593037320))) (node (node (node (lf 13355835527) (lf 891802896575283236) (lf 13355835527) (lf 13355835527)) (lf 16308936883) (lf 9076798002144061571270) (lf 3260743)) (node (node (lf 117110136316053) (lf 1071984265065775208) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703129) (lf 17114587351) (lf 95669054717996)) (node (node (lf 1279055281468424204) (lf 1062950676524892172) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 11806208975238779568176) (lf 1925227) (lf 116559775957036)) (node (node (lf 24741897609229) (lf 135255500439656) (lf 24741897609229) (lf 24741897609229)) (lf 1663115) (lf 9445881521099734106334) (lf 828747553117241358))) (node (node (node (lf 1006739467) (lf 1071947981182058534) (lf 1006739467) (lf 1006739467)) (lf 134702591025317) (lf 12691760790363645214744) (lf 3539297)) (node (node (lf 84023517546404981246148614) (lf 118756383326216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1564843) (lf 1153045214564942040) (lf 1474612)) (node (node (lf 999903581552459926) (lf 107762206408726) (lf 999903581552459926) (lf 999903581552459926)) (lf 11953940565910847266820) (lf 1144045712696983726) (lf 117659958689846)) (node (node (lf 130304812884133) (lf 1062977066414964772) (lf 130304812884133) (lf 130304812884133)) (lf 1843401) (lf 3318163) (lf 1130531059751780372))))) (node (node (node (node (node (lf 1106053) (lf 10403102742) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486540) (lf 9002803832771928522790) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14295916691) (lf 3547567)) (node (node (lf 1946263563) (lf 1130511270421233712) (lf 1946263563) (lf 1946263563)) (lf 9002857885867424759972) (lf 123709622509721) (lf 3482023)) (node (node (lf 87421443301511) (lf 6125057697579801018376) (lf 87421443301511) (lf 87421443301511)) (lf 2056371) (lf 1925351) (lf 109964048269376)) (node (node (lf 10773348927599370608644) (lf 17181098006) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1026937276696404100) (lf 16577896691) (lf 116561655005256))) (node (node (node (lf 9463472261) (lf 1130538756467507222) (lf 9463472261) (lf 9463472261)) (node (lf 105015105872015) (lf 7969885260326791331908) (lf 105015105872015) (lf 105015105872015)) (lf 119311307415701) (lf 3490079)) (node (node (lf 11745222791) (lf 1071957876786708536) (lf 11745222791) (lf 11745222791)) (lf 105015777091735) (lf 1810587) (lf 3359103)) (node (node (lf 48929945346069) (lf 1153022668803866632) (lf 48929945346069) (lf 48929945346069)) (lf 12953559213) (lf 15906676901) (lf 98966247473176)) (node (node (lf 3825524773) (lf 101166881374256) (lf 3825524773) (lf 3825524773)) (lf 40136939708425) (lf 2023543) (lf 1130500272620437512))) (node (node (node (lf 1543626759) (lf 1933467) (lf 1543626759) (lf 1543626759)) (node (lf 4362477613) (lf 9076843038133824847960) (lf 4362477613) (lf 4362477613)) (lf 119311441748119) (lf 3506497)) (node (node (lf 83418980840614172431630340) (lf 972886381565771846) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 3825655861) (lf 6510338135) (lf 100066027552796)) (node (node (lf 972878684850667668) (lf 1153055654153191432) (lf 972878684850667668) (lf 972878684850667668)) (lf 12953575607) (lf 16040911015) (lf 94568603549726)) (node (node (lf 7046897713) (lf 118760544075846) (lf 7046897713) (lf 7046897713)) (lf 15638012101) (lf 2056427) (lf 1130538755527983112))) (node (node (node (lf 4899151881) (lf 792724804284579878) (lf 4899151881) (lf 4899151881)) (lf 31339638579237) (lf 9076798001593970114710) (lf 3391829)) (node (node (lf 7822122132367603810436) (lf 17181925612) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 516157) (lf 1843297) (lf 1409068)) (node (node (lf 990895282651873420) (lf 135249460641806) (lf 990895282651873420) (lf 990895282651873420)) (lf 1441187618913452080) (lf 15906717868) (lf 117659421818926)) (node (node (lf 97318390292645) (lf 17181818990) (lf 97318390292645) (lf 97318390292645)) (lf 1663119) (lf 17249059040) (lf 698140415546802196)))) (node (node (node (node (lf 1204359) (lf 792718756635082774) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 9003056034351061729318) (lf 26941189316623) (lf 26941189316623)) (lf 1744981) (lf 3326217)) (node (node (lf 95118293049477) (lf 1044931880975925296) (lf 95118293049477) (lf 95118293049477)) (lf 9002857885867424645268) (lf 119311307448473) (lf 3252619)) (node (node (lf 118207768879239) (lf 9002749773083725561864) (lf 118207768879239) (lf 118207768879239)) (lf 1548349) (lf 1876069) (lf 116561655005256)) (node (node (lf 125356406571173) (lf 101166076067876) (lf 125356406571173) (lf 125356406571173)) (lf 1468220762355195910) (lf 16309182643) (lf 123159530176596))) (node (node (node (lf 10000375941) (lf 16845684774) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 1062968272469295172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8117540287063797563540) (lf 3375405)) (node (node (lf 10134659219) (lf 1130512371275055172) (lf 10134659219) (lf 10134659219)) (lf 135801968418983) (lf 1826971) (lf 3506559)) (node (node (lf 48929945329673) (lf 1153029265873731592) (lf 48929945329673) (lf 48929945329673)) (lf 12684992669) (lf 7986815079) (lf 7896161310237346398232)) (node (node (lf 3288653833) (lf 135251742343216) (lf 3288653833) (lf 3288653833)) (lf 57730333745221) (lf 140204310421687) (lf 1130511267736879112))) (node (node (node (lf 4765048839) (lf 16846340214) (lf 4765048839) (lf 4765048839)) (node (lf 105564995961004) (lf 140753327947880) (lf 105564995961004) (lf 105564995961004)) (lf 119311441649815) (lf 3195205)) (node (node (lf 99516339626131) (lf 138004548599878) (lf 99516339626131) (lf 99516339626131)) (lf 3825655833) (lf 6376054815) (lf 1277980)) (node (node (lf 237595) (lf 118756651761676) (lf 237595) (lf 237595)) (lf 12819292335) (lf 860233) (lf 109961766567966)) (node (node (lf 3154485291) (lf 17181491270) (lf 3154485291) (lf 3154485291)) (lf 15638143177) (lf 3113020) (lf 1044920335097200652))) (node (node (node (lf 83572078723204) (lf 1130511269750145062) (lf 83572078723204) (lf 83572078723204)) (lf 93091568025198314593337364) (lf 48934106603545) (lf 3211609)) (node (node (lf 7822230220957885309060) (lf 82472499068936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11584834534455200006170) (lf 23623114846) (lf 109962840309806)) (node (node (lf 10551960965571011592206) (lf 118757188632596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 141300197695665) (lf 8523735087) (lf 7822320306140008218676)) (node (node (lf 130303739125925) (lf 8560036937906308562980) (lf 130303739125925) (lf 130303739125925)) (lf 1958031) (lf 141304291655872) (lf 747682760227078164)))) (node (node (node (node (lf 872488965) (lf 1130511268676403222) (lf 872488965) (lf 872488965)) (node (lf 91276186993368266130636814) (lf 8560172052492199690288) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 64327135043605) (lf 3162391)) (node (node (lf 94568470126724) (lf 882806692436803640) (lf 94568470126724) (lf 94568470126724)) (lf 93694038668630720082395158) (lf 1008925627771322520) (lf 3219847)) (node (node (lf 118209782210711) (lf 1062940780651659272) (lf 118209782210711) (lf 118209782210711)) (lf 532541) (lf 7852564517) (lf 139652204838996)) (node (node (lf 10847144912193109417990) (lf 17181212708) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14430052551) (lf 13724904574675183108148) (lf 698139315229851656))) (node (node (node (lf 13221666949) (lf 16845832248) (lf 13221666949) (lf 13221666949)) (node (lf 3288719405) (lf 1153049061109858372) (lf 3288719405) (lf 3288719405)) (lf 9003002018649834291348) (lf 3359031)) (node (node (lf 14161207443) (lf 1130531062973005892) (lf 14161207443) (lf 14161207443)) (lf 7010591510958326464662) (lf 2056395) (lf 100065759117336)) (node (node (lf 101715094462613) (lf 1153030365385375752) (lf 101715094462613) (lf 101715094462613)) (lf 4362592287) (lf 7986798663) (lf 86871887822876)) (node (node (lf 7046750217) (lf 135252279214136) (lf 7046750217) (lf 7046750217)) (lf 13490512069) (lf 135805189939383) (lf 1044920334828765192))) (node (node (node (lf 13355786375) (lf 792723704772952100) (lf 13355786375) (lf 13355786375)) (lf 3691421747) (lf 135804116164759) (lf 3162439)) (node (node (lf 117108525703317) (lf 1071975468972752984) (lf 117108525703317) (lf 117108525703317)) (lf 106115288719541) (lf 17114603743) (lf 116558836432926)) (node (node (lf 1269907) (lf 7231916387398939181068) (lf 1269907) (lf 1269907)) (lf 17114325167) (lf 128108541542600) (lf 98967589650476)) (node (node (lf 11745452171) (lf 17181638744) (lf 11745452171) (lf 11745452171)) (lf 8560262138234951729288) (lf 1720444884026638398) (lf 1130485979371716622))) (node (node (node (lf 109961364447366) (lf 1130522264866586662) (lf 109961364447366) (lf 109961364447366)) (lf 103916265447589) (lf 48933972287513) (lf 3408225)) (node (node (lf 47832447000599) (lf 101164197019656) (lf 47832447000599) (lf 47832447000599)) (lf 1548443) (lf 15101305049) (lf 105565196386356)) (node (node (lf 105014031999119) (lf 17181081620) (lf 105014031999119) (lf 105014031999119)) (lf 1153027620231119024) (lf 140203773452463) (lf 105565330604086)) (node (node (lf 103915728511117) (lf 9002803831672416895012) (lf 103915728511117) (lf 103915728511117)) (lf 14966907023) (lf 3219847) (lf 1130511268542185492)))) (node (node (node (node (lf 1409392645) (lf 1130534358420930582) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221927) (lf 1153040263674527792) (lf 131403519221927) (lf 131403519221927)) (lf 134704470319301) (lf 3490077)) (node (node (lf 10671480971) (lf 1130522266074546232) (lf 10671480971) (lf 10671480971)) (lf 93696104730988573316399126) (lf 1827037) (lf 3441021)) (node (node (lf 7896026202252887867526) (lf 7969786148149640167432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094009373) (lf 15638241477) (lf 7379400274593406222360)) (node (node (lf 126455515504774) (lf 127554489745446) (lf 126455515504774) (lf 126455515504774)) (lf 1035945575462789254) (lf 134706416615604) (lf 738675560167014408))) (node (node (node (lf 1006706695) (lf 14496784472) (lf 1006706695) (lf 1006706695)) (node (lf 401455) (lf 1153040265150922822) (lf 401455) (lf 401455)) (lf 65426915254295) (lf 3350935)) (node (node (lf 29139004497941) (lf 1098986071620747332) (lf 29139004497941) (lf 29139004497941)) (lf 9076653869361651826838) (lf 15101304989) (lf 86871887822876)) (node (node (lf 119307280490633) (lf 1062977064535916552) (lf 119307280490633) (lf 119307280490633)) (lf 8523341879) (lf 16577798375) (lf 100066027552796)) (node (node (lf 3825508361) (lf 127556503011396) (lf 3825508361) (lf 3825508361)) (lf 13490512009) (lf 1112522164304265398) (lf 1130534357481406472))) (node (node (node (lf 11208417415) (lf 972867689868099620) (lf 11208417415) (lf 11208417415)) (lf 12282388627) (lf 8191327264458147414166) (lf 3342663)) (node (node (lf 99516339626117) (lf 1130537662458789992) (lf 99516339626117) (lf 99516339626117)) (lf 105565532897460) (lf 14967038111) (lf 98967589650476)) (node (node (lf 10478020865789331144716) (lf 1062968268711198732) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 11806208975238779568176) (lf 16040960235) (lf 139649520484396)) (node (node (lf 11068316686594672508964) (lf 17181769832) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 182523896823820) (lf 9445881521099733975230) (lf 882790748645785614))) (node (node (node (lf 9597722763) (lf 1130538757541249062) (lf 9597722763) (lf 9597722763)) (lf 134702591025301) (lf 12691792317210304249880) (lf 3162467)) (node (node (lf 84023517546408279781031942) (lf 127552476479496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1564827) (lf 1594336947366314084) (lf 139650057355316)) (node (node (lf 999903581552459918) (lf 108861718052886) (lf 999903581552459918) (lf 999903581552459918)) (lf 117111478853765) (lf 7449944113) (lf 139650191573046)) (node (node (lf 130303739076749) (lf 9003056033251550101540) (lf 130303739076749) (lf 130303739076749)) (lf 1835208) (lf 3326211) (lf 1071941933398343700))))))
set_option maxRecDepth 524288 in
private def p16879 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b561a98ad4812f170c04b4aa380c62a8a5a7c30305fa0ae25a4c10100252b2609c8ac895cb015410e819e84170f7425d4205840a0bd4105442b804610aa539c52504f108a61a78a72844b01545728547044a08a45a44b4d80aa2c72316c63f0c592d2e250845c965f12845974b4983420a86150830c967f151459f4aad856a2ab22fac5f50cb12d1e2588466968b083404d4b4385562d062a5819c94ef06840cf82a11551199e34e86668857144c56f435d94ee0d72210c42b08412cfe2ec85b88d5b017c15a86ac967b02840094393887a0e4a59dc2a91535020604084ba963b152c58e4b398ac212ea590c55f0ac52b162bd8ac08caf04f432b445988b22c8220ec41d09750fde1fb84ba88b7018422d839e8007000c04d469589922b1231dc515082e165a308c6950c210bbe354863b05dd2cde05681270826008c0634b35825e105423e4b3396562c7a598c0690c1e18fc32f838e8cdb04fc32bc02900e110de32b86950cda11f209ac13500e910ce21984a1086d2cbe24f845c965b11542cb4b2b8136184c32d4b298982058a593c53f0aa52c960118413015a0df407e864d0c2f1a5430b427980660e12139c27904e60c32591c58d0b752aee10e8aba9643114c25d4b1f8a6a0e42329c04516290ace15782b306190ee61dc8554854f0a9c186445588aa194a327c64f00d12c7615581a095c700741be464f95c6193a58dc01d08c92c662a18552962f150c2144b158a6e10ec1c94b13828201da0fbc35909ca05f20f4c1f703d20c32588ca9d0cb12bde2de85bf0a8a2b2a2f9c5f30c9915f62a285d915ee112e285857c888f112c22384ba88cb1454208837c88c7118c2548464961f1214201846095bf104c1be4acd892e0e5c24a44258a52109456f42bf8a92015c1cf42bd857a0bec15f468f804e2b3230cc59d04ba159a309c68f0c250bce005800702350a3e340861885170a3c179828a961b054426483450baa189c0b84b0b89b60e5c22e4a9b80c62a6a584c0d7098210c2552c357154925b6584896d025e26ca584c12d026625ba583cb071612264c0df89b49613070c0e5898e960f23fc47b81c111e116964f5899704da25da2d0c031031915ae2ca87428acf169428285a08a0715ac2818566960b1a84318c6870c61108621084ba9607157c2be4b018b0e14a42cf4aff813e004a57ec34f056d2bee2808af98a0615f257ac4db09752b3603f80928d63170c2f545c18b1a098a2dec5bd0a121702068c0d115e91ab62a581a28d270d24566463d8d6218e6177864b0c790a6614c86ad0d2618e257bc5450bb216ea57ac4c106cd2bce101820b03a602420bfc35502fd059e0a981668d2f01fc04846898cb21a5c3444af183a6004a577c34906e117ce2f9865707212bb629d839095d7013c1c9468b8d021a2a574c25906192b9e2a3850c95cb151c02a819e95c71a5c3054ae18cae1a5430446698d2619a256fc3cb005a0e1a56ec50d0b8a162c25d4adb8a7a154a34dc33506bd180634d86010cee13b256cc6950cad26364c68ad9133e06944c94ad9837a06c44c5498d931a26ac0d5899895af0c742e545518a7a154204bc4e506b2178204ac0950012025a534c35114d12b562e184dd0b6a177a569c151067a03cc0b84ab7866a2ada568c3210b9d2b3e27783630c8f19e433d864682fb05540be4acb89ae2b2a566c1d1049608c2565c5c30bca03be1a685e081d303a400580ee86f300ac1bbc52b04fa064a03cc37905e20dda03bc079000e01da564c05300ed2b1e01b83828bef102c1f6845e8beb00142fb85f4958b13bc2eb8ac38d4e19d2542c24b15092b061ab85e2957f147c1c0460d8ce21832214c2a90341107e20f842909752af62a181a09577150c0cf426184c20c3255cc25905712ade18b83628bc7170c2f1468d8072004a2fec525070111562fe868c87d30f8c1f4845509752ad62968039070918ae34b862a956710e423e4ab188261cb2041c15901052aa610d8219061919c634086708c530fb41f582308c0f18a427786070cf9188e5548622955f170c0d185470a96178a556c54b0341187e25f861e95570cbc0b24aa98d5219d2553c0e101a2004a06dc0cd01b6004a0b2c4c102c92a5e54b84ee82ff138c0aa80a902fd2a962e184e10af61782551c54d03452a560a98a949543194430ac6810c292a7e2c3859c953b1a5c3274a9b8a9a068254cc61b0ced2a5e5308676952b0ca40b34a7f864e29fa337c47d0c9e1a5c3374a9384821bba548c55f0ac918d631a86930d3d2a3e0e8822e951b14fc2a8455b8a0216ea2acc5590a02156a545c6050d451a162a285ba8c07180c3424a89863e173a543c6a70d312a16193837095070b7452c4a81860608ca53fc1d1040d29f6088814494f706ac4ca4a7994de0d8253bc6430c371a7430d4a7594de0d7a539c25914e30744195830c82b7053c0ad4a6f94c2190a536c32d01aa0d9a535c0dd029929a60aa810902f919fe29483868c93181c32444ff8be619fc27f4a6786ae0d242f446338d5218ca532c0af0025298e0aa817e8d07100c21845838b06173c3418a618d3a1a6a52fc64114bb1aa431146278d5e19ec31346a78d521a9a52dc2f30571296619283708c3f0cbc0b346058c0a187a52bc08b0dcd05960a980d702c90d9e0a9816486cb0d9c173836494ab0544265833702e1) (ReplayFast.packedGroup 6 0x22ec3de88a716d630d447447bd90c6229c5da87fe8ec70714450468d9892210c5488831108e0c2417b851b1642080462885530f7a05640ab868d06120bfc2a185410a7e30f43d0822f006a08442ab87970f8a1ec43d684af094e12d43d9845d085e104c21d876298a3211c28d8831035e2c644164c4f882630da626c2f705fe0dc2625cb6b16361fe2590c503108d2a464238b211896146c5484c4b9892210a590c84705ee0c2410085271641312641881c90f352cae03e8b2a988f157c573427f82ae054c25384b501ce09fc0724c45808a010c020888910ce2cec4074c438396070c4418bb310ad310629283c5070915a62838568889b113401c802d0f3d11363d6802b10b50aee22682ba987f05640aa80aa987b055c0ac801298770cdc1b04c39987206940dd87a0987321540d7879e986f10ec21b8b14977f15340318bbe986b09f40c74c3381160572239c4730e21148e2928523085930c60898115002530be23184670806125a616c35109be045c0be4c2b86a204240bc4c2989be042c0bd4c2789be042c0be42e982e6079631184ec83c3079417481e0984b121460f4b478d4e29741a285d702e615b404c83fa93fb136c5a383fa888b111425d441b880211bc20d49f181aa0a2a0f1c3130472078a486c90d13fa06dc4f84c2389b60e741fd4b2981ae2ca2604c32d181130863008ad083c7073c0f14c0f8b6a303a60fc0d7085d3076087814a983712fc5364c19869a17946094c17881602ea60ac02900e5304e19282dd06e51a7e02d819a8573116c33d82b88cd319a434f4c118ade175a607c1110575175e1a284d10bad303626b84fc98170f740414c0981aa05825f7c5270321188605e8bee82bf0c7c0af85950c42174635285d0889714242254bc5839e2f12603c0b30b161032058c58d016118be177862f03bd2f6625e8bd895fb073c11d81e284df165413746698cd2106a0ccc19915f9301619c85d496fb0d1c5be4c03863a16542e6435f85a209241af4c018ade175a5ffc35f17fb29bc2e74bfb897e187c1b3802f011a0324009426f863a09bc2e64bf98a520e125fbc5470339101e20380ba8cd718843354bf58402149c0c94bf38646173a5efc32704962f7a5f8c40308bd2fbe2c9828897db134c24384fc97d7121c1ce810f08c52f462828bd097d3135427e4be789b229a25f2c3450baa189c0b94635817e056a137c63504dd2f8e1a685e506e92f86071836697bf0d241ba4bdd897e2d925edc5a90ba92f662698bd882bf0c6404580c502bd2f6624084fc8c7f18fc3514bd78a56063a5eac20103aa158a5e9c03716492f46285856294b30d1c16b8a58831b00d40c64a95897e2a525e7c4bf02cd2f361a382db06e52f2e015819096af0f0c5ab43b98a3e0ee2532c05914c902c605882628457016c1154bc989be05f25e3c5210aa52dae20b8b6a84f314b41e28278978b0bbc31781e2978700641d88ade97830f141ff44498a5a11225dac03517692efe2968039172d10a602f8428850700d4295828303252ef60198382977714b45dcc03907112ede10e824c889300e41c344438892110c25d4427884e2b1a5ccc51f078e09e21fbc03917310fce1f983f6976b14845d9c27b03252ec612c82ba975f0e842ac4557879e15621e0c5410782155a5d6cbab14ee14040c9819104e2079c554830d054a066a5d5c1f104ee06325d4c54d033d2e9e0f3830c844308841b48250974b005c570c03f163e2b84034407580aa01d25d1c49f08c12e862808190973f15042ab4b9d820a02ea5cdc52103212bd62018af49733150c2908b978342067c0c9822903212e56296819297270bf41034b91805a0f240394b8f8a5a06425c6c12717170e4c21e84368beb02b403e801f0be92e26029813900dd17d62fa8392970f008c0568005166d0e562ff865f07292e1602a806e970700b41e6807297031c6438d842388d61c52115c22b0a8e068a20ec42308390e4e026839296ff161423285ab0bf619425bec2db06e12cae0248b1f04262caa5bdc54b033d2de628e8b1896ef141c2b1468186961a025bac53d0c952dce1a9830c96e30dbc129427f84fe10b25b7c4bd085d2db62728a6296d714541be45f98bf2026a5b4c02d16cf147c1c24b6586520d9a5b1c34b02f12d861a8817896bf096c05d4b5d80aa01ca2fcc6130bf117ce29885f296b701543484b5989b205ea5abc0570cf12d563a582c70e912d4e271817a964b14941c246a989b2298a34ec4bf02c51a4610f8547033d1a1e271835914c5001630a80048d03138c531467b8a9a0e7a33cc541073d19ce0938b248c97146c2a9416d82a205b20b9c15102e505760a7815c82bf053c0af417582a205d20b8c15102e105be0a8816e88570ebc21546218c961882332c67b0cf118fe33d86648bff18fc2ff460f8c7e183a331c6870cc5198634e8660893b1aa424e46378d5218da2fdc6810d211276339849c800b17ec00245f98bf200122ffc5ff00092ca60a98b28963f012458f46538756194a576c04f15d92a161a48a8481df170c077461f82a6187a05dc157017516462e285908bbb170c2ee45df8b86177a2f0c5c30bc105860a9816082c7054c0b1416982a605a20bdc15502f506060aa818082f305540bc4b5186461732556c05f15592b162708ac488b7152422d4b1780be2c5a55dc05b1575)) (q (ReplayFast.packedGroup 6 0x1f3c003801700fa2b9c0c9827b04fa1fec2c880ad168608342fc411d87422ad208dc0ab01f22ea44078889111e31140e1853110ae0e44293803d0cbe0c243e5860f000e005c0348c43024a1fc207cc0f90396072444140f98ec6223a055c64b0a362dda01ec03103fd00563148a90800b30e4433885703521e92001c847007a12bc17f8003000a1fbc05580150ada178c07c884b106a03f61b785e881f3146c0fa85690c9502ae28d8b26802b2dd43f780050a36105c43e883b11ae23ac0d481b310da07d402088a70f7a00540c788bb186a09941d888e901fa1ffa002c51b163200f400287990f42105c3d9851b095e0bfc18284b5164e118416087c5052a10fc3be4005807a0014055884b006a21b2055c4170a36055c25784b502aa2c9c09b80ab04fe001c08e8c5508b9001600280ab878e1562020c03910d9001601e8417094e12d421787ad000a146c2a985090b390016002803d082e1ecc3cb80230f42146c3e0851508ca1934328868b164e1f1429c85850c7613fc136855d086a1e7a002c03d082e1ecc1d083a30a661ec2001c847082e00f40ab81550bea000c0c1852710da07d401a8c35000e00540c78265000a30fc22687b70f661e5c3e08513075e2b7c20986510c2a19c43458b370c761e642c287c5055a046c09081231565001642380030a4e07d40c782650bea30d420b886d007200d400a80070062060c01e84af096a1cbc0208b1d08c2001422a80ab0fc61f843ea87e50fbe2c8407c8b1a88ab206c40a87e71032209441085131786104c2c28b2c815700fc05588d111621fe446c8b21024a193c62540ab815610fc47088c3100a144c5e180f995422cda055c0f9100a02ac3e940f9807e10cc0aa84550ff620043fa87c9164214bc58d841116fe01f432a875101f217fa22ac0ab0f9e1f443e68b21163603f62c28454815704a401f807d170e22d445f8b21166a18340344005802a11343d987970f261e643ca8b37015a01f402380048007000c403404180b602aa001c4170bea00f4416872f10121a44468800300c6232c21e83ab10c2006c09480411661000e20b85f5007a20b439788090d22218400d88d10252010425784b5163a238423080030c1201a41d083ab0cf6232a001c43f0252010456c86110c2e194c4658a911536083410e82910fb2000c07e472f82ae12bc25a815500be2ab41548b3b08ba0482348c1c3105117d601e86910e5e17d442d472f8f521cbc3db4691807a202c20b886d03ea00d40188007002a00e43488bb70f3600f440587dd10aa00fc3f988d111421f3c45a83b1026601f40348ae10c12232c3088b4515211fce01f8b2103961fcc44b889d025e193c215480b90161edc3d081b50f51215645381cb11b91f763f181cb0fb9212e42a879f0f42069c3d4483b90fa06a4431483590ca06a4440482d907620b43db445588aa18ea3ecc7e303861f62404c81b03862022403c03d0f3510d60fa8564882f00f43cd8157094e12d40aa88590a4e21b40fa8035000e00e40c78253106a30d416b82dd086a20e442587eb0236105c40381250e6120d62ab8831906a072c421480b901620c242cc55710b9215642c81bf0366215242cc8690352216242ec8290386210a42dc8a1038621622fac1cb0be920ee41d88790352218241dc1b703862152418c8a1036e21a2416c7a103561e7a405c1cb036621e2397c1c103961e7a2fac7b7037e21822aac111028d02ae0ac8155043a02aa0ffc52703fe064201ec5f5007a1fbc416403d807a20d40d681a70aa917d601e8835108607040e3855590521f6c418403d895e12d401e8123027a050409c872f0bea2c7437284610fde202c33d8555100e20ec41f87eb107221340268c4e9017055c0ac806d00251fbe28d8b188beb17d43f6c3d30ab11cbe028805500ae1cbc2fac8c70bea1f6c414472f895e12e43f6403d897212bc01e872f10b6014402a805700a6202c40781b10fdd216e3978309004e30f23f7c81b0fdb2dd41fd472f8fb600f40ab8155100e014c08e811b055a0aa4414872f0be91f6e015886c8e5f156425784b507860f5422e45338a362e7a01ec077007a00a401683d1077e12bc25a80f108be129c217883b0a6620fa2fac82d0356210a299c7eb0e5e20e201ec68d01e212bc25384b500ee01bc1d083d107a60efc01e805100aa117c13f842f0fde1fb4293886d032207fc29988b50ff6232c39788d08a6714cc0d887db0f96222c44485f50fe11fb625a84a7085e12bc078845f0fda216c42e872f10be06ac468485d919606ac42e485b90b606ac45a47ed8ff606ac3f6486d83ea2fba3f7c4b5094e10bc25780f108be21d4438886d0fde1cbe21e8413024e1cba62dc55107f531661d3839098af009c03943c18a420f0262ac5410aa5314e02f82a90335314613d8430989313440b94c3f905a06dc4214a5f94be0d825d4c88f075a2222590c3b3076a22c2548c06317511916318864494af295c36748c79062210c0d8882c915b22b443381c910f122b60d781b7111d031e00280c68aab22b42aa83a5075e231a456c8ad116a0ea445845558aaa232a346c525005a0f241c243098d1a30f40158309106206f4414455587462342184c8430d1a211c25c8309095e0bfc28d83d30aaa14f42a18541045e30fc1fd46e582ae056401680128d971b2c04586e48fff) (ReplayFast.packedGroup 6 0x161e14485870f67229c3d946e388e211d43c546dd847a090c36e4011801a004211bc2370dc518c6007800701d9022e045863095b72b6c29e8af895ff18ec57eca870b9d2b9e5a18bf70bb92b7e2d0818d02c11886260862095af13040b34a6f811e034c0b042b185c226e205ac2b1016920563a8881480df00ac037492189c20fac07740b5816a17022e8c317058a300c537869a853303ec14c426b821e01440a540e189820cbc04780e083bb0c640ee826b04ce174248fc3170b9d247648f892107522472083c7cd020e004a474c4db11d12ace29385628b3f0d4c2708ab30ae2178a2c4c5890b3d2ace270850d0a9215d42f14ab18b1e102c1314aaf8bce2f7a553c31d0b9d2a8648a8a8b180529e61f781788fe316d4562463986a61fc22a0c5410a1918c657e863118650a6619f85a9053211522e8c6390ba126b6290819292c708645a7491b8222136c5874915863603140ad4913818a09ba3e2c3230f891a2e19e868a920f00e45ca48f18a3a167a475c1cd05dd1d46005800f00dd15e62bc89b488a715ec22945738ae61d42474c3fb072e0ffa470c56107f52376006800701252366268834502e1235e0138b5c91a30d14624463f8f3200ac14243e187c218fc56848cb836a246a463c5210a3a0a2a2dfc50b0a0e16fa461c54b0b7d22fe0eb8c0a8b972c142e548bb89ba178a3ccc285114e06422b2c5270ac9114e22983fa846317143cc422d845a08c245ac8ff11e606ac47848b1881612ea189c31306c5229e142852b051122862d38466913b138c53448978a9616ea447c913120e070448a488b89661294217482d905a23dc4cd81b71369215629e8854820f041c5a94889862a220e060815a8af306ac4cd422d8af206841164881821a0662433c32b04e2219a20dc0c10835203e1958189101d21f627085e10bbe15c42a44879801a066a414c53f105216ea255c4ab011a020a43ac32302b521c62bd8232845f15ec562854b045d21a612c82b690cf07bc186486582fa016453148638656037c047816090c31a9c22a42159332258c10a89ac90bf170c2f3485d90b21eac0e387b890b7127c25183fa90b31e9c44281cb1121215e56d855310ab14fc2f1484b804e01c23fac7f5123520c6418879a85e70bcc029806e9077103425d4627899e0d1422a80fb0c4d20d641a81bf0366262a41ac8f3034e23c2416c82d036a06cc47f482d933e072c47948298a0a154a412c27506192086505891b037e27d23f1c4e302fa1f8c531481b8382262a40cc32b0312037c142481580a6047a225c545089616ea407c0270401202e1a3837290130d341b9480780aa0682402c4cd0c7520061aa8a708ec713043b147ff80be27f23fdc00703351fe65a08aa30336017c23147f5922206ac4a242ed86660b341b0429785ca26e210bc21705da0a5a3d4c4e506b21ea2146c30305191fce18b85cc8fe316d42f146b18d62214a3f7c5ef13711f9e26d80628fcb0b642aa47e382021f323f0c09709ca0d641f78a628fbf014402c81448fbb043c1cc84628fb30dec1f046278c4e05c2226c10b08991f56545815c815315ec05441d58b8e075418647d3820e2d223e8c05100e51f3e08084068f9b029457f47cb829a051c02980728f9312142018b088f8b29842e740a7814e2cf2051c15704b629c204ec0a301391f060c480d9051518c6318861c8d2f062434b419f80be067a3dec4e514d11ece2ce82888f63033c06f80128f5b0a2c29c84328f532abc02d8b6c8f3f0c0c17a8286813b027400945b3850e0a242d7c035032102a61ab877d03a202a42268aad0465162e12d80128a9316cc2d7422f845e1e7c11844538b862b0425d85490b16114c2df479f80b606823ccc25d061905b607d816c8f2f141428085be841308241464795865609c45d3479380660e22008c011023d1e1e02a819a8efb13941ac85e28ec7038c0b447518aee14322d7c5af0a19145626085148e5f0ccc53c46b3891e307a348c2511361078e31881e28beb0cb42fa468b81f6133c0b8467b85aa0d92104c3030411046e1d8811a8ca7012459946478a520e0231dc343180118d60228c588c530d4c60746218806309230bc4d117c9185618d86348c23008c56f460d863e30ca27fc4d109fd115619f845482bb0c8c0ae43b98a820ee2304c3b1163517fe0118b6a8beb13045f0459186961aa22b4ca7515ad15761948164889b138c226453980722e3a031c0630cf514be1a28a5d0d4e14ba299c34b184d14be26884ff02e2169c07884608a372ad453982008a2b0d9c0b3807f154d0386070816889ff0d142ea44b98646186c530815b0c422d4222ac4cd17b511361aa80a9030110d61978bfa885317c455244178be2025a1e1c4c709d90e4608b8b6086fb0cb40b240c780fa007c06342eb89da2b0c2ea42c189ca0d642ef429d8c8e13ba14dc10906a20ada14ac29d05d60a6a0fec52703fa064213fc3c316d107fe012851906f902ae0ab81590155060e2088786823704bc55840f981f21ad406086c481f3031406186b2815700c40094017952e173a001c847000602ac40388ad01f200f418480630156201c07c803d061222b402d801681f303e444781c310ad03e60e481bb10c1005e40384b9095e0fec2af80ab060a12d4456854701f210a408d81c90376232c3f1881b10c20114293803d0612))) (q (q (ReplayFast.packedGroup 6 0xa4c406804f0ea21fa42f9842a852700ac5c440ff9712205a000c13f0a6211a425984a5085a047400080ff072619742fd84650822105446287f70b0a16ac1488293100e226428087b488cb10f4256838b08d212cc22e878a81ff12b41c5813f08d212cc252842d0002117401580ff1712209c21d828f8f16165420884150ee209ec3fb40ff827e11a425984a5085a000423281c701fe0a3a232c4ad071611a4259845d115614e444c428f8b3a225207fc13f08d2159429e40018a6204fc08e8b4d0a962ab400083931026071c4088b5b15ca207c58f87d68003152c403829109660e2c256813f08d22ab422f8b4d0b4e04742e186590cba2a74147867108f601343c6841108ca000407f478d913222e40e3893888f72ab45a68813038e1f0a07fc43d0f1a11ec56180fe8f8720442b2881c825704ac5c546358a6218d2155c54b055616ea3a8c02b04f604f43a880ea884b14ac212413f8f8604fc42047a78f7615943d347c391ce171e2e38ab28f6b00d45d9479d914a18b60e587ba889304fc4734379889215641e785a70a4210941bc853c8b3b12cc252842d095a0e2c2d3845d110e223429c8892889316742248521164e225458c81af10fd16762ac83cf0a4215942a9853f084a14f625984a5085a12b41c5845d11ca22e446a853913c112de304864d15b218d2212c5c505061092224c4490a420e2c25b84ad07a6154448583fa889314841c584ad094a12cc3d784490f8615642a983cf0a7e10b43da845d0f8e14e6208843b0f15112629085c50506155c212c88b0b390de62e38562823b2ebc08e413f89f6217a08ec845023a04fc41e83ad0f3904fe08e83a1005618b409f89ad120e0de446688af00ee01544398141036a226a1bcc11d027e241c01589ad0c5a01541bc83a510890de61d088b710de22bc58981b5113104fe1d0813f00ed09e613c8538827f18b402884ad023a171c25b85c5027e0de446685210a7a14321bcc62d023a015443981b5113605041bc413f8c5a015445e83a9074a112416181b505f20c1c43b886f027e1092224c2f9060e0de40a0813f11321096212828886f304741d084a5096622bc459844906f2314245ec8450c5a014408e83a1096e12b42908c5a8a7b14f41fd462d874227b208ec8bd119218b408e88b6917b18b41d08ab507d622f42bf8b7f917224e62b288868c5b24e41d983a116fd065e316819696ff27bc3ce4939908a2326290854085772a6c15d80628f03171c2e289388b7317142e1854b0b7109e601c830b05f209e462082068ef31de416687808a83171c2e28540909321242b2c5c703ea1592459c89f0752226a457c8af074a0ea445948af91920ebc4574b7b8b8e1714296850c8d1b1a344f04b758a2614444604b7380aa27b2221c4f708852db6294868281cf039c60980ec96d70ca40b045ab887614dc2d54b698a4207d40c7498b916a070c0db898a8d2b15bc34a4b61866e132c56743218642005a518c4cb002d178e1a785e28a2f13641a5817c8043008428b8186927b0f4462b413580a600a409a4911927a28c449b4821904206cc0d38910946328ac1d88a3e927b2d8449e83a714612d861d183ab125d2bae29d8aea931f263c4cd81a911ed009601281868d5f1abc6024ac3899613bc56184fe9673134c5f846318c6230522b4c311048e15a2341c4bd09021a0a291c5230ac6171c59c4b47862e091c5fe83128c7b073c31e863a8cd3300c2ca866882eb0d140ba48bf86860baa359c4c10d6505b619e816c8f9f03343e740a1814222fa59bc4d1168d0ae603082b88b9b0c842e64869819621a2599c4c909961b6a545ca8b15a12be649286d88de31bc43694aef89b6117a254c4a915f128ee030839e8c47188c27749398a9a1432498caad08b9082610483829257231c4958931127128b6280839e944f0c7c0ad46af96661aba34bc32b04061a5c103485d86721a5242cc85d10b11e6602d879893330c945774763865a1d8a23cc4790e2123d647a89ab036e266242ec85d038a072445148c7918e28b41d38a3a92630e9449848c7875a0ecc513486988162cda3ccc69f16f62ec2387c11110d10976463825c85172ad41c08ac70a520a2a28ec51d0a420a1a239c47308f21c3a374c6e90dea08e4386420980720822175c4c905d509760c8879884b7096c183825d10752d3e196858b0f620a223ccc7990c320a2a5a4c31718752d16356845c88f311e435d4b3d8a4e2f2a59bc25b1739079626581e502dd2a4e19b83628de31bac34586f08af315e44c74a0995261c1a4fcc4e10efa0d6422d817c8f2714943c949ef80ae27b601580728c47188c0b84925899607940b845e38a92178a485c02b0fa124262e1825916e5223e4858925121206ac0e1888e924b242c0e581b5111d242648481b713d9242e4858925034e06fc4474925941206a4492490b93f227bc0d9890a8e63036406587cc84130cac019803704111b8e371873308d61cc2206c39f0a121032579c0cb01b2029a146c5210a3a2bcc1028203005e0a3259ac10b0912117a4d0c40315ea0f8c22f42378dba08da109c32d02a6162c186420f8426083c4d04b338cca13ba598c4730e292cb62738b80846f08dc3764b218e4211d43a94b1d8da608f436a4b1b89960cdc5844b0f8e5611d43c14b098c0e05ca174c4cb066e0ba257cc4b107f5) (ReplayFast.packedGroup 6 0xee64ea822112ea04bc4b3851f17320f1c2a883b912a627944e683ab174908861fb800700a2016c48189a3105e26540d7822087ef213441e899507ee268c01c884112062114110c9af173626b442681b3136e08843ca4845907a26544208903109a0fdc0d789a2908300e41e687d0907b20bc4d18abb135e0f1c0dd8903005a1f4241bcb7913d120d61c0848d07fd20ce2ab89d4905f20bc0d48902905f01445c1482b93ba209e2bf83eb13c9208e0e589028f1b0f441e483bf93aa0e844e183bf139a209c4d1878d136e0704411478d96b62794298882b005225d4215864d15b20e4c58f898512ce08743c6482b970a2e24091813d130a2e2c2098974904f06ac411c995103f1f6c4f0480185b616f23dfc33706c11a560008bbe8cdb05544004431875610c21fbc00107ed146626f87be87ab0d1c34a426d87aa19b2012c51900490086136802082eb13440ba422f86ae08ba104c5fd0411096e182825a903b0004433479580021e5240bc0011759204e1a9887c9023100c24187ae842b0d5c186421184ae0a62107c20f042a25941088960901b29ec4d14807929e25341d78950827704ec17245118272050423044a7894e144209fc5e9027d200e23a84ec8ffb0c5c518459d8b3a1ff450381a912451ff60dd81a512311fde4c588b5133e06a44c947e987d6118a3ebca9b0e1d1f5621889288937003400380908833297c0b8419984b20662144c25905b20a221efc3df0936106207ac0f508e22492017c329097e2f3c01783668f8f138c3e1ca6310ca14523dfc40b022611823ddc5b10b5a1432017c517005e16421b1c31717fa0d8a3dcc4c90c03180460147af872e2bba3d5c4d70bca0d342ef47a794ba29522eec4dd0bb90ce619c82ea8f4712fc606479d8aea15c4286478d85521e1a3c5c06d00d6004a017c07f005e29920aeca6305e2059a063c875018e05723b8c547043e09e40ce4751805a0e0a00ac771002a1d440e088368f13139c2f347818ace2c04217466d80aa19b200ac771002a00040de882a802b20cc00a88528ee315644224751800220aa329c34d11750bd618182f505090c2603e865283c306140f040ab81560c22151c14d05460512399c8f50e6623fc0d7899e8e6707240d888f286cb0b441218364888311044e3435f86220d7a1b0c31106c1152e52e86a714aa152c602436185a60d82107c099041d1a261a386888d2b0b5c55c434386861a52387c34904962a3a107c20f04291a2616b8bb08cff136c233465f8fea06a40e18a108acb15944cb465d85ba27c231ec3430c79195e1948b7c8c5b100406186688c470b6c542460d925e183449b461195fa175a306c3a5128917ee1938be2832f065c32f408b863e022a2f9c31516c113ae2758a990c29171e0008b968b57179c4f145a386b2309a2cec9f713e606bc4874597863a29d4601458589be2cd2176c31705d90ade12c82d7068e0ada2b2c905035226922a5c0f10a7b169c2314539906a263a295c67714c2300a288c4af09f9039e1a680e68973092c53f44b7823a2602256c4d308bd129616e899888f712fc27e4465893e0d9a224c8c707560ed41d88a288877137425d443187460ea4496442d875e24ca212c4cb067a188a1c5ca8b0c190de616c870e860f090455b42a5864a0a8612c82d709710a4e27d8a38851f1f545f94279854a0a820dcc0550cad060e4c889a9037623f209fc4d909f904ce016867e823b04744bf843f1399047621e843b1309046e2178bf9086103f607e89ab0382269a07ec1bd037226d2020c54f0f11000609f8001120e010413e828316f604745dd8ab507920f1c1db85c7114a103c31687fd0f7223340988045186e238c2a581b310f50106000804101fa14b43da84a5096610c45dc40fd80022eec020800116f6241c132811d081e046c1e483c7076e04cc3d588a3113e22a444d8511008a03f4455854b036e21aa099c00102360f1c1e48b7b0266152c42281cb036a1e8a099c00102360edc1e383c9120e0be4183828901ba0104099818310b104ce25684b308ba234c3dc88cd11c604cc21d8732830708d4000811b0792072c3d3411b956a0002020c00102360104224411b84f2000207ec585162a1a242cb40158b8603f2000c001002a171c46740159192005446d85270aca1e04448887b035e03fc3dc40159092005207fc3bf13dd00561858301002a20cc0d8882e800304fc2348379071604742e2800107ae03fc45b87b9008a060c295828311161ff42d1811b025e104c13e8149186e228c47181b3155a21ea0c1c37901fe22dc000813f08d20e2c1eb811d094a12cc216818311bd03fe00080ff0f5e07245bf40ff86f204fc23480010b8a03fc147852b050609f444585a2851f0de409f800108d20e2c1eb811d0b8a1294259842d051e149c2b282930f4e06c43d18c470afe1efa149c1c90306224a147c13f0a62000447284b70f7503fe42c85650f39000609f8469084a0de4422813f08d212cc252842d005604742988b7500022304147839310462e2400080fe851f047432c8a9d0c22200c3a880ff9152071c449856511c9000609f846909661294216838b095a000407f80f1087a117c147813f023a14c414981b5036222142b288a4852721ac4378411025503fe000813f08d212cc252842d01fe20bc0da883681ff00ac09f811d01fe)) (q (ReplayFast.packedGroup 6 0xc9c48482d70a92062c3cf43b98bca2a921c9c3170482160a10bc6370c660ccc11e8195042d0b3627082cc8303137c618818086030e7457741c7898e0c820bdc595058a071a03fc07f028a1f7c01380128103137c20184c102a605ec531815d18620c0404040df81be1f321bbc5b50c720fc423342cd8be2177a164c40b0226033c5af42c786961f8a0bcc355013a05e215dc32906961f0a141c4f3097e2d940a985c315960f9420e427f8d0e0fe44fc402389a6008a13ec43f09fd09e66188b5884ef005425d426d8ba60a44136427187060e040038a2c84df0324083426d8b7a16a4004422784b20b6431442258cd6220a110c5e509f9086e5128945036628420fec1fd146e0e9c52141fd87660eb451541ef848217ca0ecc475180619a435184990cca200a0e4c7ed11f9071e18b872f0fe507060e082c9059a1db20e0c727058a1caa0dec7730b2a1e3a0dccb3309dd039600980e501d6023456b4167865e059a0cbc2c70323095c137418f85f62a02027c04f032e2bb2060c0c1031e1c7c062872c831f02fc061874081831cf439280c10edd04b62af88e0825705840b182f101ff127c0be407d921a01f450681a9127d01f60e181ab122d01d64108a0b13f606a4493406993be06ac4d240458cbe1fd44fa81b71401010e07888a0807f0fbc20b403d87fa0052011c4030902118200eca9b12610066023807d0bf1002600c89c3003a277400483a1074a0ecc1d789cd1206275401189af008603fc4064023803a277400c89c300120e9441389cc803f11940be400993c2002400f8902801301144d1801d13ba213442781c90396070c4d789b70012265200fc01f003a277400c8023132a06f401f89ae8047278402289a300aa007c01189e5003a2774426884f0fb600f4293802b167a26bc4a981930b8e07f40f781c70a9a26dc4e6881d04f22cac3c3822712cd011600e89dd036e06ac0d88903132a1f6c4d74023803a277402289af0046268c0db81ab12061f6c4ca4023808a26bc00e89dd109a213c011800916b60ee44ca4045803a2774426884f039206c40de81c71206268c4ca89b7005607f4112403f87a20efa011c01d13ba26dc3c68822803f007c481884f109a00744ee81c9135e072c4db81b71346070c4ca89e10013149c0fa886d031e0024003827704e229dc554850703b209e40cd401f803a27740228995038226dc01f801f134600744ee8045132a07044db81b912ea008c4e685310032270c215864d15b20e4c5648984808b007c5b989a28047008c00f89a300c610e42a687e700aa00644e1801d13ba144c46b8ae515362a444b382910142010c4ea804512ea01a40158995038226dc59d8985008e19ca034c05500ea004c088825f182d01160148135002602cc230404391ae2a44050821b1536018c02a801d13ba113c58989b70576097c009802b0382265200fc01f132a00744ee81b1103e26ba01fcb1313a9008e4d7801d1055007e00e81ab13b9007600e87ed1205007600c89c3003a0ec4419401d93c220cc01189b7003e268c0218019138600740d481af132a26bc5da8b6912ea09f409789e90c9e17fa011c01f0366268a00fc12b0fda240c00c89c3003e25d401180451576259c01f80690c162a740c84069975e01a2022c12b0fda240c00c89c3003e25d401189af008a259c01f812d0caa183c03481bb074e0ec44ca89cd07822752096c7ed0322240a022c12b0fda240c00c89c3003e25d401183ed139a0e9c02280690c162a742ff883682571fb4481801f12ea04b409289b7162e261200fc01f0a8608844818559079e0ef44ea811d162e067c09589b68443007c21c826d07a62d5c4ea81350239007e00f822112060f4c0dc42218032270c58b898503221944338855716f227544f483b10252104423e41918032270c2ab8b7913aa18244f4401f8ab2007c1de89cc8257213442781bf038a26544d78035173626b410d827514e1007e00f8903008a0e844db801913860f3c4ea838f0cb22a7430481bf13d20a0c4ca401f87a600a45ae40198322006400f89dd0a3e00dc1e38384803f007c0e18994803f006400f83c513aa06dc4d18221139a14c41d0852d04fe1ed45dd805f136e103c095898484ff09fc0e489ae84ff006401b884d0396070c4db8817132908861db801e83231a34481403987ba108200fc019032226dc00f8995038606ac48181b91345007e29687b48033007c4ee8019136e00e40c8c1cb036a240c4d1802d16b900e600c89b706ee007c4ee83cb104500661bb827f135e007c4ee8975109a213c1fb89a30aa2240c4178019132a00e42968bab0d2a205c0c889cd00b6017c0f383ad12ce26143b88125044120be1fb89a306ee1544481801f038627722a8c02d0796050403a43f786ee007c4ee81b712060f2c5894377803e2774426868d12060ddc4e683f7132a1a540db89a287ef007c4ee868d0773070c48143778d1a240c00f89dd06ee072c4db4377803e2774298897513aa1a3448183b504fe26bc42681c3132a00e41bb89e9082a2e340db89851346017c40b439580ae01ca13fc27f132a007c0de89dc84ff09fc48183c9156909fe00f81c913b9007e2ab801e84432b844f2401f8442259c28f897513aa0ee4481827f005a0f342a889cd13ca012429a8b9912a601cc00f807d00a6261408e80ad0729) (ReplayFast.packedGroup 6 0x1ac0a484dd09ce17c42148ae700ca02641f785e106620ac436c411980b2006c2d180f10db2109438140e58e061c2c38a817b0df90346492833706821bb200dc0590036054c2e184dd0806130425d80e1065e17d4068836702ce0274072839d0232082404782e108d211e45f88b0b016a014c02f85db03d223dc4cd81af134d061e38a86fd0be61aea00dc2ed09ce0ce4169849707422b3402c84dd087217c436c8987013a273c026838f0cb218ac1b085ad00361eec3ce83db0bc20fec19880990561006e13281db0a1e062c4cb8187004a006c4e283cb12090d8613284e70be2016426e81db0bba119c2b88575081214340c58997178200944e2433985da07dc02c42ed85a6114406180f100b20ce427382ed05990ce602c82d308a2139c1ac82cc85db0cc457c42d389ce030c2f889d685930cbc1b342b189962c22155cac7177a058213dc45f07fe102c29641e5891217e208cc11903c90826273808f05c226cc24183fe83cb13741bb41c18be2027656a809d011f023c0e08776811f070404740df801211444c3409d95aa0ac2047c72905a61daa040c2cb0d6d0166040808f01c2016402dc0df0c410166047808100b211e402d8391166617d4276867d0c921c2c36c86bb0f7e1bf202dc47900b5023e04080591662023c6148b3309da19dc530891f0e15023e59884e70bd6023a040c059065e027426080e10906020431080d70f9214a40b4808d0a62079458085890fba305c15941e581c20cbc26080d702d2023429887c9090621a40ec85990f160e643ee806505560522040c09d09060384260832f01022ccc2fa80d106ce03941cc870b0db21aec37e833706c219042a5871c8103020404ec05902a602742448c290db21c7413d81e5072e1c7429e820883cb1c7407881e511b109ee1cb805902a6027461484890412169c3ee8b2f03b1082636c8b0d01e215420ecc32f01aa21a42c640cf89422e8a04ec4e701860274358871d019e08a430640cf813a0e440618b3309da1b6433a86a70e3a297430785a7072e23642eb80f10abd0276061805b8e3a1324276867d0c921c2c35d82ed0e050166197805902ca016404c84e70bd6016c04e80ce82df1bf46018714819f159c4f5805d8e2a165437e405980b2017419785150186139c2f5805b011f125c4eb405b872e016602d808f00b2033c31080e101bf2fe43e440cf89ce17ac59889d6813b139c2f58b31013a033a02cc059011f0264234808f0956033e59984ed0cea297436c82e911a21c3204ec2090592271438b837b0e25023e234805b0132139c24b840307e2023c06f85a70cfd023e38e83390e15016e04c832f013a016c04780cf0c42130406b80e10f9205a4580808d0a62118a067c0cf09be1614534810b03b21384204840b08c602342dd878b04f5033e59986d9019e169c23180f102de079638a862514c2150a0ecc5850942059a067c6170e39023e04e8059865e033c04780590a29023e2018aee80b7027427385eb03b20234047805b03ca21a4298807e84f7140429f838907ad07962fa80ce83b330243b180cf89ce17ac4eb80c388ea1c5204ec09908d2120c24480cf01be027406180eb09b6177c385409d813211a406780df011e023427385eb065e016c1b3809d0942127c45040df81e2128c0f2409d8c1e027406f405b8f62014402d8905134a06cc4dc827b0352265a067c32f019e0582061c6bd0e2e1bfc06181d8819f120c067848908d202f40ec860d8dfa1ee438a41d98d7a1c5c0ec86fe819f0cbc0b084690132059c250849f019e037c2d3846701e207960f286d881bf2ccc27686750c1a1c741a283390da9033e06780de8c1f1c7419c88bf0dd911d623a86ba8c1b297435381730baa1b6a23ec47d0435082632382088c17000441244a3811a128a1f9c7cd08160fcc57745f989ce0ffa2f9c0c303b107f60fe860c8947023c61840838946020a2e2c5df0b8a12a22efcaef08ce11a42d383388b8f12a45774531821e14c22e2c56d10b914be26d84c909ce217458d84ef0cea15b404c852f096223a22c6c1690567023415945838e6a11d43c8455f8ada27f22a8c4db02d62bbc2588b370cea06e2075c32f0942102c0b38367011e03aa040c32f01a203843e68080813b137c1aa8a6302fa044c04e42eb89121f72164cc27066230a408584df09c20b2453680d518121284046807f002611a402e88a105d514ae29584ee8a932fdc5a086528a87300c37e4531820a004a293c4890a4d14b63c583d68a4f004c3c58c1c8103038404044ab89c2041e61382fb1852042c04f810704de305a14dc95503f626c2084c25905b219b4615810906a21e6414d42b3811e004a117c1d1045d05e6159858d1185007e1aa81d1065e138400f8179013a1f4c2558a62803f0404064801e8a0f00b40a644e1865e29ba252ca87180502ee04684a1020e1f4c05d449984961292117c57b045e1c3a23ec1cb1195119629c8465105907c60f381f1061911962908856889f03540a3441d81a6023c5b5441780ee223a130c5c504c1047e5de8ac70d39028e0518229023d0fde18e801687e313040b343c78dc612544d443c18f8a19da1dfc69f0336017c5b1428397ba12fc0a985c309ae2b2c3d585e50f460f941418c07097503fe4318a6d18120354250808d0fa603fc17d80bb020d0e4e2b78392877b)))) (q (q (q (ReplayFast.packedGroup 6 0x840378bde80b70d2412581d106022bbc02d822c825b1f1436340eb849608ba037c4e70036008412582050bcd01a6551821d15dd013e34f81ac809b07d4399402180360c9c0268069179a011403789a50a6603ac1cb84890042277c38e86d9036a06dc2a8804f137103ae2ac89df01c3153c388406f803601a41a6804d182614cc36c84cb00b101a627385e7003601342fc84890a661b640e080690e06026421280f1025901661fb86fc80430134244839709b62b6c02c802108ba04444144059872e006c02685330952026402c40698e0606ec36c40598436088c1a283410de9013600d8327009a01642018069008a0384405406980b2100c207804d00360c9c21c89a50bf20e841cb848310222c2c4e78aeb0cb22a7403480eb06e601bc1a5834705e503ae15682e30312062c5c48b27120a06dc4ef40698742265c2b2806903fe0f344e24059809a006c1938183008a0d1c1b980e105ae03ac02c4183809a006c19384e70186275c24b8183068e0dcc16b8186830701344eb801b03920b8c42881ef07a20da43ca856481c3011426d8a9116860aa4233404d89ce01342f38a910036139c26e85490c7216d42a3819f185e118c3448483030d0136273804d0bcd01be41685390a7e2f1a026c183009a01bc241855900ee1cca037c01b069a0c9c02683710306100c26d80e108f2204458582ad0b620b8c2fa81e50e6626340ab806e83cb192c1468b26809b060c00d834d09b60dbc026846508d211e40ab81e48307006c1a684db018601340c1807703de03864ce89a901c2069442a8bc71321060e00d834d0186013426d873310aa154c2908557030501361a684db06de119403b81c9009906b61c888790359088e158821a843b2a8c5a2421b8da60d0c36d4203956a146c1014215933a06ac4c8420d8a620082104c34704c1081e0788469124908163f8822e83f7036c0a641f580de26320f7c3d1079e1cca0f2c3d300de03420e4c3d1079e20b2026c9b3133a01340d981c883b7161c34441d98b8610ea0e0c111029106ee19e82b0835f14142ad41ad87221fec0c041a7880605ec0ab807082f700b4014842e82af014c02b8bf08293136c31c85b50fd104b61cb84630f5e15f4254411989b605f408987cc81c327444ce81b11351009618680250b821182068c57901a206d440d40d19326069c4cf40bf843611f449381b71415026e12581d1064e2fd425c409192da23b447b813111f902062808b7680f712d4012405b87f21f5a026c9d1036a2672024cbd504090116551869f17ee066c5a087fe804b12cc558830c804312243d7401b809a008400d86c90646005c51884c90daa1f84386402189ce006c0108045009a17e403d820d03a20e5c4e784390742214c428822900b6196c30980490cb218ac552817f09b60094201848317e22c2c07885a701c101ee02685f907420084022885310a208a41cb89cf154a0744106832b046a02044348489029201ec4f389e303f607d414d80a106121e2c4b4821d0ac901ee3428223046100960e8807b09b6214c1958265098600940c585630ac202fc096402583b6265c10080250f26271203dc9b10312203c4cb81bb120901261958203040e1a5c0c4809112d201ec024809a817f02fc0534045808a079400d804508d2139c02685f90906136c5668251010226c46168ad5163a2ccc19b82e9124a13b404c80f10cee171430d86bd0da2222438b404f82722412022c0d1024610e402689d70bf20e841cb89cf008a103c201804f023101162fc80210036139c36780450db207bc3794149872e118c078810b02220522070c15701c21b6a040c2e513720b5404040d181a2100c27385f10bf22c2c02787af0d5a269412882e5136206b44dc40d18186275c27385ef01a216d4128817b1351034606185f9072e118c07880d104a226a458e8c2d02f71fe4172899d035a26ca0b4c4e70851059e6188c1682130ccc19a8760808b12241cb810b0b0a0114259810882af1324357414981c21b62047ca09134d0166074805912ed008621c8021081e100c026808f024612142fc83a1072e1ebc08889d7139e046621b805a81f30dfc1eb409d805a2c92047c40309ce027404785f90906013e1cb89cf07420a4458587af055a0ad44dc89a50a76013c10681ad0d21016e1c78aed071a01244d2853512d208ac4f340218036139c01080f9009a0464085848900b6011208cc6d90996046427740f9966213c438a86770c36006c07c41198cee186c38a80f98d9e245437e40e1899613bc21286750f4e1c0206fc3ad149102fe0ab88b080cb00b401b814480b7136c53440458f5e102425a84b309420e5c231805b112e1a142dd84a90a7e0fcc04f806d0089016e04b835914f1011626d827b17760112026c4e70be1008602d84e700ca02fc2f7801b03b60e840748977072e273c02686590042159c4f5404d88720e341c78537009a037a010ca9d0c5617fc01089c51776265a05fc4e7017e30b402d85ef13ae160c587852f1641019600d84e7092e019205fc05b09ce023e170808f0fdd0196074847300b225ba02dc4e70381016607c86cd0d7202fc37d401b865e006c02c84030982038424280d700b605a404685310f5d016602c806506a616d427382cc81cb170c0e8821480cb016400d85a30bf212241cb80e501aa04643d784a103b2) (ReplayFast.packedGroup 6 0x17c0ef8b3101422cb20cfca970b99060e43885e6814321a43c58095014102fe065805f017e1c2c0ef80d516d62374281802700e60f444e940bf817e132c27686770f8a1b3a06cc0d5065a096416c863e819705fc36c83170dce090c5b0405f817e077c02f82dd05861c2c265829d169102fe0bf86d880eb03ec0c1403380662fe202fc4e70196179c0ef805f029a0364535814b13ae24144dc8075033e072c05f419f82222cb2065c1df00be053406c8a6b02960d5c0b48325019615ec5628af3155a08cc18181d70a621e5c54f85b28197077c12c88810b86067c06585871589017e0d2817f03be068406e8485091e050c2ac805e8343139c0d9832506920dcc2f3885f03be2a0c0d2817f037e13740f3848908ca06842ac8219021e2c1c0a1883103c906fe0ef84e7092606fc1e78b07105a16bc13a821f0f2e07d20dfc14300be06ac12e41b3834a139c2f88aa5036506960ef825911020d3c27381bf064a2a0c0d2837310be179c0cf80cb02860a2445381c50b3215cc4168aad03eb2aa42578ac0838b096419288a7069e161c3d98ab912c6142c104821f095e178a0dfc4e70be2094c48289b9038a26c20d9c1df09ce17ac48289b9037e050c0d981cb134a02fe05f89de837f077c06c81cb037e277c5cd8996833f05640cf405f960e20b402f81210342002c5d041ed9312287c21f8a2283cf15dc2d88652811324ac0448449086210b205fc05f157901d605f8b9b00e9056e12c832515520ada041c4c709dd010e38c80430036140c27385aa8087020c02181ad05ba0c941a680ad849a0dc2023c047015a056a0f1c2d9022216dc15e854d08c5013602686f283871d9c2de80090ed216a43b0404d809a1bf207fc58f04c501360ef81e306b2055427385a303da0cac0e182dd0f7a2a0c34381f701fe03c4163873103121f0402682850b26079c2cd823104aa1e743be85a70e061b3c5a8833b032a1a6431b829e83cf139430c87970efa0fd40f341ed83c6077c1ac81c3049a2a0a0e1c1c30e15079e261825a83c7077c0e1870b06961e2460941df80221aea0eec5a90e05070e0e186f2839f03ac37341c3866a070c0d68241098e0c5c56741c3866a2d1c373418186320d040c041b7890a07ea0c0c1cf036e099c0ee8180836f18bc13485cb03bd06a60d4890f13fe06dc4f941ab8016001c09041a9835206ac0e189188353283c0d4894083a7274c480812f12e504a64b7896b025223b20dcc0370709033612f80cd080d069616b82590a3a154c58c853f07a9060611d8bc4825b0f740c040f784ae0b1414c40f583ea0b2c11e86410d35032e06580d9002503ae56881e30d41031e27e83e7088d022649584490fa90066268832317e60a3c57f86990d46022452e860511b2234400c8874818717943d584d71596170c0a984bf050611ec1f28444815b02b406340a982a60cbc07240a3960a08aa008c011045e131c0dc405989960c82008c059002208bc238804309ce02a42fa8503014502a61178471098e13b433b8a6118422fcc36040a3892a274a008c1d300b20044385404d83ce0bd2008c32b025a170c02184e7069a01340a9871908e202a427286870bea218c0fb8865092a004453280a30426162c0b087a903da07a44ce8991034a0f1a054c71908e2131c276867514ba02a407586f08153030c36c404d825a010c07a80a9008604b407a871908e2131c276867714c219d431b821b01ee013416085a7059e081414a404d8f5213941a6804d06de07dc40a8464809b1ea4272834d043a2194026421d86562154325828d0aa5086e5f986c6840b065437940f58e3211c426384ed0cee298407a8bf30d7d074e3858059025a08bc10281d30b2611c426381d589da19dc53085c883a70d4c2e1832b04b2054c18681d303aa0b5c40c83bd169e1a2402f8ab8840b08bc3678471098e0f0427640f5898e03d4173801680b3010c38c84c700b1067e0eb821682bb19240ae412d808604b438c847109ce17bc4eb85f9092a0e8420783cf07760f141e889df139e271448286350a262c44571412d8e3a04b4021871908e20ca427382050696067a102c0430e32088c238821b045a0d2c021871908e20ca4273819f8bce275c3e38494825b08bc264847109da19d43538455025a13b433b861b040a308410e82a50d8104b611784c908e213a433a86a708aa19dc096822f099211c42748677064e08d40cf87c507ee1b1211ac4c908e213a433b8239054208d211cc3430d8508d623884c90d9e13ac37e422f80861c62116c0430e32088c2738343155e1b4a115c24503c1088e1a280f481870d0407a4043818605fc021421d8d82185436f41b9862e005a021c0430e42010c265801b06421c8a021c6d9099613bc33a8a5d15a6010c06187f10e05010e0dc86d90cea1c7402185f8843713246108746842f0d3c57441ff830a1d1a0cfc2d7033d030e041801b042e2b4419086a3098a132c33284f101861b6415d81fe842f006c373420598421b820ffc6e707161b3a021c3970d4e297426d8b3711b213fc258804283eb0b2c10b41ef81a609ba0f2c2810c15072616e844e837710e413641b588de18b20d6c01b0e31067e1258998830f136c4d04183866e10620aec2490cf50066056801881071bcc385833504820d8a037c33504720c4a010ca6305fa020c0ae401b8036)) (q (ReplayFast.packedGroup 6 0x30c0178623003e1d4c0188746803f021400f87150802300c0268668807f1d74200866908da0ff43ad401f8f2200c43af401b8042006c00f808302fe00fc36c4083803e006c3bb878508aa016606b86aa807f1c0c07b871c803f006c00f8aab02ca0c3c38587030dce0b14199824717fd007e00b84d7003612fc0108083007e1c542ca87030db20ccc00f8092807f0c742678059007e1dea02cc337099e05442e18153080216546018699093a0f6425d80590152024e38186e7058a15a2041c0170036135c25f802102a61e0c2008c030d32024c52e877702a2133c0b6849d01320f64229401b802e006c04185e90ace1c542ca89ea810712fc246803b8bd22fa200dc01717ce1b6400d870b066e1b9c123803b165202141af864503c100ee19b871505a2165a00dc017004210e40a9832f086a1384072800f003500c60518c028043005c60d86fd0062029c00b84bf007600bc010813f091a1d92010cbe7005e008413281f70d0e04043e680d30d3a1a3c05d8764806300ec00b840f0b2a020c13285670062029c5f380d8806300bc5f381f70d0e1ea4080824f0f9a034c34e868f0062167206ccc030d321da44308760814f00ec00b80a7010600bc2f4824f046e140c51040a7805e2f9c132868706b21ea4010824f0fc6034c34e80850d1e00c405380bb0f0603ac3ae40bb891a0b7c0a640a784ca103c2ca85670b39020e010803a808709042cb403b8db200ec00b84bf07fa010c5558b29010a073c3794043866e054438a86f30e220904200846d0b2e19a40c080bd05921b9a01dc01700761b54369855d01861b5c36d84cd094a18ea01dc6f3002e1c2c06184cf063a2bfc38e40178e36004601d817f014e077c06c80110106005c02181df0076126400880a701b2189c3fe8776802300ec00b804303a2077c24c832b0022139c2f6885110a6085a053c0110db6005c02181df0076126427380110bda2144429822901b2131c38286070d15020e0dd874a808f092c32b403b8de600441a1871c8037029c01d40118036004201dcac50af6011a008c0110075005e00b86fc8077005c06e803b035a020c379867d0c920c1a01dc04300761ad200bc01101760c7400b81ac8037006c0b440dd80361c2a06cc1ad0075006e008801a81af2984553401b8d7602ec06b834d0aba006c38c84c7165a13b433b8a6102de2a0c60481f30cba164c0ea40d78d9e02ec00d83230e32005e2638016817700ec35d4047808e063a010c0bb019207bc010800d056502ee27087e305f60cbc0b080bb06cd008627180d3019207bc3e68020817f30a4083810b017d03360ee871c817316840c6816280df102c10640478b72011a000c00103e1016605c80fe8023048c0084047860605e201dc059008e00ec037855d0e8e132c02184ef0cee29845f983f70e71016602c80cc81ab153c3a7406f80de1d7406a84cb00de010c295875681ab00ec3a3806f80de00ec02c875280df016401d804701aa010c3a4856706522b7c281806e81ab010c37e8aa10d9d0136026869880df07fc3a985951405011e0238759008e00ec02c874c808f01bc265804709de0c4433e864905a230ea023c0d5008d01be03780d5819a132c02186fd053a0d92066c03b0db1032e330866707bd02862428a7c80eb040c066406f80761d1a026ca5d0d4e09f446c404780861d5a01fc2c500e900ee02184e7008e013401f855d058e1a1c04a803b008e139c050403f89ce013401f806e8077029404f80db07fe01b401d40a1891e0ffa01dc37f08662f5c01d406f8d0e0136026806f0a661c62037c047009a1c64242840302160c040218c29013e036c61682df028d017e0bf86f2809b011c02184e7009a059417880d707fe138c3f1848f06fe01b453186b308660fb420288f101f10136026843902fe2274382834303850136367814f02fe013418d8257098e1c74379863d0dcd011e02385a300be1c64263806f0d46199459684e880df2b443ae405f808e168c05040478e2a017c02184e7008e05fc026806f0e3214cc08585670bd6041c069812b0062169205fc00b01a601fc095406f809a11ac3dc404780de011c050c719098e11ac0bf8601009901be0bf835b009a227437a86e90ba21c1202fc7150d9e05fc550804c808f14cc3c2404380be010c0e382650196011c037837d03bd011e132805f00861bcc0ef806f02460284132805f008602fc379834103be01bc20784c702461cec3ac8323008e247a05fc06f04ca077c02f80430de6157409186e701431b3c1a0840f098e0c7c0238a8880df099402f804d0086131c03783210e8d01be02f804308722cb402f86f30086028426384ed0cfa1c2c324806f0dcd028602f80430846077c16e805f0de60d0405f89250d9e03c406a8b6b0392237449e80a0817f099402f804d0db2017c02184390de6077c1a080bf04b20b643738b2d0786249433b867d01e2186c3248a2700de02f4385832503b5032e02f804d0e8d02fe1a087030872139c07d8b811249011e34c86a314ba18140b88a5d008e05ca050c14d040e050a049c17f0e99017e05085f503be017c05080d901aa0cb405f84690196139c598870b165a01b416e834914da2dac0e4809306e6128424f868f003a075c0c140a183be028406e80cb017e1c2c16e84690f5a164c0bf86e70db2132c0cf40a1817e) (ReplayFast.packedGroup 6 0x27c50940b5801a005a013c139002e13640be835504a21c2c0a08139002e13640be835500ca1c64013802b17ce0bf417881f704021b742de85e903d9014602889828167018c4f7821480230e8400840ab87621c42054c3b30e21029e1d78710814b0eb438840a387561c4204fc3a90e21026e1d38710812f0e94388409187461c42047c3b50e21023623b8710804b009425b4089829a024435d4083816602dc022c145008901fe3c885950ee901c6066871880cf019c388406986f61c42026c4030a45011605186ba80830e145b683828077121c0a24035802e00d4020885b06b20d2c01d8017006a01045a983510696019435d84fb00fe04ec4dc4041806a0d441a58041002e019427d86bb00fe0a5a020c045006a05dc1a8834b06aa0bc403284df17e22bbc25083670081011600b803507fa05dc022835106b200a401b806908c61c44026808880d3005c022803700520ff438884fb0aae07f2022c03505f601c4034804480e3005c26f83fb07ba09e2034c4df006a05dc3e6840b08ce0d641a8801715de02941aa83fd084e0194038834b09f606bc54681fd011900d601a8119006a137c09683fa808b027c0b387cc806b005c01a83fd011e01940228069002e137c0be86a9012e0ff40bf808c80d300bc192832701d2030428180950d96252a022cc2d000e05fc04181a302aa005c01a82f909be05f435483e701520ff40478069005e0c9c0228ab5157e00b43fb40458ab20112034cc2d000e05fc00b84df02fa0ff4047806500d204d4425869d008101a60aa8017006a0be426f817d0d520f9c05483fd011e01a400b84df02fa1aa404b85e880d3244455f80691209020e0aa8017006a0be426f817d0d520f9c0548097185a05fc0478065013602ac35d80810bd200bc192832706da03a404a8a570105026e1fe85010702128425f84f908ba14fc0208325064e03a402280c112ed011604a80448083010435d408f806a0be400b8155009e0f9c354408d8dde1c4c1c9870680d301a451f83b5148501a61d580de808b295c4034035802e0ff45e48113022e019403b803505ca0b8c2c8817f077e1f3402281890159013e25e8af4808b15641268732806b005c1fe855900ca01dc5e48117008a0c2c35d8155006a05fc354824d07ce0dc403480a9046e023201acbc9022a044c022830b03a22bc408b804f002e0ff42ac806500ee1aec0aa86a907ce02a40488035082d01a61b88779011d0116022803d807a005a022c01707fa026c05380170d52046426f817d185a05fc0aa806507ce02a403484bb00f6062403b8045015901a626f817d185a055418684a109f21174034837506e602d45648795015b15643fb40a7802e026c0bf80a709f209341ba40a7802e026c053850307fa005c35484df02fa02ac616815500ca1aec1f384fb097601ec139807703a502ae00b84df02aa031a053c17f0159026e00b86a909be05f404b815507ce02a40538155002e137c0be86a907ce02a404d83fd02fe0c3403286bb016a115c25d84f900ee09442ac809103ca03f44cb4097802e05543be809708ae0f9c27c81d8814f17a405340a989ee111a053cb4b09f9026e616806505c9010603f870b0d9e1bcc38a81090482010203fc2d50e150196032806f890e005a032c01f002e02fc6148be700ca1134085853309be17dc3e6809b00fe01ba04dc7310052026a037c5590a6609446148c2705fa0bc40858123087205144858201046e295c4ad894912b2255c02dc41300b501962d1810b00ca042c614809f0f9a102c0378aef073630b428c8b230a321f3c0d78386814704a40518125025e2602051c8fd024e23ba04dc2df0295024e26b8220811b24740468a19076a286a046c3ab075a2872041c94b12ba04c44af4005800a020c00380aa810700144d688ad0f6e1e840d887a4805f00bc00b405b875e19bc215405193a210f44e44011802211fa026c1af1519011e24d8c56801b12fc536800c80871bac36986ed04920cf41b14041862a0d74444403385e22e4a012c11d08820022010c01f0ab1003600b801f00361c64012811f001a140c38880210e2900963e48b2900661882006c00d083a006c38c832f008207441a4804700f6026c046853100b6003400d87190aba121c24480248083003400d8719002e121c26984bf086a13f4061810f07fa15641ce8beb00821fe422585c704d601441b787328083006c38c8017086a00341fe8beb002a187c0a983470cae0b6c0f481f3055e00fe2ac80d0806303240828144804b00442b381bd0022156402089da801b00c40e8801700361c6426984bf090e13f421a84e1065e003400a801b0e32043c00781530bd2299c01f8024801b003c00684d3090e13f417585270bd216d416f403f821e0522018c01700361c6426984bf090e13f42f4832f02ca0d9c05e8435021e2fac18081c10bb212c4611826b058600fc08480310de6010c38a403f8dee1c240c887008037006c60d80168063187c0428aab0df6247c350866307fa1f6437c401b80361bf2010c37b1381007e1fe80168037005c00d802f0aba2f7405e801f00422d543a581910ea5008600d855d002e007c0618bdd017a00c42b384bf004202e401f8715030a10e42de8595019a2812010c021150a0b0c108870280631dfc0cb8790803f006c2ae8021002e2f7405e8a95010a))) (q (q (ReplayFast.packedGroup 6 0xac0db404f806e0e240d780a10186039a022c751007f031401f402d808a00b2005c3e30016001c206800304ed013638e801980321b3a025c0c1017e012c05f80c100ee01d4482404b80ce1aea014c029120215644e580a513b100a60148559120202a44ec402981c200a446d88b90a3e1502014c0e1108e0f8c026804b0052013c0698ac7157e29144bc8a4d082a1c52014cab500c600a403e404d81c21564519404b8c8e02f41f1841e809302f41f18420808b011449a809f12850116051808f1481010e5278a530afe2882016c93b148e029451e4015805a01d400a8559006b021c0708052802b0124021802d00ea2ad42fe80150a062f4c02280890a4a00d41b6832b17a217a416f82ad0b3d00d65e980450112156410181d118a61fda00acbd30112156400a8b7103d607e402580350f35012e592800717a60114044804b009a0212025c2a3054d0126016807502fe015c5e980890096010c016805700ea2f4c0448a730a4a2ad40238a690a0601241b6832b05bd015e2ac807500a209fc1f686810bd1010e35d802d0ab201d407088ff13a204bc0298bd312e100b602f801500ae00b425a8043010202da021c559013a026a016c05700ea02742ac804300ee008c02383e3001a029c0aa830505fe0ae4016405780ee008c04e855900ea051c60a80570085014e4e880ab137d00fe06480b9034d00b602981ab00e500ae0ac820a801b0034016806f00ae01ac2ac8042801b0094079806d001a00ac03f8a9b007d01fe0368559004a01b4037807e81e7007c039402d819201bc0168157172100b6037802d004a03cc1e48ac681e70f243e5404d81920132075c315152502ee20180ea809b02e40264085835604841c180830175005e0428016814f029c00b403b8076005a00ec01d002d026e04d80168083010400b40bb8176005a075cb6f002d024e049801681d3129c00b404f809e005a072cbed002d038e08f80168187030c00b40df88f6005a06ec3b9002d036e3d5801681b317ec00b40d78526005a06acbdd002d034e221801681a3306400b40cf97b2005a066caf7002d032e56580168193134c00b40c789e6005a062c481002d03062468016817f122c00b40bd89aa005a05cc4bd002d02ce24880168143179400b409189fa005a03ac4fb002d017e27c801680ab13dc00b404789ea005a019c34714b62df2014c679000e2d9a006c017090e044400680750806246c59c84bd06020f8c00a845902b2004c06d817b0141003600b84870222003416c82271836078c3f2828b029600a460a80470fa215641ce80550332171c15b837904a22c0c01982370121003600b84870222017c0a58555001a18c202fc017090e044416d8025028a05242438ac70ace17a402e80b3149500d6421808f107d006619185cf0d321a9c00c861100be0c8c30880170db200d42c8405f8e32201402f4019803215bc02fc05f0db100d61f783ed006900262de8071001102162f28808805f005c5ee80e30e2a007c00b8c1b0d762a540428bdd017a00bc046806901961aac31286d9002e02e460d86bb02a602fc07880f30e06304452c801502b61bca05fc01701722a540428175013230442eb83e10de615b434986e68173005c061871c816f0fa451d40b3928e02ac51c40a789f209da04dc4fb0085025e41f88390156021a00ec4d315360074256408791fe021c47e4091817202dc04b80a71431021e05388f88037006c38c407b80f623e447f809711f501fe02180370a0d01ee03d89bf0136272203dc0a5015226ea008c4110c121944338801080b71bf402cc6cf0e2a057c373405187ae010a025c36f04a1009e1938bcc804b005c1fe8023804a005c2ac802701c20b7409e81410272008c2b3804b17ba1bf4028874500fe1e44062897a80a3050409c82dd027a008c2b38bdd0a2e0b6c18e80510e6e1d0c39f856b02a20d142688c0304ae294402c869906d60db4475807a804712f434184030f02008a028c2dd05b604e40a0813d002a01442b3805b0ef603142ca897a80b704f40a08139002a014418d814f05ba145c16d82c3067e095c489875309a201642508bed06d60db403d81cd05de1a64553405989a614442d380590ba9014626984bd00b6055c20186e5085d012e565809307d612842564027804a005c09c8141004e179440087190ab2002407080c0804f050400b8559027a2fa425080bf0191009600b8139003e00945ac80270fa1009600f87ed004a005c09c8141027a005406a884312e22744025805b0eaa014406082bf0011016e25e8186809703543a984150826276c09989be8083033c5f64025803e0104025805b005a005c09c8141027a13543a88385097a02ec28284fd0e321f440128b3f0951016e016839480970084020801f0272050402182bf00121c6406080b3087e029c4be4043818e27244e88091137d010600f8559002e050409e8041019217a4091813d028210e400f8559002e010402d801502d602d409c8043169a16d416f826501c225c44e88983133e26fc0258413170e13e4023818712a2021c366405b8fd620e4421805b107d010e2318ac502920fb41f58a9b04a2083c02140c993ae271405389de808300b402040c7818e027c05389ba818f271c04b89bc8183274421f8982817f00b41c180bb897a046a05cca171436024450e40b7942a) (ReplayFast.packedGroup 5 0x37437980c30d9e0284077856d00021aec00186fd003e185430e860301c208fc2c04003800a030c36780dd0de6022c37383270646036c05080010d76001c2da881305ae096438c818b050e164c2cd80030e29001e05e8703000a037437980a101de036c2a2819d032a014c010899e800b1c2c00286bb000e019448f86990d4e001435d8007113a1c640bf800900161c1440286ea8017001c0bf8719123e1a9432486990d4e0c5c22a86f504820b2c34d4009800a1aec003817f062e227434381f7013203c438180f50de5001e00286bb016a1b3c36c80070c86298448f4007849203aa002c91f02ba1a92001c22508350006001800500f20044006800100aa031c00380270499001e00480cb01b6005c2b8854507ca1e5c17b8adc800b01d4006400385ba0034060800306de02cc070856700ba15645284003801a0b6c0008055018e001440085bf019a1e5c065850907ca000c56e400581b6003403a80b30ab2008c00880c100162bec002807b0bfa010a002c00b0a021414000800d018e015401e80c10166004416e82db0046001c1cf83e3001e001441d400b800200340638055018202cc00882dd05b6008c0038559002601ec056800b0325004e00680b31069001e2ac8a91033a066c2808007070e01ea008c00100360034008807517bd00460068075012a295c4aa400d8002003400d80250022024c068801701720c9c02d40118002006c026400d8022003405e801d05b62df452c8657029a052c62682f9006e02bc0868013007203b200ec01d002200042de87970126007c05c8380803b008400080db003a007c038802c803b004400e8145007a007c0018049158d007600e83ed0d01007600e813700c20044000801f010900760088001029a052c01b80af00c20b1c0904011801a00840008051003a0284023805f003e0f8c1f6809700c6004413b86810296020c22d80610066048200ec01f001a01e401080511242004601082db01c200044008071146a250c0558a46801b007c05e800100420034008809106de05340a58a3b0a0206e401a40118002008405c8271006900360108051001a02e42fe8028801b000400d809300990006010800d00de00ac16e82db0002241c008836f01ca033c250856700ba00740d44011800200ac16d806f0022157401880d501c6013c09b83b708c5004601582dd009a1bf405080d9019e0162000c011007600ac16d806f00a22a6c16e87330fee0dbc1b4818d01d201040588000802300ac03782dd024604dc05d856700a6276c01a88ff137e00444e84053803e0382015c06f029a00ac00f8ac7006900ae037814b021e00f406480b90806)) (q (ReplayFast.packedGroup 2 0xa2004c0090e32001400086bb0006174c0268715005e06d437e4009800600142e98009018a013438a8329005e0aac034856700ba035a004c0bd0006001400480df003100260028001002a0024014803f0e29002600a8069000a000435d808d00520114517400380061c72003c0bd0096037a001c0bd000a) (ReplayFast.packedGroup 0 0x1f000a000400185d300120134003801500ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16879 : (runProg 6 (evenMask 217) (s16879,get4 s16879 0) p16879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h60 h64 h72 h80 h84 h102 h103 h104 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u20 := (R (R (R (R (R Z4796 u8 8) u60 60) u72 72) u84 84) u124 124)
  have u38 := (R (R (R (R (R Z4873 u8 8) u60 60) u72 72) u102 102) u124 124)
  have u62 := (R (R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124) u126 126)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s16879 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6222,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1142,(R Z7556 u64 64),Z1142,Z1142⟩,(R u45 Z2084 45),Z3331⟩,⟨⟨(R u65 Z227 65),(R Z6446 u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1350,Z2269,Z3823⟩,⟨⟨Z539,(R (R (R Z6788 u16 16) u54 54) u80 80),Z539,Z539⟩,(R u93 Z1492 93),(R u113 Z2506 113),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z776,(R (R Z7300 u16 16) u80 80),Z776,Z776⟩,(R (R Z1759 u97 97) u102 102),(R u56 (R (R Z2863 u40 40) u54 54) 56),(R (R Z5714 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6282,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,(R (R Z7681 u54 54) u64 64),Z1182,Z1182⟩,Z2171,Z3458⟩,⟨⟨(R u103 Z342 103),Z6510,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1388,(R u109 Z2314 109),Z3877⟩,⟨⟨Z564,Z6823,Z564,Z564⟩,(R u62 (R u29 Z1509 29) 62),(R u113 Z2552 113),(R (R Z4934 u60 60) u124 124)⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z7419 u16 16) u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1818,(R (R Z2995 u124 124) u126 126),Z5978⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6324 u16 16) u80 80),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u56 Z1210 56),Z7785,(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2209,Z3614⟩,⟨⟨Z472,Z6560,Z472,Z472⟩,Z1412,(R u109 Z2362 109),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z611,Z6871,Z611,Z611⟩,(R u29 Z1567 29),(R u113 Z2604 113),Z5150⟩,⟨⟨(R u20 Z1004 20),(R (R (R Z7448 u16 16) u54 54) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1852,(R Z3050 u124 124),Z6018⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6378,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1293 93),Z2238,Z3672⟩,⟨⟨Z503,Z6666,Z503,Z503⟩,(R Z1462 u124 124),(R u109 (R u103 Z2422 103) 109),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R Z718 u80 80),(R (R Z7069 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2713 113),(R (R Z5529 u60 60) u124 124)⟩,⟨⟨(R Z1118 u54 54),(R (R (R Z7481 u16 16) u54 54) u80 80),(R Z1118 u54 54),(R Z1118 u54 54)⟩,(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),Z3261,Z6142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6238,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,Z7582,Z1146,Z1146⟩,(R u109 Z2121 109),Z3351⟩,⟨⟨(R u38 Z265 38),Z6458,(R u38 Z265 38),(R u38 Z265 38)⟩,Z1356,Z2277,Z3843⟩,⟨⟨Z544,Z6795,Z544,Z544⟩,(R u93 Z1496 93),(R u113 Z2512 113),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z926,(R Z7342 u64 64),Z926,Z926⟩,(R (R Z1763 u97 97) u102 102),(R u113 Z2928 113),(R (R Z5780 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6294 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1192,Z7735,Z1192,Z1192⟩,Z2179,Z3467⟩,⟨⟨(R u103 Z346 103),Z6524,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1394,(R u109 Z2318 109),Z3881⟩,⟨⟨Z574,Z6839,Z574,Z574⟩,(R u93 Z1529 93),(R u113 Z2556 113),(R (R Z4999 u60 60) u124 124)⟩,⟨⟨(R u20 Z992 20),(R (R Z7427 u16 16) u80 80),(R u20 Z992 20),(R u20 Z992 20)⟩,Z1826,Z3018,Z5986⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z6332 u16 16) u54 54) u80 80),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z7822 u64 64),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,Z2220,Z3619⟩,⟨⟨Z486,Z6576,Z486,Z486⟩,Z1416,(R u45 Z2385 45),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z615,Z6905,Z615,Z615⟩,(R u93 Z1581 93),(R u113 Z2615 113),(R (R Z5244 u60 60) u124 124)⟩,⟨⟨(R u20 Z1008 20),(R (R Z7455 u16 16) u80 80),(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u104 Z1857 104),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),Z6034⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6406,(R Z163 u8 8),(R Z163 u8 8)⟩,Z1311,Z2242,Z3710⟩,⟨⟨Z508,Z6690,Z508,Z508⟩,(R u29 Z1470 29),(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z722,(R (R (R Z7081 u16 16) u64 64) u80 80),Z722,Z722⟩,Z1637,(R (R Z2785 u102 102) u126 126),(R (R Z5585 u60 60) u124 124)⟩,⟨⟨Z1124,(R (R Z7486 u16 16) u80 80),Z1124,Z1124⟩,(R u104 (R u103 Z2008 103) 104),(R (R (R Z3312 u120 120) u124 124) u126 126),Z6172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6248,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,(R Z7622 u64 64),Z1155,Z1155⟩,Z2150,Z3382⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z6472,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,Z1360,Z2286,Z3855⟩,⟨⟨Z548,(R Z6805 u64 64),Z548,Z548⟩,(R u29 Z1501 29),(R u49 Z2524 49),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z7404 u16 16) u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,(R (R Z1788 u33 33) u39 39),Z2942,(R (R Z5851 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6302 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1198,(R Z7753 u64 64),Z1198,Z1198⟩,Z2185,Z3531⟩,⟨⟨(R u65 Z440 65),Z6542,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1402,(R u109 Z2322 109),Z3886⟩,⟨⟨Z581,Z6849,Z581,Z581⟩,Z1553,(R u49 Z2578 49),(R (R Z5039 u60 60) u124 124)⟩,⟨⟨(R u20 Z996 20),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u20 Z996 20),(R u20 Z996 20)⟩,Z1833,Z3042,Z5994⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z7841 u64 64),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,Z2225,Z3637⟩,⟨⟨Z492,Z6630,Z492,Z492⟩,(R u20 Z1424 20),(R u45 Z2398 45),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6940 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1591 93),(R (R Z2675 u120 120) u124 124),Z5292⟩,⟨⟨(R u93 Z1070 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u104 Z1862 104),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),Z6090⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6414,(R Z189 u72 72),(R Z189 u72 72)⟩,Z1335,Z2249,Z3729⟩,⟨⟨Z512,(R (R Z6779 u16 16) u80 80),Z512,Z512⟩,(R u93 Z1484 93),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R Z4820 u8 8) u72 72)⟩,⟨⟨(R Z747 u16 16),(R (R Z7196 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1653 u80 80),(R u103 Z2827 103),(R (R Z5640 u60 60) u124 124)⟩,⟨⟨Z1132,(R Z7496 u54 54),Z1132,Z1132⟩,(R u103 Z2015 103),(R (R (R Z3316 u120 120) u124 124) u126 126),Z6186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6266,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1175,Z7653,Z1175,Z1175⟩,(R Z2158 u46 46),Z3427⟩,⟨⟨Z300,Z6496,Z300,Z300⟩,Z1383,(R u45 Z2302 45),Z3873⟩,⟨⟨Z558,Z6815,Z558,Z558⟩,(R u29 Z1505 29),(R u49 Z2532 49),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨Z979,(R (R Z7411 u16 16) u80 80),Z979,Z979⟩,Z1800,Z2982,Z5966⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6310 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,(R Z7767 u64 64),Z1203,Z1203⟩,Z2189,Z3575⟩,⟨⟨(R u65 Z452 65),(R Z6552 u54 54),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1408,(R u109 Z2326 109),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z599,Z6863,Z599,Z599⟩,(R u29 Z1557 29),(R u49 Z2590 49),Z5089⟩,⟨⟨(R u20 Z1000 20),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1847,(R Z3046 u124 124),Z6008⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6358,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1281 93),Z2232,Z3644⟩,⟨⟨Z499,Z6642,Z499,Z499⟩,Z1442,(R u109 Z2412 109),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6975,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1595 93),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z5461 u60 60) u124 124)⟩,⟨⟨(R Z1091 u81 81),(R (R (R Z7474 u16 16) u54 54) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1871,Z3242,Z6114⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z6426,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,Z1345,Z2260,Z3762⟩,⟨⟨Z524,(R (R Z6783 u16 16) u80 80),Z524,Z524⟩,(R u93 Z1488 93),(R u104 Z2475 104),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R Z771 u80 80),(R Z7278 u54 54),(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1658 u80 80),(R u103 Z2832 103),(R (R Z5669 u60 60) u124 124)⟩,⟨⟨Z1136,Z7516,Z1136,Z1136⟩,(R u103 Z2022 103),Z3321,Z6206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6224,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1143,(R Z7558 u54 54),Z1143,Z1143⟩,(R u109 Z2110 109),Z3335⟩,⟨⟨Z244,Z6450,Z244,Z244⟩,Z1353,Z2270,Z3827⟩,⟨⟨Z541,(R (R Z6791 u16 16) u80 80),Z541,Z541⟩,(R u93 Z1493 93),(R u113 Z2507 113),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨Z883,(R (R Z7301 u16 16) u80 80),Z883,Z883⟩,(R (R Z1760 u97 97) u102 102),(R (R u56 (R (R Z2864 u40 40) u54 54) 56) u64 64),(R (R Z5735 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6284,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1183,(R Z7687 u64 64),Z1183,Z1183⟩,Z2175,Z3460⟩,⟨⟨Z343,Z6512,Z343,Z343⟩,Z1389,(R u109 Z2315 109),Z3878⟩,⟨⟨Z565,Z6826,Z565,Z565⟩,(R u62 (R u29 Z1510 29) 62),(R u113 Z2553 113),(R (R Z4963 u60 60) u124 124)⟩,⟨⟨(R Z988 u81 81),(R (R Z7421 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1820,(R Z2997 u126 126),Z5980⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6326 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1212 20),(R Z7786 u64 64),(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2217,Z3615⟩,⟨⟨Z475,Z6562,Z475,Z475⟩,Z1413,(R (R Z2381 u102 102) u126 126),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R Z612 u80 80),Z6872,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u29 Z1568 29),(R u113 Z2605 113),(R (R Z5175 u60 60) u124 124)⟩,⟨⟨(R u20 Z1005 20),(R (R Z7451 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1854,(R u109 (R u93 Z3147 93) 109),Z6020⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6386,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1304 u81 81),Z2239,Z3675⟩,⟨⟨Z504,Z6668,Z504,Z504⟩,(R (R Z1463 u84 84) u124 124),(R u109 (R u103 Z2423 103) 109),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R Z719 u80 80),(R (R Z7070 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R Z1630 u16 16) u64 64),(R (R (R Z2781 u102 102) u120 120) u126 126),Z5566⟩,⟨⟨(R Z1119 u54 54),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R u104 (R u103 Z2004 103) 104),Z3263,Z6146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6242,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1147,(R Z7587 u64 64),Z1147,Z1147⟩,(R u109 Z2122 109),Z3352⟩,⟨⟨(R u38 Z267 38),Z6466,(R u38 Z267 38),(R u38 Z267 38)⟩,Z1357,Z2279,Z3847⟩,⟨⟨Z545,Z6800,Z545,Z545⟩,(R u93 Z1497 93),(R u113 Z2515 113),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨Z927,(R (R Z7398 u16 16) u80 80),Z927,Z927⟩,Z1765,(R u113 Z2933 113),(R (R Z5840 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6296 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R Z7740 u64 64),Z1193,Z1193⟩,Z2180,Z3489⟩,⟨⟨(R Z347 u72 72),Z6528,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1395,(R u109 Z2319 109),Z3882⟩,⟨⟨Z575,Z6841,Z575,Z575⟩,(R u93 Z1531 93),(R u113 Z2557 113),(R (R Z5009 u60 60) u124 124)⟩,⟨⟨(R u20 Z993 20),(R (R Z7428 u16 16) u80 80),(R u20 Z993 20),(R u20 Z993 20)⟩,Z1827,(R Z3023 u60 60),Z5988⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6338 u16 16) u80 80),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1229,(R Z7831 u64 64),Z1229,Z1229⟩,Z2222,Z3620⟩,⟨⟨Z488,Z6578,Z488,Z488⟩,(R u20 Z1418 20),(R u45 Z2386 45),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R Z616 u80 80),(R Z6912 u54 54),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u93 Z1582 93),(R u113 Z2616 113),(R (R Z5255 u60 60) u124 124)⟩,⟨⟨(R u20 Z1009 20),(R (R (R Z7456 u16 16) u54 54) u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1859,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),Z6054⟩⟩,⟨⟨⟨Z176,Z6408,Z176,Z176⟩,Z1322,Z2243,Z3715⟩,⟨⟨Z509,Z6694,Z509,Z509⟩,(R u29 Z1473 29),(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z724,(R (R Z7173 u16 16) u80 80),Z724,Z724⟩,Z1639,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z5595 u60 60) u124 124)⟩,⟨⟨Z1125,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1125,Z1125⟩,(R u104 (R u103 Z2009 103) 104),(R (R Z3313 u124 124) u126 126),(R (R Z6174 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6252,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1158,Z7643,Z1158,Z1158⟩,Z2151,Z3385⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z6484,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,Z1370,(R Z2289 u124 124),Z3861⟩,⟨⟨Z551,Z6807,Z551,Z551⟩,(R u29 Z1502 29),(R u49 Z2525 49),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z7405 u16 16) u80 80),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R Z1789 u33 33),Z2946,Z5954⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6304 u16 16) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,(R Z7754 u54 54),Z1200,Z1200⟩,Z2186,Z3536⟩,⟨⟨(R u65 Z441 65),Z6544,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1404,(R u109 Z2323 109),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z585,Z6850,Z585,Z585⟩,(R u29 Z1554 29),(R u49 Z2579 49),(R (R Z5044 u60 60) u124 124)⟩,⟨⟨(R u20 Z997 20),(R (R Z7437 u16 16) u80 80),(R u20 Z997 20),(R u20 Z997 20)⟩,Z1834,Z3043,Z6002⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z7845 u54 54) u64 64),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,Z2229,Z3639⟩,⟨⟨Z496,Z6632,Z496,Z496⟩,Z1425,(R u109 Z2409 109),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6944 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1592 93),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z5295 u60 60) u124 124)⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z7469 u16 16) u54 54) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u104 Z1863 104),Z3211,Z6094⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z6416,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1336,Z2253,Z3733⟩,⟨⟨Z518,(R (R Z6780 u16 16) u80 80),Z518,Z518⟩,(R u93 Z1485 93),(R u104 Z2466 104),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z7197 u16 16) u54 54) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1655 u80 80),Z2828,(R (R Z5644 u60 60) u124 124)⟩,⟨⟨Z1133,Z7498,Z1133,Z1133⟩,(R u103 Z2016 103),Z3318,Z6190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6270,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1179,Z7654,Z1179,Z1179⟩,(R Z2159 u46 46),Z3452⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z6500,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z1384,(R u45 Z2306 45),Z3874⟩,⟨⟨Z559,(R Z6817 u64 64),Z559,Z559⟩,(R u29 Z1506 29),(R u113 Z2549 113),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z7412 u16 16) u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u103 Z1808 103),Z2992,(R (R Z5970 u16 16) u80 80)⟩⟩,⟨⟨⟨Z87,(R (R Z6314 u16 16) u80 80),Z87,Z87⟩,⟨(R u56 Z1205 56),Z7776,(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2197,Z3589⟩,⟨⟨Z455,Z6554,Z455,Z455⟩,Z1409,(R u109 Z2328 109),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨Z601,Z6867,Z601,Z601⟩,(R u29 Z1564 29),(R u49 Z2591 49),(R (R Z5099 u60 60) u124 124)⟩,⟨⟨(R u20 Z1001 20),(R (R Z7444 u16 16) u80 80),(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u104 Z1849 104),(R Z3047 u124 124),(R Z6012 u54 54)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6362,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1286 93),Z2235,Z3645⟩,⟨⟨Z500,(R Z6656 u54 54),Z500,Z500⟩,Z1445,(R u109 (R u103 Z2419 103) 109),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6976,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1606,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z5470 u60 60) u124 124)⟩,⟨⟨Z1095,(R (R Z7476 u16 16) u80 80),Z1095,Z1095⟩,(R u109 (R u103 Z1911 103) 109),Z3244,Z6122⟩⟩,⟨⟨⟨Z194,Z6428,Z194,Z194⟩,Z1347,(R Z2263 u60 60),Z3763⟩,⟨⟨Z531,(R (R Z6784 u16 16) u80 80),Z531,Z531⟩,(R u93 Z1489 93),(R u104 Z2478 104),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R Z772 u80 80),Z7280,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u38 Z1723 38),(R u103 Z2833 103),(R (R Z5690 u60 60) u124 124)⟩,⟨⟨Z1137,(R Z7521 u64 64),Z1137,Z1137⟩,(R u103 Z2029 103),Z3323,Z6210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6226,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1144,Z7564,Z1144,Z1144⟩,(R u109 Z2115 109),Z3337⟩,⟨⟨Z247,Z6452,Z247,Z247⟩,Z1354,Z2272,Z3829⟩,⟨⟨Z542,(R (R (R Z6792 u16 16) u64 64) u80 80),Z542,Z542⟩,(R u93 Z1494 93),(R u113 Z2508 113),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨(R u20 Z894 20),(R (R Z7305 u16 16) u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,(R (R Z1761 u97 97) u102 102),(R u49 Z2895 49),(R (R Z5751 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6286,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1187,(R Z7722 u64 64),Z1187,Z1187⟩,Z2176,Z3462⟩,⟨⟨(R u103 Z344 103),(R Z6516 u54 54),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1391,(R u109 Z2316 109),Z3879⟩,⟨⟨Z567,Z6833,Z567,Z567⟩,(R u93 Z1527 93),(R u113 Z2554 113),Z4981⟩,⟨⟨(R u20 Z990 20),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u20 Z990 20),(R u20 Z990 20)⟩,Z1821,(R (R Z2998 u124 124) u126 126),Z5982⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6328 u16 16) u80 80),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z7818 u54 54),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,Z2218,Z3617⟩,⟨⟨Z478,Z6564,Z478,Z478⟩,Z1414,Z2382,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R Z613 u80 80),(R Z6873 u64 64),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u29 Z1569 29),(R u113 Z2612 113),(R (R Z5191 u60 60) u124 124)⟩,⟨⟨(R u20 Z1006 20),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u104 Z1855 104),(R u109 (R u93 Z3150 93) 109),Z6022⟩⟩,⟨⟨⟨Z139,(R Z6398 u64 64),Z139,Z139⟩,Z1307,Z2240,Z3677⟩,⟨⟨Z506,(R Z6680 u54 54),Z506,Z506⟩,(R (R Z1464 u84 84) u124 124),(R u109 Z2424 109),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R Z720 u80 80),(R (R Z7078 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R Z1631 u16 16) u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z5569 u60 60) u124 124)⟩,⟨⟨(R Z1121 u54 54),(R (R Z7484 u16 16) u80 80),(R Z1121 u54 54),(R Z1121 u54 54)⟩,(R u104 (R u103 Z2006 103) 104),Z3300,Z6158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6244,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,(R Z7618 u54 54),Z1148,Z1148⟩,(R Z2133 u97 97),Z3355⟩,⟨⟨Z281,Z6468,Z281,Z281⟩,Z1358,Z2281,Z3848⟩,⟨⟨Z546,(R Z6801 u54 54),Z546,Z546⟩,(R u93 Z1499 93),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z7399 u16 16) u80 80),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R (R Z1786 u33 33) u39 39),(R u113 Z2934 113),Z5842⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6298 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1195,Z7748,Z1195,Z1195⟩,Z2183,Z3506⟩,⟨⟨(R u1 Z408 1),Z6534,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1396,(R u109 Z2320 109),Z3883⟩,⟨⟨Z579,Z6842,Z579,Z579⟩,(R u93 Z1532 93),(R u113 Z2558 113),Z5014⟩,⟨⟨(R u20 Z994 20),(R (R Z7430 u16 16) u80 80),(R u20 Z994 20),(R u20 Z994 20)⟩,Z1828,Z3037,Z5990⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6342 u16 16) u80 80),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z7834 u54 54),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,Z2223,Z3632⟩,⟨⟨Z489,Z6580,Z489,Z489⟩,Z1419,(R u45 Z2394 45),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R Z617 u80 80),(R (R Z6936 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u93 Z1583 93),(R u113 Z2617 113),(R (R Z5265 u60 60) u124 124)⟩,⟨⟨Z1042,(R (R Z7459 u16 16) u80 80),Z1042,Z1042⟩,Z1860,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6062⟩⟩,⟨⟨⟨Z182,Z6410,Z182,Z182⟩,Z1327,Z2244,Z3725⟩,⟨⟨Z510,(R (R Z6749 u16 16) u80 80),Z510,Z510⟩,(R u29 Z1477 29),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R Z745 u16 16),(R (R Z7191 u16 16) u80 80),(R Z745 u16 16),(R Z745 u16 16)⟩,Z1645,Z2787,(R (R Z5605 u60 60) u124 124)⟩,⟨⟨Z1127,Z7490,Z1127,Z1127⟩,(R u104 (R u103 Z2010 103) 104),(R (R Z3314 u120 120) u126 126),Z6178⟩⟩⟩,⟨⟨⟨⟨Z35,Z6254,Z35,Z35⟩,⟨Z1167,Z7645,Z1167,Z1167⟩,Z2152,Z3417⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z6488,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,Z1380,(R Z2291 u124 124),Z3866⟩,⟨⟨Z556,Z6812,Z556,Z556⟩,(R u29 Z1503 29),(R u49 Z2530 49),(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R u20 Z941 20),(R (R Z7409 u16 16) u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,(R (R Z1791 u33 33) u39 39),(R u62 Z2965 62),Z5958⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6306 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,Z7757,Z1201,Z1201⟩,Z2187,Z3566⟩,⟨⟨(R u65 Z446 65),Z6546,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1406,(R u109 Z2324 109),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z593,Z6854,Z593,Z593⟩,(R u29 Z1555 29),(R u49 Z2587 49),(R (R Z5055 u60 60) u124 124)⟩,⟨⟨(R u20 Z998 20),(R (R Z7438 u16 16) u80 80),(R u20 Z998 20),(R u20 Z998 20)⟩,Z1838,Z3044,Z6004⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6350,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1254,Z2230,Z3641⟩,⟨⟨Z497,(R Z6636 u54 54),Z497,Z497⟩,(R u20 Z1430 20),(R u109 (R u103 Z2410 103) 109),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1593 93),(R (R Z2677 u84 84) u120 120),(R (R Z5300 u60 60) u124 124)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7472 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1864,(R (R Z3234 u61 61) u64 64),Z6102⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6422,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1341,Z2255,Z3758⟩,⟨⟨Z519,(R (R Z6781 u16 16) u80 80),Z519,Z519⟩,(R u93 Z1486 93),(R u104 Z2469 104),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z750,(R (R Z7200 u16 16) u80 80),Z750,Z750⟩,(R Z1656 u80 80),(R u103 Z2830 103),(R (R Z5651 u60 60) u124 124)⟩,⟨⟨Z1134,(R Z7500 u64 64),Z1134,Z1134⟩,(R u103 Z2019 103),Z3319,Z6194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6276 u54 54),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1180,Z7667,Z1180,Z1180⟩,Z2166,Z3455⟩,⟨⟨Z340,Z6506,Z340,Z340⟩,Z1385,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3875⟩,⟨⟨Z560,Z6820,Z560,Z560⟩,(R u62 (R u29 Z1507 29) 62),(R u113 Z2550 113),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z7416 u16 16) u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R u103 Z1809 103),(R (R Z2993 u124 124) u126 126),(R (R Z5972 u16 16) u80 80)⟩⟩,⟨⟨⟨Z88,(R (R Z6316 u16 16) u80 80),Z88,Z88⟩,⟨(R u20 Z1206 20),Z7780,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2198,Z3596⟩,⟨⟨Z459,Z6556,Z459,Z459⟩,Z1410,(R u109 Z2356 109),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z605,(R Z6868 u64 64),Z605,Z605⟩,(R u29 Z1565 29),(R u113 Z2602 113),Z5117⟩,⟨⟨(R u20 Z1002 20),(R (R Z7446 u16 16) u80 80),(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u104 Z1850 104),(R Z3048 u124 124),Z6014⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6366,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1287 93),Z2236,Z3647⟩,⟨⟨Z501,Z6658,Z501,Z501⟩,Z1451,(R u109 Z2420 109),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z6987 u54 54),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R Z1627 u16 16),Z2681,(R (R Z5491 u60 60) u124 124)⟩,⟨⟨Z1101,(R (R Z7477 u16 16) u80 80),Z1101,Z1101⟩,(R u109 (R u103 Z1912 103) 109),Z3258,Z6126⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6434,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1348,(R Z2266 u60 60),Z3764⟩,⟨⟨Z536,(R (R Z6786 u16 16) u80 80),Z536,Z536⟩,(R u93 Z1490 93),(R Z2484 u80 80),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z7297 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z1736 u33 33),(R Z2835 u120 120),(R (R Z5695 u60 60) u124 124)⟩,⟨⟨Z1139,(R Z7552 u54 54),Z1139,Z1139⟩,(R u104 (R u103 Z2061 103) 104),Z3326,Z6212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6234 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1145,Z7575,Z1145,Z1145⟩,(R u109 Z2116 109),Z3339⟩,⟨⟨(R u38 Z256 38),Z6456,(R u38 Z256 38),(R u38 Z256 38)⟩,Z1355,Z2275,Z3830⟩,⟨⟨Z543,Z6793,Z543,Z543⟩,(R u93 Z1495 93),(R u113 Z2511 113),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨(R Z908 u17 17),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1762 u97 97),(R u113 Z2921 113),(R (R Z5771 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6288,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1191,Z7734,Z1191,Z1191⟩,Z2177,Z3465⟩,⟨⟨(R u103 Z345 103),Z6518,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1392,(R u109 Z2317 109),Z3880⟩,⟨⟨Z569,(R Z6838 u64 64),Z569,Z569⟩,(R u93 Z1528 93),(R u113 Z2555 113),(R (R Z4988 u60 60) u124 124)⟩,⟨⟨(R u20 Z991 20),(R (R Z7423 u16 16) u80 80),(R u20 Z991 20),(R u20 Z991 20)⟩,Z1822,Z2999,Z5984⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z6330 u16 16) u54 54) u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u56 Z1216 56),Z7821,(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2219,Z3618⟩,⟨⟨Z483,Z6574,Z483,Z483⟩,(R u20 Z1415 20),(R u45 Z2383 45),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R Z614 u80 80),(R Z6882 u64 64),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u93 Z1580 93),(R u113 Z2614 113),(R (R Z5219 u60 60) u124 124)⟩,⟨⟨(R u20 Z1007 20),(R (R Z7454 u16 16) u80 80),(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u104 Z1856 104),(R u109 (R u93 Z3151 93) 109),Z6024⟩⟩,⟨⟨⟨(R u20 Z161 20),Z6402,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1309,Z2241,Z3708⟩,⟨⟨Z507,(R (R Z6688 u54 54) u64 64),Z507,Z507⟩,(R u29 Z1468 29),Z2435,(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R Z721 u80 80),(R (R Z7080 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z1632 u16 16) u64 64),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z5574 u60 60) u124 124)⟩,⟨⟨Z1122,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1122,Z1122⟩,(R u104 (R u103 Z2007 103) 104),(R (R (R Z3311 u120 120) u124 124) u126 126),Z6170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1154,Z7620,Z1154,Z1154⟩,Z2136,Z3359⟩,⟨⟨Z290,Z6470,Z290,Z290⟩,Z1359,Z2283,Z3854⟩,⟨⟨Z547,Z6803,Z547,Z547⟩,Z1500,Z2522,(R (R Z4861 u8 8) u72 72)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z7400 u16 16) u80 80),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R (R Z1787 u33 33) u39 39),(R u113 Z2939 113),(R (R Z5844 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6300 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1196,(R Z7749 u54 54),Z1196,Z1196⟩,Z2184,Z3527⟩,⟨⟨(R u65 Z434 65),Z6536,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1401,(R u109 Z2321 109),Z3885⟩,⟨⟨Z580,(R Z6847 u64 64),Z580,Z580⟩,(R u93 Z1534 93),(R u49 Z2577 49),Z5036⟩,⟨⟨(R u20 Z995 20),(R (R Z7432 u16 16) u80 80),(R u20 Z995 20),(R u20 Z995 20)⟩,Z1832,Z3038,Z5992⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6344 u16 16) u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7836 u54 54) u64 64),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2224,Z3633⟩,⟨⟨Z491,(R Z6584 u54 54),Z491,Z491⟩,(R u20 Z1421 20),(R u45 Z2395 45),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6939 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1590 93),(R u56 (R u20 Z2647 20) 56),(R (R Z5274 u60 60) u124 124)⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u104 Z1861 104),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),Z6078⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z6412,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,Z1330,Z2246,Z3726⟩,⟨⟨Z511,(R (R Z6764 u16 16) u80 80),Z511,Z511⟩,(R (R u29 Z1483 29) u61 61),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨(R Z746 u16 16),(R (R Z7195 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1650,(R u56 Z2796 56),Z5610⟩,⟨⟨Z1128,Z7495,Z1128,Z1128⟩,(R u104 (R u103 Z2013 103) 104),(R (R Z3315 u120 120) u124 124),Z6182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6256,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1169,Z7646,Z1169,Z1169⟩,Z2156,Z3422⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z6494,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,Z1381,(R Z2294 u124 124),Z3868⟩,⟨⟨Z557,(R Z6813 u54 54),Z557,Z557⟩,(R u62 (R u29 Z1504 29) 62),(R u49 Z2531 49),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R Z962 u17 17),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,(R u103 Z1796 103),(R Z2970 u60 60),Z5962⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6308 u16 16) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1202 20),(R Z7758 u64 64),(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2188,Z3572⟩,⟨⟨(R u65 Z447 65),Z6548,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1407,(R u109 Z2325 109),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z594,(R Z6855 u64 64),Z594,Z594⟩,(R u29 Z1556 29),(R u49 Z2589 49),(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R u20 Z999 20),(R (R Z7442 u16 16) u80 80),(R u20 Z999 20),(R u20 Z999 20)⟩,(R u104 Z1845 104),Z3045,Z6006⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6354,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1255 29),Z2231,Z3642⟩,⟨⟨Z498,Z6638,Z498,Z498⟩,Z1440,(R u109 Z2411 109),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6972,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1594 93),(R (R Z2678 u84 84) u124 124),(R (R Z5440 u60 60) u124 124)⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1868,(R (R Z3235 u61 61) u64 64),Z6108⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z6424,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,Z1344,Z2257,Z3759⟩,⟨⟨Z522,(R (R Z6782 u16 16) u80 80),Z522,Z522⟩,(R u93 Z1487 93),(R u104 Z2472 104),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z767,(R (R (R Z7201 u16 16) u64 64) u80 80),Z767,Z767⟩,(R Z1657 u80 80),Z2831,(R (R Z5660 u60 60) u124 124)⟩,⟨⟨Z1135,Z7509,Z1135,Z1135⟩,(R u103 Z2021 103),Z3320,Z6196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6280,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1181,(R Z7672 u64 64),Z1181,Z1181⟩,Z2170,Z3456⟩,⟨⟨(R u103 Z341 103),Z6508,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1386,(R u109 Z2313 109),Z3876⟩,⟨⟨Z562,Z6822,Z562,Z562⟩,(R u29 Z1508 29),(R u113 Z2551 113),Z4911⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z7417 u16 16) u80 80),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R Z1815 u97 97),(R (R Z2994 u124 124) u126 126),Z5974⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6322 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u56 (R u20 Z1208 20) 56),(R Z7781 u64 64),(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,Z2199,Z3613⟩,⟨⟨Z471,Z6558,Z471,Z471⟩,Z1411,(R u109 Z2359 109),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z606,(R Z6869 u54 54),Z606,Z606⟩,(R u29 Z1566 29),(R u113 Z2603 113),(R (R Z5135 u60 60) u124 124)⟩,⟨⟨(R u20 Z1003 20),(R (R Z7447 u16 16) u80 80),(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u104 Z1851 104),(R Z3049 u124 124),Z6016⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6374,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1292 93),Z2237,Z3651⟩,⟨⟨Z502,Z6664,Z502,Z502⟩,(R (R Z1461 u84 84) u124 124),(R u109 Z2421 109),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R Z696 u46 46),(R Z7017 u54 54),(R Z696 u46 46),(R Z696 u46 46)⟩,(R Z1628 u64 64),(R u113 Z2708 113),(R (R Z5507 u60 60) u124 124)⟩,⟨⟨(R Z1117 u54 54),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z1117 u54 54),(R Z1117 u54 54)⟩,(R (R (R u38 Z1946 38) u40 40) u46 46),Z3260,Z6130⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6444,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1349,(R Z2268 u60 60),Z3765⟩,⟨⟨Z538,(R (R Z6787 u16 16) u80 80),Z538,Z538⟩,(R u93 Z1491 93),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨(R Z774 u80 80),(R (R Z7298 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1753,(R u56 Z2847 56),(R (R Z5706 u60 60) u124 124)⟩,⟨⟨Z1140,Z7554,Z1140,Z1140⟩,(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),Z3327,Z6218⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16879 ok16879)
