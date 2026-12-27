import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s38011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 1062946280089419812) (lf 57349)) (node (lf 8707655931444491223180) (lf 16643784771) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 7896107282434980642868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 138004682096728) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11208417415) (lf 3539313) (lf 7674737338654227218470) (lf 11208417415)) (node (lf 134702591025317) (lf 1144030862041055248) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 9298239987019668127816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818463007429755056) (lf 936823495189987336) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1220755) (lf 13087703092) (lf 8707800052675719594040) (lf 1220755)) (node (lf 1564851) (lf 14227767360) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1130533258238197772) (lf 2056415) (lf 2056415)) (node (lf 141303956300021) (lf 6125057700878335901710) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 99517413499013) (lf 1144009973803499566) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 918844280247222312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 1130511269750145062) (lf 15906709733) (lf 15906709733)) (node (lf 141304291885296) (lf 936845489449074708) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1204359) (lf 3293511) (lf 9002893903664964468772) (lf 1204359)) (node (lf 131403519221927) (lf 14362001424) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 1080963973643763766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 140754334613612) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13490004101) (lf 3391869) (lf 1153049059096592422) (lf 13490004101)) (node (lf 65425170161703) (lf 17046683688) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269653364932) (lf 9372081008709192351820) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936101522781798452) (lf 6051171644292049518604) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1252030384766599174) (lf 14362001475) (lf 9076734940747651481668) (lf 1252030384766599174)) (node (lf 1548461) (lf 131955086458956) (lf 1548461) (lf 1548461)) (node (lf 1810637) (lf 1130534357884059662) (lf 1810637) (lf 1810637)) (node (lf 2056315) (lf 8560036925811680657422) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120685952352403462) (lf 107214598307894) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1135023662652096552) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 138004548419692) (lf 7449927719) (lf 7449927719)) (node (lf 3260681) (lf 7231862349700968775702) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3342681) (lf 9076734923155465437220) (lf 2483200005)) (node (lf 131953275027628) (lf 918828887084204048) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510223437) (lf 954875276826345536) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946281) (lf 6789140484234552836104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11610988683) (lf 10939072528) (lf 140750643134532) (lf 11610988683)) (node (lf 135801968320663) (lf 11677466670) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 138005084799003) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461525) (lf 1098975075497836556) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237129) (lf 17046683715) (lf 1153055658313941062) (lf 1237129)) (node (lf 1441187619047702584) (lf 2031712) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 1130537656821645332) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224522429) (lf 1153022669206519822) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10920940896786378440740) (lf 1080973874818842696) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874249) (lf 94564442964012) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355549880548) (lf 140754334187576) (lf 136355549880548) (lf 136355549880548)) (node (lf 3195173) (lf 1153012774138593302) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 1044931881714122790) (lf 1543577607)) (node (lf 64324987412517) (lf 138546787123216) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843385361) (lf 1144052852273938496) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507191877809) (lf 7231952413996934955016) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 44531361898509) (lf 131952334995472) (lf 134152230699096) (lf 44531361898509)) (node (lf 16711622839) (lf 131953475846196) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332425) (lf 1130533257969762312) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086116386390070) (lf 6051198666989325418510) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 352291) (lf 131948911853603) (lf 9076870070726705397868) (lf 352291)) (node (lf 46734412128261) (lf 819754091852234792) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 140754333909014) (lf 1925315) (lf 1925315)) (node (lf 141304358953151) (lf 6051207677487115059220) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11068532857727317475340) (lf 116554675683395) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044945627757707400) (lf 954858784957300782) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 1130534361642156102) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408175) (lf 1153035863883120662) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 7231952429390097743908) (lf 155655)) (node (lf 1433647) (lf 139651063988320) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 9371846808334429126708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 17180876888) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1122313) (lf 3309941) (lf 8781541983078813581350) (lf 1122313)) (node (lf 134702322458773) (lf 136355548889104) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 954875277631717452) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 1153035862943596552) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220741) (lf 1335360) (lf 9076861034940148318264) (lf 1220741)) (node (lf 2056371) (lf 2031680) (lf 2056371) (lf 2056371)) (node (lf 1126021967398977738) (lf 140754333827084) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141303956299961) (lf 7305649321597894688782) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1026919682631049378) (lf 900818892459933748) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5839069255) (lf 1080973869248479272) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 1130531060959739942) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 1153022669609173012) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3457357) (lf 891802892078989348) (lf 1335435)) (node (lf 96218744414351) (lf 16912449552) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 9371846809433940754486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 1130538762775740532) (lf 8523735087) (lf 8523735087))) (node (node (lf 2885787659) (lf 3506557) (lf 891813893100847160) (lf 2885787659)) (node (lf 101717107957927) (lf 11543248940) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 1144050659022061652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028083) (lf 6051207673089068548108) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10256777044238822162438) (lf 786499) (lf 1153049061109858372) (lf 10256777044238822162438)) (node (lf 4362592311) (lf 117661971955796) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 1130485979774369812) (lf 794719) (lf 794719)) (node (lf 2089211) (lf 936845489046421518) (lf 2089211) (lf 2089211))) (node (node (lf 100066766635142) (lf 117660831105088) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535120453641) (lf 131948912312360) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 17181925552) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 8560027923010472411158) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 8707908128071660404772) (lf 10000343173)) (node (lf 1466419) (lf 95663954444304) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 1135019264605519936) (lf 5436416017) (lf 5436416017)) (node (lf 1657386792662171752) (lf 792724803009429512) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758734477) (lf 98966985670672) (lf 1062958375522631750) (lf 13758734477)) (node (lf 9076626847213796245654) (lf 117659421818926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 1130485978969063432) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298276040563618513108) (lf 828739303156154380) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1515669) (lf 100066497314856) (lf 140751447720016) (lf 1515669)) (node (lf 1597507) (lf 138554572243056) (lf 1597507) (lf 1597507)) (node (lf 827459) (lf 1130494776001740822) (lf 827459) (lf 827459)) (node (lf 9445872513899808129212) (lf 7674737325460087685134) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7181033515) (lf 954875276826345539) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 7822338316140471222316) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 107760394633284) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 936845489583292438) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 7231952430489609371686) (lf 2617368583)) (node (lf 64324987297813) (lf 136352864206864) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027423944) (lf 1117004871196311624) (lf 14027423944) (lf 14027423944)) (node (lf 141303419347153) (lf 9002839845076273135624) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1225023080250834952) (lf 16643547152) (lf 1099008063262589036) (lf 1225023080250834952)) (node (lf 499755) (lf 12214337590) (lf 499755) (lf 499755)) (node (lf 778333) (lf 140754333794312) (lf 778333) (lf 778333)) (node (lf 136905775538359) (lf 1153002877996924942) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1400995) (lf 16643547176) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 1080962874132037672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1089999767986520226) (lf 1130511269615927332) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 140204310388927) (lf 792723704303091732) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 97318390292621) (lf 136353669611587) (lf 97318390292621) (lf 97318390292621)) (node (lf 630859) (lf 1144009971320225838) (lf 630859) (lf 630859)) (node (lf 110016824881924623630630956) (lf 138002668650576) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3424565) (lf 6789149506826970382372) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 8560118002699601379364) (lf 548883)) (node (lf 11142328850567594852390) (lf 11543085072) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510062301381) (lf 9298113875234985246772) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007368016167084) (lf 1130537662458789992) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 40134926016521) (lf 3252619) (lf 936839987864404006) (lf 40134926016521)) (node (lf 9002839869819446395028) (lf 11677319208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 9371900864724097204300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 1098953083654438920) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408773) (lf 13423370312) (lf 7674737355146901635140) (lf 14295408773)) (node (lf 4362575917) (lf 116561655005256) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 138000521609230) (lf 8389402717) (lf 8389402717)) (node (lf 136905641238713) (lf 8781388847497343172622) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368103) (lf 98966986031156) (lf 1368103) (lf 1368103)) (node (lf 117661167575234) (lf 954875276826345512) (lf 117661167575234) (lf 117661167575234)) (node (lf 16443547813) (lf 1130538757541249062) (lf 16443547813) (lf 16443547813)) (node (lf 3260675) (lf 8560226080294565445652) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3457359) (lf 9002902910864219226148) (lf 1089541)) (node (lf 8781505959783715651750) (lf 100059182333968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449747471) (lf 136351656443958) (lf 7449747471) (lf 7449747471)) (node (lf 140203907735727) (lf 6051171642093026263048) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11476787339) (lf 3408255) (lf 1062950678941237304) (lf 11476787339)) (node (lf 101717107859607) (lf 117659287601196) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 1135043459901522006) (lf 52232775721031) (lf 52232775721031)) (node (lf 139104664576181) (lf 7305649320498383061004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429642887) (lf 16107724912) (lf 1153055658179723332) (lf 14429642887)) (node (lf 8523341879) (lf 138552693194836) (lf 8523341879) (lf 8523341879)) (node (lf 1040479) (lf 1130504671472320532) (lf 1040479) (lf 1040479)) (node (lf 68727329366077) (lf 140749300678670) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727112241189) (lf 138549404860480) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852101) (lf 1135039055815114792) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807456308923179341512744) (lf 138001058037816) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178773) (lf 7305658333195195957270) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 9076861023945032040484) (lf 11074117765)) (node (lf 16308936883) (lf 1135006070465789968) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 117654187327552) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 828759097586679816) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154255887) (lf 112155286855696) (lf 114361021169744) (lf 3154255887)) (node (lf 35737953558581) (lf 138550143057966) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 1130504670667014152) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298262528114529304756) (lf 1153030365653811212) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1220749) (lf 109955995164712) (lf 9076861048134287851600) (lf 1220749)) (node (lf 680003) (lf 139654889193596) (lf 680003) (lf 680003)) (node (lf 942187) (lf 1130512368188047382) (lf 942187) (lf 942187)) (node (lf 69826975227967) (lf 1153030365788028942) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11745452171) (lf 112163273048140) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 8855392013067104190508) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 1130534361507938372) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 1071953478404653078) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3162479) (lf 1153022670817132582) (lf 4765048839)) (node (lf 101716973740197) (lf 112156629106704) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 9298113886230101524552) (lf 1728595) (lf 1728595)) (node (lf 141303419314353) (lf 882780299661443080) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013707411) (lf 1597480) (lf 140753864360052) (lf 12013707411)) (node (lf 516123) (lf 117659958689846) (lf 516123) (lf 516123)) (node (lf 614427) (lf 1130494775330652172) (lf 614427) (lf 614427)) (node (lf 140204310421719) (lf 7231799294908138962958) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 24741763391493) (lf 810742501865848876) (lf 24741763391493) (lf 24741763391493)) (node (lf 112713432342661) (lf 1080963973643681832) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1130531060825522212) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099197104318) (lf 7674584206371291693076) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 130304007577765) (lf 1144030866671910996) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053954476615417994) (lf 8855256909476329340980) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873101) (lf 1130534362313244752) (lf 132507057873101) (lf 132507057873101)) (node (lf 3178809) (lf 747687704002871332) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 7674728330355460833316) (lf 1204357)) (node (lf 97318524510351) (lf 524304) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301325) (lf 9298122882434240004148) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298240007367613317292) (lf 1130537662727225452) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9740205152082650513412) (lf 3449251) (lf 9002947947960004640806) (lf 9740205152082650513412)) (node (lf 31339772698647) (lf 786472) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 1117024662674341964) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329415221) (lf 9076861008551869251592) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14295670933) (lf 14228414548) (lf 936856480538820676) (lf 14295670933)) (node (lf 8389107757) (lf 139651399532616) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1130517865209397262) (lf 14832804045) (lf 14832804045)) (node (lf 1153058410315284664) (lf 7231871352502177021966) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88858040197222780681601030) (lf 100066497396790) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117661100425350) (lf 963886874261880872) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047274567) (lf 138001998282822) (lf 7047274567) (lf 7047274567)) (node (lf 3482023) (lf 9076861015148939018260) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 8560226089090658467876) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 116553870016528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322848423588385046542) (lf 1080973869248479296) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 131957436268718) (lf 7674512142180183867400) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 42334217707533) (lf 117660831105059) (lf 140749837828152) (lf 42334217707533)) (node (lf 135801968418983) (lf 138550008840236) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 137997836312584) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028021) (lf 828759097855115276) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870385950048390) (lf 16912769148) (lf 1071965570348023878) (lf 963870385950048390)) (node (lf 17114325167) (lf 16644751446) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 137998642118676) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050138345532) (lf 828740402667782158) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 31338833158153) (lf 954873077803057187) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166948361) (lf 7527082324569524437036) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803301) (lf 1130537659237564472) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162391) (lf 8707610882799672016918) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 882802295128490022) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 109955995140112) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 138546787385408) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074449) (lf 1044931879700856840) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 95667109314694) (lf 117660831105040) (lf 1098992670099800144) (lf 95667109314694)) (node (lf 1405154423445291048) (lf 112162266251316) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9076798001593970114710) (lf 74772696489992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260727) (lf 1153035863212032012) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12684796045) (lf 116561319460904) (lf 140753326932056) (lf 12684796045)) (node (lf 1728707) (lf 94564442800168) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 1130533258909286422) (lf 1990885) (lf 1990885)) (node (lf 14093884496544365527102) (lf 140747018534926) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 59926403964965) (lf 1135019269370642508) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 1144008871808598060) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 1130517868967493702) (lf 1941613) (lf 1941613)) (node (lf 3457325) (lf 1153029266813255702) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 8707745999584586399782) (lf 13355786375)) (node (lf 134702322573461) (lf 1144026463994478608) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 9371909869724328706120) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014896) (lf 891787498916200456) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220629) (lf 11677491246) (lf 1153029269094957112) (lf 1220629)) (node (lf 1564861) (lf 138550679928886) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1130512367516958732) (lf 1810635) (lf 1810635)) (node (lf 1144050661371822294) (lf 8559964868217642598414) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 88255274414894044227608610) (lf 1135001675037114412) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377247941) (lf 116553870213160) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 1130538757407031332) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969585) (lf 7305658332095684329492) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 103915460010125) (lf 1144031966183538774) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 136351521964084) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 140751447654427) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359035) (lf 891809494249029668) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 1098975077108449316) (lf 155653)) (node (lf 8707709976289488486540) (lf 138551552344160) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 8855337974269622157364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 138005084799064) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13355901063) (lf 3195253) (lf 891803991590617126) (lf 13355901063)) (node (lf 134702591025301) (lf 131948912312336) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1135043458961997896) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 8560226073697495678984) (lf 1990771) (lf 1990771))) (node (node (lf 12147925139) (lf 12215148598) (lf 1153035866164822072) (lf 12147925139)) (node (lf 1564843) (lf 14362001472) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1130534357749841932) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 792723703900438542) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125906229502117) (lf 1144021519413788718) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 954873077803057192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1130512369261789222) (lf 16443580645) (lf 16443580645)) (node (lf 141304291852528) (lf 1044931880506163220) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 1335431) (lf 3342663) (lf 9076680879959936892964) (lf 1335431)) (node (lf 105015240155279) (lf 786448) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 1135007169977516086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 1130537662861443182) (lf 7584210991) (lf 7584210991))) (node (node (lf 109960357789828) (lf 3416479) (lf 9076861025044543668262) (lf 109960357789828)) (node (lf 65424633159703) (lf 95669054717996) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 1117010369559838804) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936101522781667380) (lf 792711609138135052) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1252047976952643590) (lf 14362894422) (lf 1153035866970128452) (lf 1252047976952643590)) (node (lf 16980091053) (lf 16644669516) (lf 16980091053) (lf 16980091053)) (node (lf 2072797) (lf 1130537656418992142) (lf 2072797) (lf 2072797)) (node (lf 1024123) (lf 1153012773601722382) (lf 1024123) (lf 1024123))) (node (node (lf 100617059360903) (lf 1144021519950659638) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 1144030862041055272) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 138004682637422) (lf 7986798663) (lf 7986798663)) (node (lf 3293449) (lf 7305649325995941199894) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 1153035864822644772) (lf 4630683653)) (node (lf 131953275027628) (lf 94564442800144) (lf 131953275027628) (lf 131953275027628)) (node (lf 7583965261) (lf 112156629106752) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946257) (lf 7674584199774221926408) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13758472331) (lf 13086556176) (lf 936857585956028486) (lf 13758472331)) (node (lf 7010591510958326464662) (lf 109962840309806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1130480481410842632) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 140749300662284) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1515671) (lf 17047249022) (lf 1044949469739286608) (lf 1515671)) (node (lf 175926223028284) (lf 16912449632) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401323098192) (lf 1130538756333289492) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445872513900345131228) (lf 7305793436785970806798) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1400875) (lf 1135017065582231619) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 7527172396562072010796) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957033566408) (lf 1130512371275055172) (lf 131957033566408) (lf 131957033566408)) (node (lf 3260709) (lf 828759098526203926) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 1062946280223637542) (lf 2617319431)) (node (lf 31339638464533) (lf 918844280247222288) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192721) (lf 7822338331533634011208) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347177) (lf 7674674271766769500168) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44531361898505) (lf 131948912074768) (lf 17181311064) (lf 44531361898505)) (node (lf 16711622837) (lf 16644472884) (lf 16711622837) (lf 16711622837)) (node (lf 1549287205854937160) (lf 1130534357481406472) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 13798700558169410289718) (lf 6124985643284297842702) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 417827) (lf 131948912074792) (lf 9076897092324469669996) (lf 417827)) (node (lf 97926681115943860034904130) (lf 900818886352863272) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 1130494776941264932) (lf 1925283) (lf 1925283)) (node (lf 141304358887647) (lf 6124994653782087483412) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11068532865973856059404) (lf 116561319559252) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747592) (lf 1080959575597514798) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722466349) (lf 1130537660177088582) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457327) (lf 140747555405846) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286727) (lf 3522881) (lf 7305739405685070168100) (lf 286727)) (node (lf 61026049810471) (lf 1144046255204073539) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082885) (lf 7822338320538517733428) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 17181925464) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 22541129293831) (lf 3342709) (lf 9002902911963730853926) (lf 22541129293831)) (node (lf 6936804533563976614036) (lf 1135039055815114768) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 8855392030659290234956) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 1044909887320686600) (lf 16443662515) (lf 16443662515))) (node (node (lf 1482901) (lf 548928) (lf 1153051259327840312) (lf 1482901)) (node (lf 2056363) (lf 16912449600) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1130485979371716622) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 7674584203072756809742) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1026915284114751620) (lf 954862087988478004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912811079) (lf 136352864206888) (lf 6912811079) (lf 6912811079)) (node (lf 15906676933) (lf 1130533259983028262) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 7674728321559367811092) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3490125) (lf 8560181053094384680996) (lf 1597579)) (node (lf 105015105872015) (lf 17046683664) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 918834385984782390) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110621361578709332567834670) (lf 140754334679156) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9597722763) (lf 3539325) (lf 936849889374634040) (lf 9597722763)) (node (lf 135802102669491) (lf 109962706092076) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653250196) (lf 1080981565830070358) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641320661) (lf 6125057699778824273932) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 1597536) (lf 9076861041537218084932) (lf 12282159251)) (node (lf 4362592303) (lf 14227865684) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 1130493676355878932) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 96766553423886) (lf 2056435) (lf 2056435))) (node (node (lf 819750800901554310) (lf 6442999872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745223) (lf 16643784744) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129453998121) (lf 1130511270958104632) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293453) (lf 9076536757075279380502) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 9003056033251550101540) (lf 11074084997)) (node (lf 3691421747) (lf 819754091852234768) (lf 3691421747) (lf 3691421747)) (node (lf 7584096337) (lf 1080980466318344256) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792662171728) (lf 6789149491433807593480) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 918828891447050372) (lf 107214463729680) (lf 1071965574777389126) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 11677728814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068439) (lf 1130493675550572552) (lf 135804653068439) (lf 135804653068439)) (node (lf 9298276040563618513076) (lf 9002839847275296391180) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416360585) (lf 100060054863912) (lf 9003056057440805912656) (lf 12416360585)) (node (lf 565315) (lf 139654083887216) (lf 565315) (lf 565315)) (node (lf 827427) (lf 138000521674774) (lf 827427) (lf 827427)) (node (lf 9335178535360133824700) (lf 891790797451083790) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745468587) (lf 963882483530252364) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 918828888426643500) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 138001863344196) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 96767090294806) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3195245) (lf 7305739406784581795878) (lf 4764852231)) (node (lf 93089501971846011145191444) (lf 1135017065582231568) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16107839692) (lf 7896161336625625464904) (lf 16107839692) (lf 16107839692)) (node (lf 141303419347121) (lf 1153022668803866632) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1204243) (lf 138549404860432) (lf 1108015262517346412) (lf 1204243)) (node (lf 499739) (lf 109963377180726) (lf 499739) (lf 499739)) (node (lf 761931) (lf 1130481581190922252) (lf 761931) (lf 761931)) (node (lf 140204444672215) (lf 6051207674188580175886) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1466531) (lf 16644595752) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 900819985864507432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 6789140490831622602772) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 95119232770189) (lf 136353670520916) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 7379517383576880857140) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 1130531063778312272) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359031) (lf 7231871364596804927524) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 9076626836764408348708) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 11677319184) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323589) (lf 963869282746941492) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 1130538761970434152) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9740061023700435124228) (lf 3277175) (lf 8560226090190170095654) (lf 9740061023700435124228)) (node (lf 9002857884217955877012) (lf 12214255656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 1080976068271931468) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 1107960283043397640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295670933) (lf 13691543628) (lf 891820484265033796) (lf 14295670933)) (node (lf 8389140541) (lf 13422559304) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 1130504671069667342) (lf 6241820749) (lf 6241820749)) (node (lf 141303956185273) (lf 1153011674090078222) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 30239724216359) (lf 107214464090164) (lf 30239724216359) (lf 30239724216359)) (node (lf 963880284776317062) (lf 112156629106728) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 140754334040102) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 9002947938064399990804) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3539279) (lf 9076689887159191650340) (lf 872488965)) (node (lf 8781442908838841073806) (lf 4295294992) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7449698375) (lf 1135007169977778230) (lf 7449698375) (lf 7449698375)) (node (lf 140203773485231) (lf 792711608869699592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624270987) (lf 3473791) (lf 1071957878195994680) (lf 13624270987)) (node (lf 135802102669479) (lf 11543511084) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 136355548889184) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706483601589) (lf 7674584201973245181964) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14429905047) (lf 2031779) (lf 936857580050448454) (lf 14429905047)) (node (lf 8523341871) (lf 139652204838996) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 1130511268542185492) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675347548) (lf 7231952417295469838350) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31338833174537) (lf 139651063988288) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 138555109113896) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 1130531062167699512) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195157) (lf 7674593214670058078230) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 1153051257985663012) (lf 13221601413)) (node (lf 12282388627) (lf 1144013269854748688) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 1080981565829988416) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 882802293115224072) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3154239499) (lf 112163272884240) (lf 1044949474571255888) (lf 3154239499)) (node (lf 31339772813353) (lf 139649654702126) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951382) (lf 1130511267736879112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040562678857908) (lf 936825694213242892) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1548437) (lf 109964249595944) (lf 1153051260938453072) (lf 1548437)) (node (lf 1614019) (lf 810742494416699432) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 1130517865746268182) (lf 942147) (lf 942147)) (node (lf 14093884496544902529118) (lf 936826793724870670) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15772016811) (lf 1080976071694614604) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 1080958476085887020) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 1130537660042870852) (lf 16040943819) (lf 16040943819)) (node (lf 3457321) (lf 1098975076168925206) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597689991) (lf 3211631) (lf 7305793449980110340134) (lf 9597689991)) (node (lf 134702591025331) (lf 1080976068271767568) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167571) (lf 9371900862525073948744) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 8560172030501967134728) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161191059) (lf 11543273516) (lf 140753998577782) (lf 14161191059)) (node (lf 1007679) (lf 12214599734) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 138000521592844) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421687) (lf 7305586271203111387150) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29139809902597) (lf 94568939257900) (lf 29139809902597) (lf 29139809902597)) (node (lf 125908377215173) (lf 136351656099880) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 1130533259848810532) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 8560027921910960783380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 103915728511117) (lf 117660831187030) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 9297978767246163886132) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 1098992666072973339) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211577) (lf 8560036937906308562980) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 882795692824231972) (lf 1335429)) (node (lf 131403519221931) (lf 13422362640) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306960629957) (lf 136351522226228) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1108015258624950299) (lf 1957999) (lf 1957999))) (node (node (lf 9740205152083120300038) (lf 3187075) (lf 9076734924254977064998) (lf 9740205152083120300038)) (node (lf 65424767508519) (lf 16107044904) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 9298239989218691383372) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329300533) (lf 1153051256106614792) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117110136283269) (lf 14227767363) (lf 8560226106682844512324) (lf 117110136283269)) (node (lf 12685058221) (lf 116561923440716) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 78071231373326) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933496) (lf 7305658328797149446158) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811120685952419553314) (lf 900819991971561526) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1646665) (lf 116554675683368) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 138002669371472) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 6125057705276382412822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 8707800041680603316260) (lf 1409392645)) (node (lf 132503030849709) (lf 131948911853584) (lf 132503030849709) (lf 132503030849709)) (node (lf 12322920481182422974478) (lf 136352864206912) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139654084812974) (lf 1153003977105915912) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 9887652990688889487364) (lf 1335312) (lf 891820490170613828) (lf 9887652990688889487364)) (node (lf 105015642742935) (lf 139649520484396) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 137998775836694) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641205973) (lf 882802293383659532) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237141) (lf 16912449603) (lf 140750776631366) (lf 1237141)) (node (lf 139650796011694) (lf 138552827412566) (lf 139650796011694) (lf 139650796011694)) (node (lf 12986944728738600517712) (lf 1130531059751780372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 114852565098911132447113276) (lf 8560117990604973473806) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57728185999397) (lf 954873085252239432) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 810742497369554988) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 1130538758749208632) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277079) (lf 8781397859094644441110) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 891809494383247398) (lf 7231862348606289805445)) (node (lf 1482805) (lf 112155286831120) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 136355548889152) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 1062946278210371592) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11678113930) (lf 10939531280) (lf 140751448440912) (lf 11678113930)) (node (lf 1405158271937331240) (lf 116560312827956) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 53332287348821) (lf 74775045799944) (lf 53332287348821) (lf 53332287348821)) (node (lf 65428660084791) (lf 140746884317196) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 120958896734348) (lf 117653515862051) (lf 140753461166168) (lf 120958896734348)) (node (lf 1613893) (lf 136350984929320) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1130534358420930582) (lf 1876163) (lf 1876163)) (node (lf 115457101795695841518534718) (lf 9076861011850404134926) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 59926403915789) (lf 1144026463994478659) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 819750796135940142) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727060930667) (lf 138001997561926) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506477) (lf 7674737329858134196246) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134610055) (lf 3408241) (lf 8781532975879558823974) (lf 10134610055)) (node (lf 103916265447589) (lf 116554675683344) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 1080973869248675912) (lf 16309215443) (lf 16309215443)) (node (lf 8892402629997261095088) (lf 8560181037701221892104) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1243022085866012676) (lf 13087653934) (lf 9002902921859335503928) (lf 1243022085866012676)) (node (lf 1548467) (lf 139650191573046) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1130517865075179532) (lf 2056413) (lf 2056413)) (node (lf 1144050661371822262) (lf 8781325797102559870990) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 88255274378863047984037892) (lf 1144008874291871788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 6442975272) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 140754334023716) (lf 7852564549) (lf 7852564549)) (node (lf 141304224751857) (lf 7674593213570546450452) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 130303739076749) (lf 131952334995552) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1135006070465888308) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 140754334384208) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391803) (lf 936845490522816548) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 1107982276363206692) (lf 286725)) (node (lf 8707709974640019669132) (lf 139648916504672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 1117002670830846004) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057627309) (lf 138005219033176) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13356032135) (lf 3228021) (lf 8560181054193896308774) (lf 13356032135)) (node (lf 103915996881045) (lf 138546787385360) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158341) (lf 1144050658216755272) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 9002947931467330224136) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295408787) (lf 12214362166) (lf 140749837107256) (lf 14295408787)) (node (lf 2056383) (lf 786496) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 1130537656284774412) (lf 2056403) (lf 2056403)) (node (lf 136905775554745) (lf 6789140487533087719438) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125905692565637) (lf 819754099167117364) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 963880277192015912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1130517866820010022) (lf 15638241477) (lf 15638241477)) (node (lf 141304157634800) (lf 7305739396888977145876) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 1597575) (lf 3457353) (lf 1153029267752779812) (lf 1597575)) (node (lf 131404458762415) (lf 16107044880) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707800064226900869260) (lf 7896107283534492270646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 1130538762373087342) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1138699) (lf 3441021) (lf 1153051258119880742) (lf 1138699)) (node (lf 93696104730989123407855654) (lf 98967589650476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364884) (lf 1080980466318442580) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724904574675183108148) (lf 6051198665889813790732) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10256777044238822162438) (lf 786467) (lf 1044942872669519940) (lf 10256777044238822162438)) (node (lf 2072765) (lf 138552156323916) (lf 2072765) (lf 2072765)) (node (lf 1826911) (lf 1130538755930636302) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 828759097989333006) (lf 1040507) (lf 1040507))) (node (node (lf 100067236438178) (lf 109955995164736) (lf 100067236438178) (lf 100067236438178)) (node (lf 48933703852103) (lf 1080981565829988392) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 138005085290612) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 7674584207470803320854) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 1044925280483475492) (lf 4630814725)) (node (lf 16107577518) (lf 1080958476085461008) (lf 16107577518) (lf 16107577518)) (node (lf 5436448785) (lf 1080976068271767616) (lf 5436448785) (lf 5436448785)) (node (lf 62129856913489) (lf 8560027915313891016712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11610988677) (lf 94568939094032) (lf 108863463030854) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 112161863598126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 1130481580922486792) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664330421) (lf 7231952416195958210572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416376969) (lf 98966985670696) (lf 1098992666073038928) (lf 12416376969)) (node (lf 175926223028280) (lf 17046683744) (lf 175926223028280) (lf 175926223028280)) (node (lf 843877) (lf 140754333892628) (lf 843877) (lf 843877)) (node (lf 9445872513900345131196) (lf 7674728318260832927758) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154485291) (lf 1135017070347386952) (lf 3154485291) (lf 3154485291)) (node (lf 99135754527527676485877828) (lf 7822320301741961707564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136355080077512) (lf 1130517868833275972) (lf 136355080077512) (lf 136355080077512)) (node (lf 3309861) (lf 882802294054748182) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 1098975077242667046) (lf 4764803079)) (node (lf 64325255864357) (lf 109957605818384) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579145) (lf 7896125307828606435400) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 828737104132898824) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44531361882121) (lf 131954482479120) (lf 1099005864239333480) (lf 44531361882121)) (node (lf 136351858475188) (lf 138550545711156) (lf 136351858475188) (lf 136351858475188)) (node (lf 1549291054346977352) (lf 1130537656016338952) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140204444672243) (lf 7305577264003856629774) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1351843) (lf 131954482479144) (lf 1153055660864077932) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 954862082686615592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 138000521789476) (lf 1990851) (lf 1990851)) (node (lf 141304358887615) (lf 792716007721582612) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11068532865973856010252) (lf 1080980471888609364) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044949476249731208) (lf 136351119573038) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792233005) (lf 1130538759688732742) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522863) (lf 9076861016248450646038) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 7674674287159932289060) (lf 548871)) (node (lf 61026049777679) (lf 138555109433468) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 8855392017465150701620) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 1130533264412213352) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 40133315338247) (lf 3162487) (lf 9076689888258703278118) (lf 40133315338247)) (node (lf 9002857885867424759972) (lf 1144052852273938448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672045637) (lf 1117009269511323724) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 1062924286098604040) (lf 16577880275) (lf 16577880275))) (node (node (lf 1745045) (lf 1597504) (lf 1153052358839484472) (lf 1745045)) (node (lf 1126004373065187498) (lf 17046683712) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321749) (lf 1130493675953225742) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283625) (lf 738668410120208398) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1026919682161262724) (lf 954862082686738484) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 1135017065582231592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1130534359494672422) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 1153030366190682132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3539277) (lf 8707755005684329529380) (lf 1597587)) (node (lf 131403384938639) (lf 95660598951952) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747527) (lf 954863183003811894) (lf 7449747527) (lf 7449747527)) (node (lf 140203907735787) (lf 140754334695542) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476770955) (lf 3359103) (lf 101166881636408) (lf 11476770955)) (node (lf 105015777091751) (lf 112161729380396) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 136353803927638) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 792723703766220812) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429642899) (lf 16107462768) (lf 1153051260133146692) (lf 14429642899)) (node (lf 8523358271) (lf 131955623329876) (lf 8523358271) (lf 8523358271)) (node (lf 778327) (lf 1130494775867523092) (lf 778327) (lf 778327)) (node (lf 2056427) (lf 1044931880103510030) (lf 2056427) (lf 2056427))) (node (node (lf 31338833174565) (lf 131952334995520) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964745) (lf 139646433230888) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 1130512370469748792) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375377) (lf 792724803948953622) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 9076843009546522525732) (lf 13221568645)) (node (lf 12282405043) (lf 98960341893136) (lf 12282405043) (lf 12282405043)) (node (lf 6510223377) (lf 136353669611584) (lf 6510223377) (lf 6510223377)) (node (lf 1657386792662138960) (lf 8560036922513145774088) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1171471) (lf 10939269136) (lf 1098987172541661254) (lf 1171471)) (node (lf 9076653868811560468630) (lf 131953073193006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1130494775062216712) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618382004) (lf 1153022669072302092) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1515657) (lf 10939269160) (lf 9076843033735778336848) (lf 1515657)) (node (lf 581699) (lf 16913465468) (lf 581699) (lf 581699)) (node (lf 942183) (lf 1130504671606538262) (lf 942183) (lf 942183)) (node (lf 2089087) (lf 8560181040999756775438) (lf 2089087) (lf 2089087))) (node (node (lf 11611234443) (lf 112161125564492) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 1117004869317263404) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742795) (lf 1130531062973005892) (lf 7315742795) (lf 7315742795)) (node (lf 3260711) (lf 1044931880640380950) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 7674674288259443916838) (lf 2617434119)) (node (lf 93091568025198314593337380) (lf 1144024264971190288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16107839688) (lf 8855392028460266979400) (lf 16107839688) (lf 16107839688)) (node (lf 132507057660081) (lf 7305793433487435923464) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 139646432993296) (lf 140753327489132) (lf 1543675923)) (node (lf 1007677) (lf 112162400469046) (lf 1007677) (lf 1007677)) (node (lf 761883) (lf 1130484879725854732) (lf 761883) (lf 761883)) (node (lf 140204444672183) (lf 6124994650483552600078) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351717) (lf 139651063988264) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 963870381587218472) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 1130517866685792292) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099734106302) (lf 7231862348601457147924) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103915728511141) (lf 1135023667417153620) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 7896026217641687826484) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 1062963868517138459) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3408183) (lf 7305658340891777351716) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1153022670682914852) (lf 1106053)) (node (lf 11142328850567594819598) (lf 12080021520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912724033677) (lf 8855401024664405458996) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368015970476) (lf 140754334580840) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9740205138888510980100) (lf 3309943) (lf 8707800042780114944038) (lf 9740205138888510980100)) (node (lf 9002857885867424645268) (lf 524328) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 1135019264605683788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 140746615881736) (lf 2007157) (lf 2007157))) (node (node (lf 12147925125) (lf 13690830915) (lf 8560181070686570725444) (lf 12147925125)) (node (lf 4094074925) (lf 16644636744) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1130511268139532302) (lf 8389369941) (lf 8389369941)) (node (lf 1153058410315284712) (lf 792724803412082702) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 56628540153895) (lf 136351522775092) (lf 56628540153895) (lf 56628540153895)) (node (lf 109964519030918) (lf 1080976068271767592) (lf 109964519030918) (lf 109964519030918)) (node (lf 7449944167) (lf 138001058758712) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 1153035863748902932) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1153030367264423972) (lf 1409359877)) (node (lf 8781505959783715651726) (lf 109955994943504) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449665551) (lf 9298239977124063477814) (lf 7449665551) (lf 7449665551)) (node (lf 139654084813034) (lf 6789041405042750504968) (lf 139654084813034) (lf 139654084813034))) (node (node (lf 909820592747806859) (lf 3506559) (lf 1098979475960266808) (lf 909820592747806859)) (node (lf 135802102669463) (lf 131952938975276) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1135039055815114848) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028069) (lf 738667310608580620) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118209782145171) (lf 2031683) (lf 1153035867104346182) (lf 118209782145171)) (node (lf 12819292335) (lf 14362083414) (lf 12819292335) (lf 12819292335)) (node (lf 17047478486) (lf 1130512368053829652) (lf 17047478486) (lf 17047478486)) (node (lf 14020088513050675347516) (lf 7305739393590442262542) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 57728185999399) (lf 918844280247222307) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 783720899605282860) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960348811304) (lf 1130533261190987832) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3277077) (lf 747680007421476886) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 1153055656032239652) (lf 11074183301)) (node (lf 16308953267) (lf 900819985864507408) (lf 16308953267) (lf 16308953267)) (node (lf 44535388905489) (lf 1135024762163740736) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107217) (lf 936845488643768328) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 95667109314694) (lf 116553870237712) (lf 1062963873080770640) (lf 95667109314694)) (node (lf 35737953558569) (lf 100067638165556) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108003719927611542) (lf 1130512367248523272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 9002947933666353479692) (lf 2023543) (lf 2023543))) (node (node (lf 1548429) (lf 112163272884264) (lf 1153055658985029712) (lf 1548429)) (node (lf 1630403) (lf 900814488306286632) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 137998776336406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902529086) (lf 9002947934765865107470) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8633859947400709554314) (lf 1080976068271767619) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 136350985355308) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 1130538759554515012) (lf 16040943787) (lf 16040943787)) (node (lf 3375405) (lf 1153022669743390742) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 7674728331454972461094) (lf 10134560903)) (node (lf 99517816152213) (lf 136353132675088) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 1117010368754532424) (lf 14430150867) (lf 14430150867)) (node (lf 141303419117745) (lf 1153029265873731592) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161436819) (lf 13087637548) (lf 7674728341350577111096) (lf 14161436819)) (node (lf 417835) (lf 131953610063926) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1130504670935449612) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 7674521152677973508110) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29140078338053) (lf 94568939520044) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111478853765) (lf 1135007169977434152) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 1130534359360454692) (lf 7852630117) (lf 7852630117)) (node (lf 141304359002361) (lf 9076536755975767752724) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 130304812916909) (lf 1080981571400237142) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710789) (lf 98962489475124) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639757) (lf 1130537660848177232) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277113) (lf 1153012775078117412) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 8560172045895129923620) (lf 1597573)) (node (lf 105015240155303) (lf 13690830864) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 9298239976024551850036) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 1108015258960576620) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9740205152083120300036) (lf 3219847) (lf 1153035864956862502) (lf 9740205152083120300036)) (node (lf 65424767508503) (lf 2031656) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 1135043459230433356) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 1153052355618258952) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 14228676692) (lf 8707800059272789360708) (lf 1237015)) (node (lf 1548469) (lf 117661435084876) (lf 1548469) (lf 1548469)) (node (lf 1810645) (lf 1130531059349127182) (lf 1810645) (lf 1810645)) (node (lf 1153058410315186360) (lf 7674593210272011567118) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88859811084653856798556166) (lf 954863182198366262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 1080980466318344232) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 16845766744) (lf 7986864231) (lf 7986864231)) (node (lf 3178761) (lf 792723704437309462) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 8781587017975575740452) (lf 2483134469)) (node (lf 11879694508) (lf 16643325968) (lf 11879694508) (lf 11879694508)) (node (lf 12322920488879407054862) (lf 1135017065582231616) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139654017663150) (lf 6125057697579801018376) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 81000834017446539126980612) (lf 548880) (lf 936856486444400708) (lf 81000834017446539126980612)) (node (lf 135802505322663) (lf 98967723868206) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 138002668584987) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641205941) (lf 936845488912203788) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10134659209) (lf 16913031292) (lf 9076861042636729712710) (lf 10134659209)) (node (lf 1441187619047702584) (lf 139652339056726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 1130533258775068692) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224719085) (lf 8781478919489890746382) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 57727112224777) (lf 963880282359513160) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333810761) (lf 9297969755648862617644) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803273) (lf 140749836845083) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326231) (lf 9002758787979561713686) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3309923) (lf 936845490657034278) (lf 1105927)) (node (lf 31339638579237) (lf 116553870213136) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192777) (lf 1135039055815114816) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363537) (lf 1098975075229401096) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11678113926) (lf 6442999824) (lf 127555160834136) (lf 11678113926)) (node (lf 12416639157) (lf 117659824472116) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603593) (lf 137997836812296) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975031351) (lf 9076861010750892507148) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 303139) (lf 117660831105064) (lf 140753863868504) (lf 303139)) (node (lf 46734412161093) (lf 900815587817930792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1130537656955863062) (lf 1876131) (lf 1876131)) (node (lf 141304358953199) (lf 9076870019049658892302) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11068316684945203691532) (lf 1144026468625399884) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 936859236700815496) (lf 1117002670428192814) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792478797) (lf 1130531063107223622) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522861) (lf 1153030366324899862) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 9076680881059448520742) (lf 11208351879)) (node (lf 134702859493557) (lf 136353669611536) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 1144024264971386952) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107209818288) (lf 8707754990291166740488) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1243039678052057092) (lf 12080930868) (lf 1153030368606601272) (lf 1243039678052057092)) (node (lf 1548459) (lf 13422362688) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 137998105247756) (lf 1827027) (lf 1827027)) (node (lf 1117028513516011702) (lf 9002686725987477143566) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 88255274414891845003001860) (lf 95668451147822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 131948912050216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 138000521805862) (lf 7852564517) (lf 7852564517)) (node (lf 1157564759124410608) (lf 828759098391986196) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 6936768500368374268044) (lf 131948912312387) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59929625468997) (lf 7527172400960118521908) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057823949) (lf 138004279394392) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506491) (lf 96768029818916) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 140749300858916) (lf 90119)) (node (lf 8707709976289488437388) (lf 139646433230915) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 9298059832039456702516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 17180590107) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7305658333200028598407) (lf 3277173) (lf 8707755006783841157158) (lf 7305658333200028598407)) (node (lf 134702859460773) (lf 139646433230864) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610181) (lf 9372081006510169096264) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 9076734907762302648328) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 13087719478) (lf 1153049060304551992) (lf 14295408787)) (node (lf 1466539) (lf 16107044928) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1130538755796418572) (lf 2056395) (lf 2056395)) (node (lf 141303956300009) (lf 7231862345302922264590) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 810742502000967812) (lf 98966985769012) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 109957605818408) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 137999850078246) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 7674674278363839266836) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3391821) (lf 7674737337554715590692) (lf 1204363)) (node (lf 131403519221903) (lf 2031632) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 1117002670965063734) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960495) (lf 140754334629998) (lf 7449960495) (lf 7449960495))) (node (node (lf 1006739467) (lf 3473789) (lf 882806693846089784) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 100067101294636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 9298239993616737894484) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936101521842143284) (lf 7674512144379207122956) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1252047979033059334) (lf 1335392) (lf 140750642413636) (lf 1252047979033059334)) (node (lf 1564735) (lf 139651667968076) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 140754333843470) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 891809492772634638) (lf 2072827) (lf 2072827))) (node (node (lf 95668720124038) (lf 112155286855744) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729796874311) (lf 136353803845672) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 138005219508342) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 738672808166719510) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 140748494929956) (lf 9463472261)) (node (lf 16107577516) (lf 1135001672419213328) (lf 16107577516) (lf 16107577516)) (node (lf 6510223433) (lf 136353132675136) (lf 6510223433) (lf 6510223433)) (node (lf 62129722695761) (lf 1153011673687425032) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13758472325) (lf 107213926793232) (lf 1044943977013116998) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 116559910174766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 1130484879457419272) (lf 135804653068487) (lf 135804653068487)) (node (lf 134705544077493) (lf 7674674273965792755724) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1220745) (lf 107214463729704) (lf 1107999865461997648) (lf 1220745)) (node (lf 175926223011896) (lf 16644964464) (lf 175926223011896) (lf 175926223011896)) (node (lf 942181) (lf 1130493676490096662) (lf 942181) (lf 942181)) (node (lf 9445872513900345000124) (lf 1153029266276384782) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7181017131) (lf 1144024264971190339) (lf 7181017131) (lf 7181017131)) (node (lf 114912455614661) (lf 1117002670293975084) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355549880520) (lf 107758045659163) (lf 136355549880520) (lf 136355549880520)) (node (lf 3326245) (lf 891809493309505558) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 140749300875302) (lf 1543626759)) (node (lf 64325255864341) (lf 1080973869248479248) (lf 64325255864341) (lf 64325255864341)) (node (lf 131955422757064) (lf 8855355999663247949896) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057856689) (lf 8560117987306438590472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1225023080250851340) (lf 16644333584) (lf 140753059053672) (lf 1225023080250851340)) (node (lf 516157) (lf 139650057355316) (lf 516157) (lf 516157)) (node (lf 1549291054346960968) (lf 1130538755527983112) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 136905775538391) (lf 7674512145478718750734) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1368227) (lf 16644333608) (lf 1153056760375722092) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 98962489376808) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 1130504672546062372) (lf 1990819) (lf 1990819)) (node (lf 140204310388959) (lf 6125057704176870785044) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 97318390292645) (lf 136353670258772) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 1135002771931267118) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 140754334302278) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3391797) (lf 792724804888477732) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 828752497295687716) (lf 286739)) (node (lf 11142112669538808283150) (lf 327696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 112713566560397) (lf 1117009267900710964) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 1130534363923857512) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 22541129293829) (lf 3211639) (lf 1153030367398641702) (lf 22541129293829)) (node (lf 9002857885867424759956) (lf 11543085096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 9298113888429124780108) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1071931485487562760) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925125) (lf 13422362691) (lf 1153055657374416952) (lf 12147925125)) (node (lf 4362575925) (lf 112163608428616) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1130494775464869902) (lf 6510321741) (lf 6510321741)) (node (lf 141303956283577) (lf 8560027918612425900046) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8412526040113556504708) (lf 963877534721294388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 1144024264971190312) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 1130537658029604902) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 936830092259754004) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 8781541981979301953572) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 98959536488464) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436399631) (lf 1080963973644025910) (lf 5436399631) (lf 5436399631)) (node (lf 132507192090799) (lf 792710509358055432) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13624254603) (lf 3383707) (lf 1044936280431722552) (lf 13624254603)) (node (lf 135802505339063) (lf 116559775957036) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106587207) (lf 1144031961552781398) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664576213) (lf 6789140486433576091660) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159239) (lf 16107044931) (lf 1153052359644790852) (lf 12282159239)) (node (lf 4228309039) (lf 16644735060) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 138000521658388) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 1107982274886811662) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 16644333632) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 136355548889128) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040680) (lf 1130517868027969592) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3457297) (lf 7231871356900223533078) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 1153049058962374692) (lf 10000375941)) (node (lf 12148170899) (lf 98962489376784) (lf 12148170899) (lf 12148170899)) (node (lf 7583965201) (lf 1135023662652096576) (lf 7583965201) (lf 7583965201)) (node (lf 1657386792527921232) (lf 1153012773199069192) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 25839664226315) (lf 109964249595920) (lf 140750777352262) (lf 25839664226315)) (node (lf 1515577) (lf 16644423726) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 138000521560072) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150688575524852891828) (lf 7674728317161321299980) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 101165137297544) (lf 109962102112296) (lf 1153049061915164752) (lf 101165137297544)) (node (lf 614467) (lf 17047683198) (lf 614467) (lf 614467)) (node (lf 843843) (lf 1130511268676403222) (lf 843843) (lf 843843)) (node (lf 69826975227999) (lf 8781541969884674048014) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 15772000427) (lf 112156629106755) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 954857685445673004) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 1130533261996294212) (lf 7449960491) (lf 7449960491)) (node (lf 3309863) (lf 1062946279149895702) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3309933) (lf 8560118003799113007142) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 954875276826345488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131955422757064) (lf 1117009269242888264) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419314385) (lf 7674728314962298044424) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10134659219) (lf 1335336) (lf 140753461706862) (lf 10134659219)) (node (lf 516139) (lf 116560447045686) (lf 516139) (lf 516139)) (node (lf 778315) (lf 1130493675819008012) (lf 778315) (lf 778315)) (node (lf 136905775308983) (lf 792716007318929422) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 29140078370853) (lf 783720904101576748) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 100062001020968) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 137999715860516) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099733975230) (lf 7305649324896429572116) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318390243469) (lf 1144030862041055299) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 819754094670823476) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091627) (lf 1130533262801600592) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424567) (lf 7674593222366639472676) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 7305793448880598712356) (lf 1138821)) (node (lf 97318524510375) (lf 12214255632) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960662733) (lf 1117010367412355124) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298226494919463764140) (lf 1130534364192292972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79791760605864921497911300) (lf 3342711) (lf 8781587019075087368230) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 13422362664) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 1144026463994642508) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415253) (lf 1153049057083326472) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14295408773) (lf 13691805772) (lf 1153030369411907652) (lf 14295408773)) (node (lf 8389107765) (lf 138551887888456) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1130512367651176462) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302812360888) (lf 6789149494732342476814) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 30239724199943) (lf 136351521988660) (lf 30239724199943) (lf 30239724199943)) (node (lf 963880284776317062) (lf 136353132675112) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 138001864065092) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 140747421188116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 936838888352776228) (lf 2483101701)) (node (lf 8781505959783715618958) (lf 112155286634512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879407054918) (lf 109957605818432) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1144046262788374702) (lf 8559928836122088685576) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1155085) (lf 3539327) (lf 1107986675215024184) (lf 1155085)) (node (lf 100617327796375) (lf 16644407340) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 1144046255204073568) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028053) (lf 8560027917512914272268) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782145159) (lf 2031811) (lf 1044943972181147718) (lf 118209782145159)) (node (lf 17114325175) (lf 131955757547606) (lf 17114325175) (lf 17114325175)) (node (lf 53332555800657) (lf 1130517865612050452) (lf 53332555800657) (lf 53332555800657)) (node (lf 14020088513050675216444) (lf 7674674275065304383502) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727112241161) (lf 918844288233209928) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 7379508371979579588652) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960214593576) (lf 1130534360702631992) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3293461) (lf 8560036930209727168534) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 828759099599945766) (lf 13221666949)) (node (lf 16308920467) (lf 100062001020944) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 16643784768) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 96766150770696) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9597698182) (lf 116561319460880) (lf 1071971072335528016) (lf 9597698182)) (node (lf 35737953542185) (lf 12080119860) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553853078) (lf 1130517864806744072) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975260759) (lf 9076734909961325903884) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1810573) (lf 116553870016547) (lf 1108015258624950360) (lf 1810573)) (node (lf 1663171) (lf 954857684640038952) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1130531059885998102) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902398014) (lf 1153035863346249742) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1417261) (lf 1080976073842098252) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 1135001672419639340) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 140754334285892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391789) (lf 7674728322658879438870) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3309935) (lf 8560172046994641551398) (lf 11208302727)) (node (lf 134702322573477) (lf 1135019264605519888) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 9298122893429356281928) (lf 16309199059) (lf 16309199059)) (node (lf 9445818464107210014928) (lf 7674737322161552801800) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 945853788350218387) (lf 11678277678) (lf 9002893914660080746552) (lf 945853788350218387)) (node (lf 94905178124558540946620442) (lf 16644489270) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 1130511268005314572) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 675618015336906766) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88253503491431971867082756) (lf 107213927219244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907571875973) (lf 109955995140136) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 1130537657895387172) (lf 7315693637) (lf 7315693637)) (node (lf 141304359002353) (lf 792724803814735892) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 130304007577741) (lf 1135024766928781398) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 1080962874132135988) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 1130538760359821392) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309881) (lf 828759099465728036) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 8781532974780047196196) (lf 1138823)) (node (lf 97318524477583) (lf 14227767312) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 100062001102902) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 1130538762238869612) (lf 8523751535) (lf 8523751535))) (node (node (lf 13490004103) (lf 3375485) (lf 140748629147686) (lf 13490004103)) (node (lf 65424633258023) (lf 16912449576) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 1144050658485190732) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781798484) (lf 1153055654153191432) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 47832446984199) (lf 14362632278) (lf 9002947964452679057476) (lf 47832446984199)) (node (lf 16980091061) (lf 13690994764) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1130533258372415502) (lf 16980353229) (lf 16980353229)) (node (lf 1153058410180968632) (lf 747675609374965774) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88859811120682653817520134) (lf 954870335600754742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 136353669611560) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 138004279984232) (lf 7449927751) (lf 7449927751)) (node (lf 3211529) (lf 6789140491931134230550) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 9002947946860493013028) (lf 4630618117)) (node (lf 131953275027628) (lf 139646432772112) (lf 131953275027628) (lf 131953275027628)) (node (lf 1712209) (lf 1144024264971190336) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 792723703497785352) (lf 1974385) (lf 1974385))) (node (node (lf 9887797121270128132100) (lf 1597456) (lf 1062957276011003972) (lf 9887797121270128132100)) (node (lf 135802505322647) (lf 100067235512366) (lf 135802505322647) (lf 135802505322647)) (node (lf 103366625961301253300994070) (lf 138004682096667) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641074869) (lf 96766419206156) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12416376981) (lf 17046986878) (lf 1153051260267364422) (lf 12416376981)) (node (lf 1441187619047702584) (lf 16107044960) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 1130534358286712852) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224719037) (lf 9002839848374808018958) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 57728185999369) (lf 963880284506996808) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852041) (lf 819749696624312364) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117024664621449416) (lf 140749837393976) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178789) (lf 9076545764274534137878) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 96768164036646) (lf 1006706695)) (node (lf 29140480991253) (lf 6442975248) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 138555109113920) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363505) (lf 140749300629512) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9346855575561) (lf 13087014928) (lf 129754184122456) (lf 9346855575561)) (node (lf 136901614297269) (lf 12080382004) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348809) (lf 1130531058946473992) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086116386390102) (lf 5534689832924518449166) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 319523) (lf 13087014952) (lf 9076861061328427384936) (lf 319523)) (node (lf 55531042086981) (lf 95663954444328) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 1130538756467507222) (lf 1990891) (lf 1990891)) (node (lf 141304358953183) (lf 1153052356020912142) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11068532865973856059428) (lf 963886881576763476) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560226109437932765320) (lf 918829987938271278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930637) (lf 1130533262130511942) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359023) (lf 936831191771381782) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 1153029267886997542) (lf 13355835527)) (node (lf 101716973625493) (lf 1135023662652096528) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 1117024662405906504) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464106941382832) (lf 1153030365385375752) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10182981059645083369476) (lf 12080144436) (lf 936849883469054008) (lf 10182981059645083369476)) (node (lf 2056381) (lf 13690830912) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130531059214909452) (lf 1827019) (lf 1827019)) (node (lf 1144050111280234678) (lf 9076473702282449567758) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88255274414894044026257412) (lf 107214061436974) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 16643522600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 1130504672680280102) (lf 6778560549) (lf 6778560549)) (node (lf 141304291885304) (lf 891809493175287828) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 8707709976289488486564) (lf 131954482479200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 7822320306140008218676) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 138004547862616) (lf 132507057823917) (lf 132507057823917)) (node (lf 3350935) (lf 1044931881579905060) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p38011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c28fec0ff24021fca8f8c00b000216542b991fca133162c2098384882f001c14b80e500c6017c02e841723a6426406d8f1ca1330a5c8e980db1e3347e478c5093882211a220bd1df0412001c072808b011a018c02f813b0286105c83a905d1e3a3dec8369091044e425c6c28355052e017406b80b3002e009c09c84ad09921334261909b0a1241dc83c90950f1241f6849907b879247b283cc58b08360e1283bc483093646bc1339098882f022c046806300be017490184171e320f1c8f8441784120a5c02e822701ae02cc8f980270272132426684c323f241ec6c0907720fa14243c490790cda105c2355203a3f241628d7c009000246ba900c89d0f6521c644d887091131e5444451ff9a4214228fec5b302fa47ee3e08862a3f30f1c8f648598b2601641c047898b3a0034005856d0c82172c2d988610f12216443885550db218aa8fbc84b102d47d602e8355011a473679184ad07313c863398244800f001c14b80e500c2018c02e8f21239a474c7d951cd82760394046806300be01748e98f1d21223dec06a8027027212b47914f21852e001c790806100c6017c02e91d301b63bb2790c13b1e42036c8e64f23891200240008f22a35f03fc8d784e28f8322743e051cd80c6019402f805d23a63c6a790c05d23a60d54046806300be0174006800123e6036c78f8ee31e4212242b8836910221e341cc883d1f7b12b4271415381160234030806302a647343e3848707fe3e6c7de8fb902ca01542c681f10512063a8f9c3cd23d91f1e2ca8571001600048e685b3017221a40bd87978f2e1f1a8f5c48902a5472610e8217061946ee8e4836882a7003400085710b2a47aa003c297000e0394030806300ca017c0a987a9027646ec8f88f49043e42028f8c05d23d947be2b891eb8b6646ac1b451bb86b60394046806301120174004800107ba0d541cc84ad1f023dec84884891e47138c41e889d0f6603f20a9c06300ba3e0482e4007800e0a5c0a98f2308d619d4030806300ba3e047e04f2382a6001c0a1835b052e022c031805f01120174234846b0cea08ec3398f8107c23c8c14b80d7004e04e4266871d172e02e45ad4153800e11a402e805f000e0a5c045808d00c2018c03291bb1f8e3eb477783cd02ce08ac06b822d04523f2c7e680271fa216540a951e790ea20fa0a9c5711a960034000846b0c7e16c4431878d10220da424484871eca3f4c0a9810b061a1a2c12c40b38166035a8ddc13b052e0234031806500be01748ef8f1520b63ddc82f80d7079a12240139061027212b48dd51df852e473e02e8f80a37715c486ec00d000246cc1b44f2f8a122a5e17f815a91670d541c947a99dea087c7d9400781ca02dc00381d706b60a5c045808d00c6017c02e85210f5247bc045808d23d62a5a3d4c3f300c2019402e88b30f521e3c09d91ed001a00240008f7f237643123d4c3f300c2018c032805f0f523f1c7d68eef079a08b47e691cd1fa11ea6290806300ca017c02e813b02b60bfc7c0905b0a420fcc02e8355079a0e6426484cd098614241f680d71e5d1e3e7e3835523bd001e1f9835b052e0394045808d016e0184031806500ba003400380010a4202fc8e787a90f1e204c1b385710afe479c190815b0276437411d91f1085607c47d251f188da3e047d883cd1f6d4376030806500ba22cc7e390dd23db0d541ca51e787e60184031805f00ba47b44598aab21bb01848f390dd079a04ec7e651ed8a420d6c8f691ef88460fb406b8f811e3947b65aa91eb88ca091a86ed1e7079a3e0c24490dca3d3009c09c51e780c6019402e905b1f03059c0d447338e461cca459c00d001200047e4813b1f0246ec8684831916620c2797cf2d23c63cba8f2c5d10c69478e2cb91aca3c3087c77851df872a3f1a8eecb0123b71474086815a82230414088802ea39f00340038001017e473c1b251d98a32128a8ebd1bd0a7d47561aa8398a3a7059c0d551d1902222743f951cf9026224644887a8a39b16548d651cb8a3a0434255482f915e20ba8e4c0ff102a471e43a87b490db224443651c58d0e1b228d7d1af0f65470e3938748a383227440851bf90da22444094839915e20e23ebc8a30fad46f6450884ea37712241b291b9902a1e4c3da80fca36f205c42587c4a36b176432751b389c646c640891af913a20f28b7c55522de203a3b6c7290ed946b600680010ae20d9c2d991ab9022227443148a58ba2184243ec87d0c951fa63f48899114946a60e58230a34f157c31a51a58aae18d2456c64d10fb22b445788788f331e6443e51a38e4a14c430f8752a3430c1c11c519f82d205ac186519d8396080a8b6c7250c3e45b28cdc727064618343a551878652461a8ccd18b067d465e40187e791461f9a8cac35706b214228bbd1770c9d464e0418394a32317840f1518f849a46360e5831b0619462e4508802a3130914101518784960a9a8c2c58f0705460e3df918191361f2206dc0db003e0372405c8b7067e1e6e3cd880a8fcb1e6c3f2517f8f1221642aa517d8fc61d62459c87f11651f8e459887f0fc51f7e45787dea2f711d425251798c961ce48bbc87b1143228c4505175915e22b28b9c31b03fd45c6430916f913621628b6c32d0a621d648b5c34322d322b44578800868f112c1a2c5290a7d0b9e1a382e70689150e2258441193115062a184e90a81) (ReplayFast.packedGroup 6 0x5740bd47358e461cd27b2c723062e1cd2344c72b0d113d8e1a5857107660d9a7a7c63903960c32344c6890a113d361318573008205f27a5c571076e16ca7a4c2d91e871f2444d87f08163072c05880d49e6b1b143a34f2787d2143c2014ef59dea14f2791c51906da108a78dc7290a661bdc3b74eff8656426277ec6c10d5e15a277dc3190bca1ce277cc3130a22149c77bc53f1deb0d0c204c85310aa2022202c40509d61022779c50d09c214e2778c7270a361adc3a54eef8a2e177c8bc47498a3e1d22776c7270e8e1d2434385890ad13b960b2804b0b220a040c6478d80261e343c547c781061f1a771c7290dca1dbc27e86929dbf14fc3ac87f5a2ea21323e3c355099a0e623dbc3390ee51ea62c385c282a715cc0bd400b82ce0ac40d44007800e0184005806500c63ec47e3805f1de6087c0728fdb02a63f723cac2e10e39126e19b876c82a719d4122400b800e0394030806300be01740058fc91dea1ea406e408d8f2a1eda005c00701160234030806300be01740058fad1dda47cc7db81531f76089c330878f23da18e41e385d11f5e3ee41ff91e31f7e1d747e041538016001c0a944978e1e1e0a0a9c06300c201748f98fb71f5a47b41e38fb51f5e054c8fa8f628017002c003806100be017424b849b1ef51e3e330863a8937087c1108efa892f002c00380611fa2001c030805f1dde0174143c22d01b9002e02e81670016069a115c673079a171a005c00b043e001c045808d00c2017c8e7822b1dee0acc0a482e11dfe3b7c5c5859d079a0f1c77c8ef109123b8a115c00b043e001c0b3808b011a018402f808900ba47cc8f68ef9078e165477b814f1de23b8c3e384871dd63bf402a859105120632005c355000e0184032805d0f1e47cc1cc83c71f9a12b47e58fc5000e0184045808d0b2a059c8d68ee30f8e3c8c1ff84871f3a3d947e78fd300aa0a242c4818c800f0394031806500be017400580071e92430c7d99080800f002c031806500be08ac82d8f1b000e422410cc22701b5001e005806300ca017c1158f1b00ba001c06e4009892e126c28440078016018c032822b000e050c835400780c60194005822b20b63b94003808b011a018c032805f1e36017406b8029002e0cd403280631b0604ec7bc90830012421410c8fed0b0e417a10cc02b002e018c03287f504c641b483940098052005c031806523d647c48398fed0b260634031806500be3c6c10c83351b06096c1268009061a122c143908a9dcb002c03180650456050c8358ee500ba017c0328063001608ac06e8f1a9dcb002c031806500be08ac78d905b000e022c046805d01ae005c0138029027604e47bc9083095a3c8c8398b6b07a642148f88fed0b26062c11d81f116e21904843422b8016019402f805d02ce08ac7938ee51e9e08840d34ee582ce01740d380650016017c1158d171e4e059c003821d239e0ac415b8f352392019402f8d170116023409d8ee51e9641e47a68673048e463c0f68f090fea098c83b8f42a0f3022c046806500be47ac8f88f431e1248042c9908c845701747d9822a9ef7059c0d3422b80ca002c7bd800701160234115506d80120f4c2c28f7f89060e0a115d0c5028642a409d8f7f1b320174114816701b6035c116822b002e009c8658139056e0c3483690c7063a0c840c38ff90fea098c85d907787a62d8a836cd9923d647c485d8ff90b26417e0c5918f03193ece10f80dc845302c411480d49ef704cc8e74f1d8dc6151c2d94f19804e035a771c00d000247ba005cfb301ca022c046806300be417c7718f1d00163c62261c2550619002e848814320da04ec7bd84ad1e4641d426184c9095a36141aa805d01b6035c0598219044e005c0148509212e41dc83c90950bae41f41aa91f100163fbc3418f1f8b2615a2771cee31e330d5402e83989dc73ecc02f8063239a3c7c09d8ee3011a01742568f231e31473602e905f06aa001c045839900ba47cc0a184cd02662dcc38e867522e2017406b8027016604ec05b81390992130c79751718a4211aa82fc13b1f660d54072808d00c6017482e8f7720be4734901509986260d0a143c58f00b207b4143818ea11b07b40c5483f8f821fca005c595001a002c2e586410ada15548b885b48f271e4c41f84e28013002400091fd05b13ece02e91cf06aa04cc1cc47f58afe0034000848904c60da48e882d88f130c448b647738e521dca20bc21f01b5104643a87f4800f0a5c072806100c6019402f805d000e104420b8ef31f8e132c7d84417852e0184031805f00ba105c7e48fb30f52474a20bc29700c2018c02e841723f23eba20bc06100be01748e991f923c23f12208c29701ca018c032805f00ba105c2088f4921864204265c21f23a5104620b806300ca017c8ef8f1b01b6018c032841723be416c003841120e513161a9816500b200ba208c06300ca017c78d82272112082414b808b011a017406b802702721044265908d098a421c3c49085212719cc1e9846c898b104c336846a88230a5c02e806300ca017c78d80d7004e04e40a180170166089c844822304120d4c6c1808b011a424c8428411098a11d484687892132421a208d09306a6133c284841108d619d43b8851d070a15642c7871f0df5424e1a983d30b0a424c1c1920588ea1422900c08b011a019402f805900ae3c2477291f184c6)) (q (ReplayFast.packedGroup 6 0xb047d284b5071a167c81e86510b814a7e820929da4e2157c34185550c4f189c81e86510c714a6e2e0927b8cc6410a919c6fd05823e92056d039207648cc81b80ad1fde018c93d900d01364a2c94bc79f113a204494b91ed079240641a5803906d212249408f7120820a8c94cc13f1f494a061a59280a52f018c0af879f0f46227442588110f9e067c2a785a5208247b41e49019250300e41b492370912423481f82831ee149ee031903706aa026c3cf87a3113a212c40887cf24f64a5c14c829b1f4a41042669280a52f057c0cf92958b4a4a4e91f9040a4f7018c04d879f113a204493d42bb852e0a6415d9291899a3e92947c15f033e06642d08209207a195c3ae863aa51b05247b8528b8e26410a056c167207602b48f74fbf890e122c80c8fbf1ee14a1e0e9830c85770d541cb86fd07921a1c80c927f207d02b681b816706aa4a1c7d282b7057602b4944d0191f9b0f241ca40ad807202b404e81599f9a2042077c133072d02b66b6834b00720da41b3848907fe3dc475980ef009e00bc056815906194a1e14b903700c2026c3cf879d113a226c40887b924f64a0c8209285896e049a941c3550dde4a063818397207e0f2480c927f807248da93dd03724f640641a5803906d20d9c24483ff1ee249f60a88eb2a4f70f24534508d80720da491b8483207e160c84652798b061b3a93bd24d043e40f421a8f0aa4eb057c2d3819ea4e7228c427853aa4c7057c14c819f24c61f22934c5a702be0d343cf87a50f4649a444e87ff1096196c42d88230f9e40f493885cb0d061552938c34d02be169c0cf838d052e49be25686fca0fb41f41c652698b4e057c1a6879f0f4a1e8c44e87ff1096216c41187cf071a0674256820924d21bf2936d02724d740dc032904120fa4982931c89b0f3a026a919d02724c648ca934c55f0d0618e42aa92438b9640f2919cfef206e01941a685a701361e943ff8823071a057c3d1884b0f9e06740cf8297095a4984820820901b63c2c21a903d2466490a933c2e1174d498e8138065206e026c3d287ff10464984820816724c63e94932c2c10351498e1a684b5071a167c81e924d1ff549861a685a309660e32926c2211ef5490602b814ea47f1c1c82151cf84b60b62840c05d239e390c03c807500ee409c7d28fef210248fc1d59036a47f493481b834d096a49041c651cfa076473c0db80911ff63fbc9308085204e16641a680811f4a017481b84b5247e0e32930c63f0c820914110903ca39f473c92cc3c3206d473e81d805d239e02140418fef1f4a166c92c8f7124bf00d492ec09924b71e943ff88690b654966929925782924032929c59b053248347e59244a39f494c8138599069a017481b80990f4a1e8c3ff884b10461f3c1c691cf096a3e928e7c05d010201ec7f78f0b02be473a92ac79d0131494e81380351ee240dc2cc834d00ba4744430889b10360e3425a813b1f4949460f981e90619493e1a58149206e3dc425a8489071a0da48e0881ca49b06d40a6900ca497212c3e7523f904248fc2d6524983ee032c1f9841f203200e41b35247802a007c2b6903b0ae207dc80c841f019549162b685b2a4871bfc2af863ca48348f42d9523f9096219a91ecfaf10c148ee21a903ca47300d409d8f70a46f0d2c2bd9235890e0da2075c79f113a1ecc09c813b01d63dc4245803504ce03fa919c75d20853f068428f0a89af0d541e58fc089ab135427e84d6a46302148f6522f88ea134a916c6872457163c2b45229828e3dc2913c48906d1489690d8124a30b0d4c8c2522380c204940018098a4430a8c906521f806e00cc759521d869a0e34091921ba3e2207a90cc5a309760e3290bd1d100ca485643380992427212c3d142cb80f20e5a164c2c906020b2a908c5830e221712907c067014e004a7a6c15d1e9948360af9202a41718e431e87790edd48260af81b3033a481e7e78098a407166c036819ea4031a1c38286fca3fb0d541c851f982be03b414c819f024a47d63e691f190ea1eea14ac07f07290a4614a82fb052147be04281a8a3d7043428e84a4a3c7155436f885b113a223a5dec313061e0c445de51e189f613d419b876e89371bb424d46d38b2e15bc34285ad10c2226c44686e08d9b059402881868c331b4c2ac86cc8c2b18642ab8614a3bf1c8c28b80b91df617940f1880d914e1f6643f87d88fbb20343ee51d18b3216ca8e7c0d1033947363809042a35b164c0c7517d893214228bcc6870d95434e343858f0d95432e19a82c2a18f162c20f8618a18b084c392917ca1871ffc43450818b32166c840417b82ba00f40ed817aa177046414750998156035284bc0ab0195425639487270efd423634386ce9133435486b864121a5073606c81cd015608123f7c8990fdd422e37d86f905821342844c2b509a1421e23b86929107227444150858156035a841c169039a00ba83ecfc9013541e614d819ea0ef082431c5073804615a2836c227048941ae05280d8a0bf0d34038838c9fb71f0c443c875110d3f4e126830c9fa3059c2b44fcfa3021e727e6c89d0f3d3f2e8c088609f93206c44d879c9e33008478c4fc787820e9c66a4fc59b72098c6a04fc1809a0e0a7dfc05707053eee17b8801115e1fe27dcc15d236e05fa7dbc32b067d3ed618987348e6714443994fb186960d9a7d7c89b10353eb614d8b6a9ef3) (q (ReplayFast.packedGroup 6 0x490c0d0862b052e1d3437d52a3a06e4afc80c815f21320824113903d0b42068414b82e504b605240a18f711f4a03b424480fea49f0ae4903808f0116409c7f785a71ff606cc80681431f4a493c80c85852562170293cc0ed024949de07680fea40f0ae40478d6d02ce069c0d483351ff6493410b903d240e4afc80c9037254649e415b9276a4f341042ce8d6d24f20aa493bd277061949e67d29041096e0a5c163824d04aa4adc40b88111096227444a883d0dc6138c3429278a56f0d2c91b836924f340fc2419278a547059c0d38217035235b415e927783e64aa4123520782ce069c93b902685730ae402f80071e16421475942b98572410495b8fef2546487c9628fa5240e16940af819f0536050c80652a3a56e3fbc95190270572410494490851e163fec90385a502be0674104820d207a4b3632d8244a58b16940af82a3240e067a95bd2a3204e4adc944c35525114ade96192b71d654b0e06f8ffb25773ecc78552b7a546409c04c92bf20320d2c3cf889d206e20441b48489255d4a8e9518035243e4abe0a88f70a5470ae403292a30131492e9258820a54741043d2929b8ffe208c9199036a52f17042e3858507b90ae694f82b8a4d3018c04c508d902222743cf80988c4f107c1c042bb80c2026215cc2b91fde189c813908d05763fea846c3551ada00c401c921f203216141e4839707021304263854f883a103c28442bba06e018c15d926920190aee81b806301321e7c3d1889d109620443e787f70576018c0af819f05b2153c2d0825b207a423432d901924db1614936528980724a22934d2970131189e15c8fef00c640ec81b8ffb0c4e49a293dc149013200d47b8526980c60264001926924df48e47d252698b4e018c25a921c8c4f1e8c934884b052e189a7e6c20901b10ae66b68167246a409c81b81a703524afc15c82c120323e941a5803900c202643cf889d1022423491b8369207e120c7fd85830d0e1b2418f91c8850722744089236815b40e40568fcd050649bc961903aa4df0a0c7e68575207e1c4481b900d03663fbc96292a2850715ac7fd8283257e170480c86670aee40ea141c2831f9a4aec7f78ffb03664034813904100c6152c2a2903724c2208440d884b11361f3c3ce926f25524ada937d04100c60a8c7d28095006a49ae09f8f7085073f3495d8fef1ff606cc80680630ad615242a2929f0b8a40ec2ba8577207e40641e49037204e4abc90084ad071a0b9440d828311363dc43ce803501293f36937903b1f9a49ac813927b0ad6170c1e4904320321c342bd903ea4d749ac91f8fcca4e31b942b4526f9f9a15d4960523380ca498215ec2b9057a0c327e6cfcd0ad64a6a7e6d03b0aee40641a98fcd204e019481d8575207e40dc04d87a50ffe208c93090410d0e15242a287a50f461ffc42588230f9e0e3493884ad096a48cc7f740ada07249bc05652c98792170a937d26f25924b0e9618fbea573018495c52a58b464a92961c58103663fbc7fd8167034e199c10f85c31e16017c81b92a1204e0f249619018a5971ffc44b52c9a53e49ba95bc1a10412091295ac89d10b61552937d2b524de4ada444c889102d4b1e44d888ca4df49bc95a9037258b059c0d38ffb043e3c2c02f92c320f64062961c039012a1e7c44e8811246e4b0681f870d20850e661aa870b201a06cc7f7816703521bbc1cc52b5a4de40dc95f901900724aec7f78063258217042c192b5207d4b069548ffaa5774aec81b52bf87924af62c285c4a577059c0d38ffb043e3c2c02f92ab0b0a160c80c903f257300e495ad23702b20252937d027256a49ba95bcfef03663efa95ad2a11f7d49be81392a324de4032956d2a90b8d4a9e24f82830d9d49be81d90371ff6019495692a71fde169c957815f00ca49bc04a921f256200e42e092b38b0a4062958c65b207a10d47e0526f869a1e7c3d2889d0ffe216c411924324de0e32957c29700ca4a947d282b5255b4104930881b11361e7404a80392032161495552a580ca0d3425a92a507194aae95485c0a487156434185c10aaa196c92152a98ce2410a953c065069a059c00581a91f4a0a5c1599041243212ec952c81b103e226c43a879d0f7602540018124a547409c950c1b31fde48d67fd80eb82ce49dc0d340ada07202b495080ea9f7f4a2c8064fbd9f7a0f2480c834b007248d27dec355072e3ef42418fbea54340dc94f809b0f3e2274408858124f6170c1e490190072410c1a58369090e1c3481f529fa4f616042e0529d82be018c83cc5a520f14a4e14b81a8813b1744309409b8136000404e526d879216fa83ec2b3035117261a5803906d103ae0569039204e0d3403292931fde169c2e4926d0e161c0c806903f24c63e9404d87a50f461ffc42588230f9e0e3493a84ad052e03ac81b46db8ba218e2313c7cf24e9172681385a700ca0d3494f900d0b9200d47b8903720fa12d494c45c98b4e057c032834d012e1e7c3d287a3113a1ffc425885b10461f3c1c69275033a082494e90410db615542e48626a53b169c0af819d04120d3494e529fa04e169c03292631f4a48e42d3815f00ca0d3404b879f0f4a1e8c44e87ff1096216c41187cf24ea067414d8209253d4a4e81c92a1204e019481b809b0f4a1ffc411926125254a8681c8167204e0194056903701361e943ff882303524984820834d0b02) (ReplayFast.packedGroup 6 0x1f3c94790428f6706cc14c815f24c6067c06f87c91d66226c3ce916e81df022c81c80ef029a1eca91fc0ed0912010c07f52258916138a3d9d0390f66022a44ac31d06191ed634386f88f67409c9128fef0b4e390c07787b30e161c4481b9041207e48cc25986851042212c44a86e305461ed23d9c0ef028648947f780ef00ba3e9472190270b4e0d3481b84b5071a207c43a87bb103a22743d981491ee200d40768125052e0b9412d80faa44b03bc040807d1f4a390c81392250e161c4481b9041207e12d4919881b113620ec271848b2519489694b8f0aa3d300d40769225012903be81380ef00ee3fbc2d3900d00ea3e9414c834d00ba47a27dfc4b51f7d48963ce889b0f72048a077ce43201a409c9128081026204bc7f781b3206e03bc820923f201a390c0d9903701de410437e8687027640fc8068f710522099c57152259c864034813805d1f4a489481b814f096a3efc93e8fee9f7f0d347df527d9c8601f478580df24f948968138fa51c86403402e92251fde01f478590372516410491f9297a04e4a5c7fd929b8cb648ea948c31f05153efe0d98fbea5170a7495252898b0a160c80c92b9207d48960d985a724c53efe2d38fbf056f0a6493a408ba072022c7219285056d12ae39e9042856f022c7219039029a05048069027056e3e942559037096a01bc1eb924f203112ae14b829909550ade15b806f0146006c026804920323dc491290371fde12d40d4829724694a161aa83d107294a0e0b391eea4ef41e434286e325961f42937c6ef059112ae7c08fee894f129c27b84aa81df01c4077524fa45248d60768489024a138c3de87ff1081489680682990b4e01bc1a691e9a06e12d41c6881f10ea1eec09280ed245146ee37784d49f830d4c1c14fbfa4960e322a5c5570c710e6628184ff099d0ae6183822e856f05047d240eb87ae4af2056c043091203b41b48125101e023e44d87b8811740e405680eb011e15ac04582b90e2240fc2ba857b207640641e48fbf1ff5022e0759289011e152c2a2900d01163acc00380df25863c2c7f781b32412026410487a310961f3c7de819f1f4a0a5c43b821da3d20352045d00d057203ac1aa808f1ada0adc04581b31fde3fec0b383991ef647bc10e9037244a0a5c82085470a8a12dc37188970ffe1ef409280ed255d0ade15c80eb25120d54047854b0a8a0adc7f7806301321e8c42587cf20f2067c82088770e060e5c81f83c90af6406215bc2b901d64a2404785470a8a46ec7d282b71f82026215bd2352082059c1aa85470a8a35b43d287ff112e3fec7bd81a9043a0a5c15b92510dc612b41cb85bd048d48d60b382c123dd46ee944806101321e943ff88972376410414e86e3096e40da8ddc79f113a20440b39037250647ba7e0c05f1f813ef62a58545111b0a640cf40eb85724a2c80690272542403481b9027011e151c2a2888d01d64102446d23f0571189e1a980530c4d0ae615c8ffa90df082406d42b9811e15ac95540efa4c2492c83c40eb80ca498425988211036212c44d88950f3a1b8c04c829d24dd023e15c928b10de0ae46b6900d03663fbc7fd816725863dec0d48eb3043a03ac813835501de21bc8068ffb03663fbc926903d0572023c0759027073241042ce8167035240dc14b8fa5096e4b0434286e3111e223444e889b102220ec7de4fbf8cce170a437c2b91ff646ec4378fbea377018c02f92bb1fdd21be437902725120ae404c87a310961f3c8dd904120f23fbc96192351d6541e60af9078a46b0ae44379027251202648dd90410f3a226c3dc83551ff635b40b381a91ef60a5c19a9037250a48967d280ef856e494412385bd01dd46ee3d287ff10821e7c44e881125121c0c81b903f1f7b3ef491b92b290df0ae4032923f208248d44378feea2df026401a92ae90ef0a6c14c9291208121be14d922524e91ed60a18fa486cf2044244889d107a139a15cc2b90116023c3da8eb301be4b0c7fd8f0b1fde057c0d9900d23764afc80c9037069621dc14b886f208216949278209044e068481e87cb22de22742e088110cce0d9c1ff903aa49f0d2c122866720760ffc1b391bf249d21be0d9900d02be4a7c940903b102e0ffc425886f0f9e493c10482270342168481e524f848a08f431f865b03ae40f4903c5cb0bd546ee3da8eb31ff60ae49618fef036640340af808f0116409c2d3924f052e481c82091bb04120684912d29b0fa1481e0d9900d253e4894903524f869a0b9412d8149028640dc7b88fa5096a03b41c6881d113a1ecc07d52258412169c1a6815f052e0ad40d08fa50fa21ffc411838d096a40da903c23d240e0b9443b831b029240641028353060e05a40e7922d0525481e2d3834d052e0ad47d28149206e3dc425a80ed244a0e323dac2b9011e022c9038fef036640347fd924f0f6a49da8b7c34b0b06160481f903b0d0a48dc2e5916ea4ef40dc7f790410b4a4afc80c834b02be21dc14b91bb041206843e5889d10220da4244928ca3774aa4122487786960b9412d8149028640dc7b88fa501da12248dd47b58572493c95f90190696481c7f78ffb03664034047808b1ada4a7c81d90372502205c40a884b10ea21743e788770f6a4a8c78592430b82091c2c1903f090e4ac4172825b0292050c7b892771f494ac615582af24a1490e0af863f0cb640f42d0820d0b96)))) (q (q (ReplayFast.packedGroup 6 0x16d431f84ad1082489481f9245207612ac759815f0f46212c3e7819d041215243cf889d0f1600d40768013241e0294785807f01a91d061c181ab056a12b481b92391c851b861a58571244d132601c809883570ad42568ffb1c86003c1c184c900ba018c030805f1fde3e947858167099a087c82081ab052e3c743ff87a50136001c84c8eb28993132409d900d0706003c81b82b51c863e947bf90410dc20e3c0428fef10ee2e2c3778b6a8dc30ad40079037201a0e0c7218fa51efe410437084c1098e13241aa8ffb1ada1f2440d85450b2a166c2db903d1fde18fc11081ab0dde1bdc31b85d50ba60af428490430e821df240dc00f0fee40e480c47c99c86219c42587a30132054490f46e1a01a059c7f7887712ce1bbc4a444c9a01a0e0c81b8e43001e0ad42568ffb1ee2430c3d287a30ffe212c4208869112e1f3c912903f029e133426480832082165c83c8f1d0b6649142da8fef052e151c81d863f02ce06ac37087b720861cf43c04383a06e390c00782b5095a16a481383e3069a1664032838d0fee208440d90191096226c433879d0b66491404c856b2076189c90f42b5870645bc09f916f1c8640dc15a90411ee21f24813808323a912ae25590c68f9301949308fc921850ad68b7838324d60e0c8b782b51c86003c3e4902701064804005903f1fde15bc2cd806324bd1f2601a800f00ca485c861856f249240fc3e48feea2df3e941c1916f1fde390c030927b001e166c3d287a30ffe212c43487cf0b6648842b79041239a40fa8b7d0370706003c2d4916f204e0f8c25a8b84a39b003c3e48fef0f46212c3e7920d052e4802447c34d111d1f26159920087071f2409d83828fef00e490a8f4a8707390c1c18fef00c6003c2cd900d1ee2430c3d1884b0f9e41e43fb90408dc3059c11085d1035618dc14b874d0dc1431e0fb90c68f93390c806800f1ff63e9403083831fde166c44692530fa21f2481d87ff113621a43ce85b5013218fc90f81f7048d3dfe25b922287070e0c7bf47f78f46212c3fb87a50ffe21a400785b3248a15ac2b7903b207e1a1c82187010e7a1bf48e786caa2fb12748be503980ae003c2d992450ad615bc81d903f0d0e127c91683850bea47343644f7fa06e390c00785a9204e0f8c032921d1f4a3dfc82092651fde40e4924c15f001e16643d287a30ffe212c43487cf248a16d40ce903b0c7e08249244f7f80ca003c2cc92610966208440d89bf1096226c433879d107616cc7a5809909c615ac80c80311efd4996040816724c948768139037096a4872911c29d24463c762cb8f1ca4cf123c1b4c34b06d1498e0af819e911b057c2cd888ca43b003c2cc834d1c8601941c6881b11361e7404c80032439492631186db2079491e3ae86f8a487037c04b50819ff6390c007801f248e492484051cf852e473a78ec869112e3c7291cc00f0786059c8f782b1052e48e47d292238ffe1e943de9222a473225c434800f052e0acc82085971e39464e2b791d08563059c158516f82ce47bc1599041096e499a861c035013140e691c8098911f12d41c6487380c621cc0b38fee90e7018c0308fef1f4a0ac615891ee8927124c9398834902f1a1c2c792a6870702148ea42aba3564742045c7a5218616c2008d0c30f49003e40b808b07360d54447838320720aac388903f0e16410434288730b4a40dc03684b705461b8c44b87ff0f7a49e47b8800f0296390a007cffb070640e4155870b208221cc15185a500da1c4481f8685206e12dc37188970ffe1ef4045839b0772406409285850022170c32d8667207a40ec2ba800e911f464c7d2439786aa020c266839690e7205c1aa808b073621cc7f7439580da47e21c8c51909490e0e40b808b07360d541c1807907290e0e4478fef201a205c1aa808b073640e47218063036645bc00a80831f4a0a641c890410b4a40dc25b83b9248647e480c903f1ee2161424f8382872345bc011801524c6390c81c881706aa022c1cd8d6d206e0ee480c858507060e0428c83910982131c373850907d615a21c8c81706aa022c1cd8390a4c7390c045903924c6161480c83b9206d498e81c808b07361712921c1b300c6169493b516f902e022c76fc39b23d9223e40b835501160e6c439c085072921ae2958ede801f1674007485d8cb6170a40bc81710ba390c81380731e16022c1cd9039206e0e7c80c8ffb0b0a4a6c2e1485da04e022c1d6903690b722744354817a04e022c1cd9037075a0e7c72190190ff3013405147b38af6123c35242af83660a6c7a490788557022c1cd9039255a3fea093d1f9245103be45787f905ed003e2e586e3111e225c44e87ff10b61ef42aa800f0249022e81c808b00ba03bc04280831fde3e943d982ab0e161c4481b9041207e0a8c2d284b70d0a1b8c44b87ff0f7a049a155c7b300fe3c2c03c8e4301063e940428fef00ba40dc7fd92bf20324ab41c782ab20820a8c25b92ab069615ac056928c85570d2c1558667207615dc94088171022227442587cb10e6217492142ab9ada17042ac92890dfa037c15582af1d66494412347b3810a3fbc03f8f0b00f2390c0418fa500ba009480687b3252a0a640d9815f033e1f243e6889b10ea1e743dd8099244600e4256901907920e423d9cfef201a06cc7d282991ff61ecc2d285a1208240f432d926d203200e404c87a31096) (ReplayFast.packedGroup 6 0xa640da856f033d40be8079045036a3fc27f7c49f230903ae00780eb0ca30b2c78483a51e1903ae3fc8079004601347f785851f820e0428c8353205e03ac2e18651084e140c2e985690d5640de0a384a4a05f409c0075019a0323fe237ec5190b0a0d4c37e84a50a0611dc21386510ba21b6c31a8569067205a411746fd8b0a1a1c38185bf0dfa1be4316833710aa05ac1615027885e10c48175019874a3ff27f7c00f1fde01e4721500d87da02d27fdcd6b0a11004e8f880129fdf003c4598e429f7f0a6414d8faa9f7b0fe47d84fa58f0e203a7bfd1ab1e693dc679a85710086218c8e083689e9b189c8164f358ae216c2793d24b11193c761fc8f629e3712241338bfe9e230a5c37f4f0b885e10b47884e439c8640a41d390449df71f240ce4eef9ffe06d47f34edf9dbe40a41ce901a9dbf0ec41d290169d67471c0094e43877a0e9481540dd80f603726b6c0632411259e1d79216915f1c8c77746df8b361b7a157c063055d228e0388fbe913b06d4929489b8632477a44bc72d0a11224e18c91908e830d4c3a0487f80fa028a43ac3ab2325217e0368fbc90ab0d4c91642b780e20ada0a9c15d02a5214e3918efa90971c9c79a484988823c9a39dc7230e7505e60ae817882ff05740bf417782ba05da0bec15d02f90d8e1a5836286cb0d2c1b2436b86960daa423c2d1230d06860af81a08333057c0cc438d869a0e320cec15f0339066e0af819a8eab1c943aa475b8e4a1d6a3abc7250ead1d4e39287528e6f1c8c39b47398e461ce23acc7250eb1206e1db881a8ff721543fd482b90aa214a3ffc85510551e963ff87a49043212c41047ab90961eaa414c87f1051209643f88248fa721fc3e947af90fe1eba3c8c8a30f210bde45182f6904f228c4134843915e210a3f5c8af0fd5211643a88928f4f22743d3478791361e1a2aac85f0aa913ce42484f29087210c27947fb908e13ca3c8c84509e50bde3fd82f680271e4400947878f0e004a446c07124e90b2e1aa82ca90ef0eb4919429586aa0a52439c165235915e6395908682f715e40bd47498e4e1d22434c1bb1e9908a603e82288d271cac34941d582d207523b5c7290ed51dbe394876e8ee31ca43b841a582ce06921f8c35707e1063e0b2818e831b05940c6418982ca06220c5c16503150dfe1a9837e870b0d4c1c245d78e5a175a3a3c7270e8d1d1639387448e871c9c3a1425982d60962240c3590901061e0b281868e971c9c3a5438186a60e021bec35306f9002e040800a90b30cdc78d484186a62162408c51f23351e8e7f690170b36069a035c06b00e23c023a0c4150701029618383030589003e0528141001d1cfe31f8634834f0edc39f419f8b36057c13e819e801f3e940d380a5001e019c7858ffb040f01dc7d941a78f46029400780770e823b7c0d3420184020bf410347fd8dde1c6a3e8c3cb23d9003e3d1800e8dc348dc8d884e689af19042d6439389e60bdc3fe8846857b01b40af927923ea480a0fac3b70dc1049e1aa84ad0725003e0528fa51fde01b43a0800f0b3640340d381b50736049c1aa81f50149069e81b8fa50e820d54052800f201a069c7f7815f0b3606d414c92030fa21ffc42088691e9616cc80c856b0796135c24184e303eb12b416541a7814a1d0403c91ed1ff6059c3a080a523de0a5c81b8fa507964064439800f0ae2059c3a080a500f2069c110903d0b2a085c8f790371ada0af40fa85ad1022218a0fac00f0c7e190481d81f5048d21ce82084b7249d204644e8811103648a241ac07923d9206e02186e08c4f162c3134817866a463a3fec8550ff91fde03b84968f931ffc3e847bd836a22323a0c0a5028e1d023ddc01701b11ee67e585b08e831d043d1c14d01491e2e29987b68e833dc400790270b32403481b87a31fde06d43c587408f47409c007903707563dc42cc834d014a059c03b878b1f4a12d41c6881f10ea1eec94992788f17050405247419f4a12d48fc473f80863d2c8d586e08dbf06d483c827d9f9616ca052c00f1c8602940df900d04fa0194439902689570f948f6427d8dbe0294721800f037e40340db8fef0956021424b9041206e0ac47d284b707863fec0b3859723de0a5c6b681a924f248d43de90190ffe210444b922509c61b8c81f84830d06163c13e86d10e7e410a255c00f1c8602940df900d02863e9425586df9ee2003c72180a5037e495a0d4c1670352069c15491c88957003c7219027014a06dc7f78167037e40347fd84ab00fa3c2c36f904105660694110923a8dbf003c72180a5036e3fbc03e8f0b002a0ebc1a69219097620748f4889d01be20448408eb28957390c076800f204e0ebc1a680a5036e3fbc0b381bf201a125c82092190976207c43a87bb2526049224bc16720f90296721800f24b202921c1c491056b213c0d5c8a31069029672187411fde018c0d580a51ee24a640528f711c8640dc0d587411fde003c2cd8ffb0fee406415a85b30b6a49142b7863f207640fc255921f01321e8c42587cf244241043828816856b390c15a84ad10c2219c44d884b0f721e8c04c8003024502967219037056a06ac1c187411fde003c2cd84ad21861e943ff884110d2225c91285b30b6a40fc2a3863f014a3e9426690410dbe1d3424b9042814b3fec7219037056a0e0c3a08fef001e166c3fb901921861e943ff88690b66)) (q (ReplayFast.packedGroup 6 0x1cc1e780a29dd716647754f0d843e0352784c0ab00e6035a775ceeb1e0f3ebc4478f0182823f92775c57110c24742770cedd09ce18fc322916120da43aa75ad12b22ae3ad47ad80690b3605348848f1b034e0a647cc813d1fc93ad60da87ed829a4422153c59b036e067212fc79f0f3a1f048c0817d1ef20674931831504be071419782f70fda0a9a215c063036e430a212c42509f210aa1b2c04306c90aae2b882ab1ddd139e7bf8eee81d7218c8e084451ec501ae035807709ce03ac8ea8f0881d7139c03580eb1e1a0d3403b839b1f020a5c0a381411dc23bac03784b524f247c440f888f0a8a16640568f0f07ae3c1a447c06f111d3ac635485689d5b1a1491b86e3108a2052755c53d14731e444274787849a0a2a273c4e70f0d15e612a85788f0f28e43c38ff89d4b074c2b44a89a35616da51cc06b00ee003c92691d5204d1f3643185ac893f127c1c2478780d601dc8ea46fd903607a68d585ac80d707a40358f028ca31afc25041e989ce03ac007806b029a05040a381e907a23fe20f4c42f1fce26d4034839b1ffa3fe41e586fd0ca23ffa067c3f71ec501ae075839b019e0f441eb81e91e023c347848f0700d6169c0a08eeb096a0e3440f91e70f0d1f2624484e28f0f051c27184891dc107a607580cf07a2003c51c84e703d10d96244836489cf10bc00741e981d6033c1e883d7202e40a41cd84e702823e8c034814d028e402c7b78299246a3aac81a86710e0e1e0c123824506721d740f4823889cf03ac06783d107ae405c814839b001e3ac4034815f0282051c7d187871edd033e27380cf1e191e8e19b830c819f139c0678ead001d139e06780eb0736139c7808f0f1e121e8c03581411dd612d41c688230f921ef43e640fda4c212cc07e44e7819e003c2738a39885e3fb2273c14d019e003c273842f205523062b686470b59139e06787a301d60f6c1a9839b001e05040a3842f204e402c7b790391f4606d42c78299072a3d347d58eab0ba23a9434388c10ad103f640f91e709c9033e0678ff301d60f2c7f58ff101fa051c7b340fd8086206c2448815238e05047cd80ed01f9033e07583cb019e3c3c7868f0709ce1f360a68f0489cf166c0da8f4b034e21847709181027a3bac090c06d0f79033e0a680eb0796033c3e6902f001e0e6c0a08a39028e40447d4829900d23dcc0768043091248d475a8f6109ce2a2422c83650242203a7b0c0691076048604781209513122402180ed2372413c91b836906ca412c2bb84570e0241243358a888f0f010c05383f90f0d28e607580cf079640bc3e68141036a051c7cf8f6b01da010c40d848923710d9e1b3881a8f9b40740da9008819f05340674787869603b42448787101e0d9237ec6fd203a41347d48eb51ee60a8c91a46fd8b361bf42b881a7033e3d841518f748dfb3e848118f6d054612dc15e40cf80d203ac1e5839b019e4114807901b053205047d340cf81d601a40af83cb0736003c37e814114721944808901d1f520d2c14c81471ee603b402184890f9a066442f80cf1f4a0da23e6c7cd23e2048251cc069147a19440a3901d1ee6122451c84a70e02413a328c59b203221848c081470b3619443de8fa1034e3d8237ec06907960e6c37e9013209a408c2cd8f1b034e3efc09e8f748dfb0f2c1cd81410dfa0b2415184b716d9406e78d901aa03316cc2db856f0ae21914810901f204a1a1c38092469f5701a40cf92631e9a15bc8c08861085e16dc818863f218e1cf481a4f4d80d2067c2b6842f20591946808859b0ca13c768d883629e3715c40cf4f0b8ade16ca777c03f1e393b7e2bd83689d6b411425b904c9d433ff425b90048f47166c2d3902a82471c2c2e240eb8596048c075804702821e8c7758f0d1e1212d40378147029a3b847548f051e020a642d3927924360e323d1c7a3001e048c1658147029a10bc0078ff91d4221748134ea1a0163dbc81485850b06405c25382911e3640c23d1c7a300ee03ac721c04701451e8e0a682cb024603ac0a081470f463bac7708f051e1e3c04786903b1e11319625a83948f47003c3d1842f20151e8e75a842f205640a47b78fed036a22747a687a28ca340247b59011034e403a091c00f0246003c32882cb18ca003a3dac7030f6931967218585204e217480c49b59dde3fda075c0eb0282003c09189b51d423c1c7758f0d07f20b2c78484b518ca051c77084891dbe31aa4dac00f01d6048c0a082cb028e3ad47568067001e10bc80b8eb11ede0d2c01f80a707f203b42448365101e1e1c4da89b91dbf1464251850308453ab621790289d4b03847568eb11d4a3ade03b924c9d6b10bc7d14eab896a12dc81946fd9f523e7c7d08fab1f3615c403486de82470b2c76f40eb82821bf4075800f1e1a048c787858505963c24785885d1e05048e77582cb1e1201bc25a8599071a207c8f881471dc203b409146fd801e10bc7558585059601347e08381028e05340758141001e3e8c814900b204e217475a8fed0dfa0a641649033096e309275ac0770ff13abe1c0837f0b1e1292755c14d028e0b2c075804d0282003c2178fa320563ac48058f6f00ce029c076803b0a923fb4754c077014516de2db85450b693a967548eb71d563a947578eb5207706d414c84b5057915260af82990f7a06d40cf87cb0a921e3281ccfa32056402c7f6903100ce) (q (ReplayFast.packedGroup 6 0x6e42bf90a321d6442420b81a91eb607cc02f8fbf22a2038c04a879f23823db48ab427ba256004c74c83b922ad0686875822322be00c400a801700263a6413d90a3035e06cc828910900b201548958f991fe209ec8518365227a16840098e9900c6455c21a80951eb61e7c3ce91c1230248dc8b187110502036410481a1052e0b927f8c0131d32005400b80df01ae3d6a790c1431fc90d960098e9906ca039406f91511eb63c361e6829486cb004c74c8063012a1e7c8e091f322a20fe41b2915684f7105c7ad8435203244f2111c031002a005c0098e99036e06f485190eb20a2016402a805122563e6476e8223227a10d47868f5a844715c40098e99077606f482890eb037e44240db90a31c3e3fc47ad81a900be037c0f6827b012a06243cf85912382499c8b141f9a2c2004c74c8e1f03f23b741118f2120a240848af81b7037e0ebc851910921d6407489e50219e4241442c390eb203f455c1cd80131d320efc78391509e43004c74c839b035e428c7909017a46244f2790c0131d320eb48ab422380263a640198e1f1e4244f41118f5b00be037c04a879f0f4e405c8af81b7037e06f4851910921d6414480ec0850352406e0f6827b030d405e0098e9901be029c80b9051035e428c0429019886247cc8a8501780263a6401985870316075c05e83f3201244ac1fc9151079a170c33990eaa0130f241c0422380263a640198ff122be088c8759151082e039485181af00c606cc82880952212161c3cf818d23820a048b1900920271c4c8b35009a57e44ac91b91569fe301fc0098e99036e428c7d9cfb321d53c860098e99085a454421a8f5b0446457c0db90a3082e43aa138c18d031609ec0f3830c8447004c74c8e1f21d6105c85181af036641448848587031a062c0f681e704e20c341118f2083f345840098e991c3e07e482881af0372428c8759109082e3d6c7f881f30352021478d4f6b80263a641cd83a907463daa7f8c0131d3207e482890eb037a457c7f6c2471fd719c48b34fbf8ce6091a0fcc0131d323fac88481f9214606dc7df4feb80263a640df8fbfa1d6457c7d5c1ef1ee907e670f90eb03f207bc0c586cd0aae09c40d491c9003e06940ea82ad061907e613d81f89f530fe45c04fa780da0a649314fa58b2206327d1c045074205f48fd91d09f4313d42694f9f863646727cdc11322f53dfe09680f68a93012c03b85489eeb161c0c54f73808a15fc7b682631edf20643cb817c9edb12241b44013802643aa0fcc1f9030d3dae8a8912b1ecf16143a04f61896a0e941c647ed8afe3de48db83688a93161c265cf811ef6063440b818a80cf164c0c6401389963d6c0a38f990a92428c03b801307361fb43fc80a32256012c02390511dba05740539157076e0e7c8af913d250622cc115813305c23f94884806704c63d82009c54921463adc8b084cb1eb6004c78d4f4d87b23c1e33985c28ff301341ea80a28dfb164c0c540138a92428c75b916100ee051c7cc80131dba011c05183cb07a20f3c895915722be45442ca86450ae21bf2009c54921464a0c14b8077028e3e642658f5b014e00ec3f683cf1166028c256804d009604cc89590511fca0d2c0ae806701da004c09247ed8a92428c75b916109963d6c21891508aa707bc0c54549828215248af8fe50aa644f403c92848aa7051c7cc91570ff2132c7ad80690b4e223c25a881f23e249e414c87ec8a93455c3fc81471f32132c2cd8549036a06c488490511dca012c8b1848b0aa644f40a28fe51d6b223c25a87938f26207a2a9c07901460f2c75a45498b36455c3fc84cb1eb601a40a38f991e0e414402585532212069c8958593031607bc76e80a7007605047f280ed0a91154e2658f5b028e3e643fc8f0720a2012c2cd915700d2057c7729163091615bc0d385b32256218c2c98883031606340f7825b1dba1a94053803b0aa61e3407681451fc93c1e2cd8069008215cc783815303ae3d344309181033a082411e4f4d8b6218fc1234f078b361efc3e0918110c606742d882091e0318fc12247f98736455c780915f07560edc89e912b00f21fe2780d1571e0e45441cd84cb1eb601a40af81471f3219cc7a6912b073e44f403c80a30b86012c023858320a23b748b18269014e3c047b0c043069603b4759923e9e9b0e6c2658f5b0b0a319442e807922c23c6e21a913c9e0f0e6c8ab83a5106a44f2775c65f22cd256e03c83d10145132e7b3807312b63c1c8958c6522be013405183cb227a455c775839b02823f9403784b5111e207c8f89279052e053488481b50996428a783c7ed12b63d348288f0722be06d478d4f0780963d841cd841707a20f642c390a322ae44f48a8818b0b4e07bc76e83f91e0e3d9e0a38f989e0f0d94783880e9ec3256c03980a3009641440a691091e9b06b478dc41721453b868e387c292b701cc8ab81471f32256c8af8c652256010c770804b20a215fc0a6910904c605f43e191c7247e3c02770c07301460e6c7704c65809a0f5c051495b82823bac8ab81471f32069c8958073009a028c1e5913d069a0e6c7848edd00763f9426a80ed111e01bc25a8c65103a256c851878d043e41aa770c0731dc2457c20b90a301460f4489e915718cb169c0a68141028e44247f28c651f313b867758ee122ad3bae2cd820721453b867848eeb1dc24542775ceeb227a) (ReplayFast.packedGroup 6 0xc601890ea8353164c02c83848137200c1a0408b8b320ebc01b8573011500c600380131d32387c11080311ef6069400f80150136196c8af81bf037a442482882ad0552406c18681e70baa075204dc0070442152c00382211ef600540d280131d32387c04d915f037e06f48849051055a0aa4138409b80263a640038e1f0b82404c88481b920a2062c0c681ed03ce093418683370c7500c6003822100624b348af40319eb6004c74c803101360e6c1d790168137004c74c805f024e3b7404d9051015700dc04c409b80263a640f780510316164c264912a8063001c1108f5b1c3e00c48288f7b034a0054042913d085e4544330878f0c720cdc2ab85d5031606340f68fd2809f157c2ab86ce80631e7c3e080131d3200dc0a981d70ae6484c433800704423dec042913d075e16642d8863f047d001e018915f22c2013c810809b20a215cc2ca85b3204202ac76e804f00263a644339213000e004c74c804f01563b748109028824f00cc02f92428137455c0098e9922c2013c09390a300c640840558edd03523d6c04d879d230200c48af886f054d049e04d90191fca00c48af9161010216d432291511f66049c78d45b58136484c433902122c200c48af8595009e16d27d9d0191fca02047d9409ba04202ac76e804f00263a648138007800e026a813d02100263a640558edd0066013c04c5019a042004c74c80ab1dba00cc0278061013240848b0803122be1654027921310ce40648a886450b6940663ce8faf2302409c82880131d32018481091610062457c2ca9157111e44f480c8127a05e44ac1e38126a05f484c43391610062457c2ca804f1e95049e3d091e70b2601640938fc0a05b0a040c641278906408409384e2a05701647e0502980664852045c08b012d409e018915f0ae6004c74c8061204202ac76e803322c21654027925ca04746ac7d850218062457c80fc0131fd63a6280cc03122be45840098e99010a01fc851901d1eb502ae018915f00263a640558feb8786455a055d0eb00263a64055805f1eb6018c851805d1477087c84c40ab8062457c05590510ae628ec8b08595009e004c92e8e98815728ec02780131d3202ac7ad805f01323fac87540ab8156406489e4feb80a2484c4338feaa03b08341534a3b802628ec74c501980fe42127f6c3c70e813f360eb8246815745840558fcc9fd74584018915f0b2a013c0f7818b0ad616ca7e6c4351eb528ee01a81511f3102ae05580131d3201948b0803122be165402781511f32430c3ce8a3b214601f406b4031806243aa7e4c07b01ad3ef62c283d30e813eae02b8fee8e83014c3a04fa98b0a40227b5c58704fe0632790c08520f51ea613287a8946f160c38685be8447004c0498e9883f3020c8f641f38afe3ec20d4c5a10066037c0fc4031809e00c40f981a9044616147f585c28f5315f40be4223a2a23b740098e99225610941da8fa883e7455c0098e99044607cc849912a83e7004c74c80311dba00cc790804f211a06a433980131d3200c476e8033246e458c2c185c2835306a482887a903e645423d4c39b00263a640188edd00663c84027916101ca025c3cf91c1146e1ea48954a378afe3ef20f9c39b146d06a62c381a922a219cc2e181a922a207cc51bc0131d3200c476e80331e42013c8b083cd227a167c51b80df1eb6105c851925514774604437819c946f45842cf867300263a640188edd00663c8402780970f3a10d48c08f5b082e428c51d8623033906a651b912b00263a640188edd009e10fc0d44a3783e6161c0188edd009e45840098e99045645440728a350f530f24216913c845719cc1e985c283e7161c80f41cd87d6175a0d4c42501ca0fe451b403180263a640d48031006e3eac82841a9835219cc790804f22c2004c74c87a9214616840e6879d01320e6c7b5913d052a170c7ad8587041a41447e6819c839b45842d0822b221206a43398f21009e46047d3819d1fca082410682411eb607bc0f9807b03991ea61159109035219cc790804f22c2004c74c84171eb63f2404c87a1082210d489e83cd25061ea42e1829720a2160c16c826522c53f261cd8f6b0f52170c89e90510ad6160c9419163052e09940be883f907e0b62790c0131d32018c02f90a3082e3d6a770c0131d32088e80f83b9044508ae0a48f99035219cc1238f2103de41440eb80131d3200d48ab804f045603b438891630afa122c1348f791dc203fa115c0131d3201840d48673009e458411585c7227a0e6c2cf80991f92223a7e6c0131d3200dc3e7921301320e6c7b3d157077244ac0298f669ed7004c74c8f6b0746014c8954fbf841235b20d4d15122c206a47df90a3082e3f327dfd1611f7e3f362188f5a9f7f45842d080131d32442402780ab1f7e3fb480c913d00fe0f2489580391f9a35b280cc42d22c13fb67f68ff180f642127f6c19122123f941648fcf85322daa7dfc0131d320d961df91568353458470f8fed03e60d94851841703523c6e78d8f5a86cb004c74c915106ca3fb40f79051006e075c027916100c6168404c80131d32018c01b879f0f3a1f048c08f7902ee498c2be825b052e458c38882e4835302140d4436580263a641da901f0447161489541f9841a025c0d0cfcf0339013e8b080131d32387c0fc80150062088c8af902103423b740298051009e44ac8288f99035e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f048b7c0c702b5079628184ff09a507860f282e903c1459e2958b0ca2c711b42125161a14e42b41dc8e50a2bf0ed41d98e96a253448c73a83c122511fee39187faa2af0c943a351518a4640ea89ec10b052140f6188903ca25716a438d42378dd614cc3b74233846e0c0c11951098c021082875c4731085432e31890a28ff71fec39c507d8dee41f2863cc0505a2309a861c10d09451fa62f184430fd1428e19c8770a11b45a43ab50878b22062a840c1c5113503de23e80f6a0fb04cc163507b82160a2a836c0b703b941ae2c6818a8bab084c2ea843ca0a3145c39c504d8d1e049a825c58d03114126376876ea08b05bc0ef904385ea09b2820c7df042540fe2c8858d0e9540f60e281e28e77179428b873aa0770c948e148538a2e214a81cc69d0fa940ce3bc8631093540c61f48406a05f145439b502b8d721d1a04ec58901391fa6196861f0a621fa2814c1a32195409e2ff85f30ad1408619687569dbf14c476f501f862e1a7439b501b85ae0cfa80cc6210eb1405e126828ea02713fc2135009a3161cda7f7c58b1f811fee3fd88a89fd7466439b4fe5867e3ece8c587389f33187c3f44f6b894a140c21345b58b6a10027b3c11309491f5618b87d50e6d3d6e2c783809e37145c39b4f01a2ea1d62775c47901ed3b860d790609dbf187c3ac4edd91421cda74cc58d0319387e085828e9c3b1e643264e1b88ea13426b6c1930549228e1f4843c90fb18843f4486f915220ac29c47e990fa1d623f2c831086d1f8631487588fab1fa413747bd8eb220c421e478f8dba1d5a3c6c24b01dd17563f288328b6b1ffc454449d8b220622215c3f10a110f464538829080d0e4e02a818686cb161c0c442cb8912010c8d98368855b161c143c04b031509ee1e882ca84bf1ea4132883e847f01143d491b7246d03ce079802e843b169c0ce41f588e60e4a093c0f104b1034e03d821c8027166c03182a724c6092c19780d2800f001c0098127044e43aa093c0db0025034e17b87e1042500d601a90c302b207d2049c48f1dbd00c603e82868027004c74c80312146024c06981af024e015482840d38126052406941998b363d2a069d109047e004c74c8f5b00be034c895803904be025c3ce91810062428c003827b1fca0a643de819922be082496690ea84f704ec049425fa2ae001c0098e991eb643ac07191510cc2024c11f80d3225600e401890a300be02643ce9181029204ec8848fe511461ef489e915f079a11b211fc0d304f5088e07787d503c5049e04980312146004c74c81af036606dc82891091ed6457a069c0d31dba054404940d38126015c01890a31eb6004c74c80d322be06dc2cd82231fde458c2b791570786496c09342238062428c0098e9901a6457c2cd8f5b036e0e6c093879d2302017c931823f0446442211fc0312146024c14c813b1fc9088e0a4809281a73d6c06983d3047e4542069c0930b0a001c05b80571f820e0424e80d3084e05de32c85c281a7161404980570702034c89e8f5b081610bc8a840d38b0a024c02b83c91f82126406984ff23da47f404184d281a7024c2c2805707923f0424e9009000e02dc213865908d902ee028818a81273e640098e9901a6442401890a3036600d47ad805f0446151412f915101c6024c3cf879d0f8246040ce90eb04120ab412181d7017605dc82842ad9dd6001a05dc0131d323e6401a80312146034c88481b31eb6017c07180930f3e1e9c0eb81ef1dba029c05d425f844615147cc80131d32034c8848031214606cc01a8f5b00be0ab4875825f013235b43cf82090f4e1f0412181d702ee0d94828417784c605da12fc2ad044615ac1cd901f0b86457a111cf9900263a6406991090062428c0d980351eb6017c111915f04be3fac04c425f8062428c111915f04be45448758f99055a004c74c80d3221200d47ad805f0f3e1e743d387c1230221a415390510412090c0eb836583de3b7405380df0175088e12f915121d63e6415680131d32034c8848031214606cc01a8f5b04461e748c0824504120d92111c0131d32017c111809901be0e6c7b38edc86cb00c485180131d3206cc7ad805f033a06642d38299227a3f941e681f8855b001c33090ea84bf3e640098e9901a6442401890a3036600d47ad805f000e038c049921310ce097c31f90eb0cb6457c2cd83c10b61097e0098e9906ca034c88480312146004c74c81b31f3200d47ad805f01c6024c3cf825f22be4704217913d22ae3db489582a98b0a4b2212fc0131d323e6401a80312146034c88481b31eb6017c07180932426219c2cd83c10b65034e0098e991f3200d401890a31eb6017c069915f036e166c8759157078610ac3cf879d242647048c0886703ea0a9c895820904be3c042d8425f8ad615cc2b7905122c60164816422b8b2640aa069c0312146004c74c82a920a206bc01a8f5b00be034c04c822b21d5034e87580d304573b848ab40d3800e196c3ce91810f3e470401890a300263a641549051035e0b3c01a815f1eb6017c70d8e1d055a44f41a685a7085e06748a8820901a618e43c6855701da08ac12f857f22550ab68ab80131d3200d42da856b0b0a0ab22dac5c10b861c441e49163246e44aa154c0070b0e43ac32d82a88a97484c04b42ad9eda44aa154d0130b8109c63458258847f0f24217913c83ab01542c882890319) (ReplayFast.packedGroup 6 0x22042dd93148f671ecc0494881968a2b7c97c93310eba22bc319861b26220ce43948b3f256e25dc440871aa6670a341478e1d80aa062a440c3130b524af470e85e10c9221ec44088a10f362e6c39c80ff0a2a30b270ecbbf16b2113c70e80fe92ef0c4c34a86ad12ee178439a9325115615a43cd89a106520d0a4bbc97512ee15a295bd2b706721d7412682c502ce18cc35690e7925615a27b7d0072172430487381f3008a06ec7b7533186724c5c3198bcb0b761af438f5325863a467a4fdc9fb13fe15a25e5c92b124e15a2457c61b26220c4c30a846b264a113c4578bcb0bc2091c86a532f8bc22f2a992cc9325962f4a98bc2510d5a3b8a988d325262e182c2fc9310a65b1a5438d531192564c42995c73926534b24455478b8dd61e2a969c6bd25a54c9e23592e7260a0e12992c729102e0c4c97f834310062284991cb3f2643414458f531f83960c6c8d4823503fe01f40c084caa63b093c017531b8a42465270ece1d100d4c664d082d512bd4c5e19c872903960c6c29080c9231a081413a815aa62b1af438d53138c664c4619c8729261f0c6c8c6919f04a215a2986c5170bca02e442988a7105240c2985c52102b54c2605b815aa60f491c1495305a5ce005402691d507c54c0e11892f704694c0619c87290de63a968cf8ea506194bfe1948af2a5fb01447ba52fb81b64bb4798525d81b64bb492e4bdb86562f6a97cd2ef15bd4bde03e8f8097b70ca45ed40d9a0e615a401580d8a5eb094418652f386a60d541ed52b3a5660a4a978c1ef035214740ad52ef85c62d02976c0d115954bae0a083e2a5d3014c1c2468d8d1a15a2973c3e507b601e48ea51d380ee474a972c46b089e436a971c36d08414b861b7846aa5bf17845ea52dd839e18e25cdcb9b16b214542f08738a5b704640ad52d98de615a296bc0b92063111481852d5839e0732969c71f0e3216ec93852d186524662966c52125994b3e19080c904054b3619080c90292056a965c31310a6226c45582ef25931e6c1a152c5839e175a961c2cf05cd154e0288552a2ef177c22d917720a3177c82852c18226129a95ec11925714aee37492a2a5730db425352b7849a387a959c30704094ac634b92b4a55f11d495052ad840208140e58244a55705b40f052a982a20a2a953c31b0476060c952c1cb03fd4a8e3178568a30f14848c3487d866621f2435c72510d549b61e1926ca49719ac925522d8b3648b28d9c313236547ce03191f2a3f30eb48fc4035876e00d27d1c57f1f450aae1d382aa89cf0ecc2734367876e0d9a90bc6bf242d46162c79184a0330ccc80c52a18a3a3d9a26bc59509ad4a7e2b79200a4b715f492d507d866e41f294dc475218546b622091aca18b14c486251918a3e464270fc31d1c3d06660da81989ec301bc7b0408b837a022a80ec06320391fb602287ec9edb010c7b6478f86621e3a942c31f250928ee03e8a3aa4d701e493541f3808a07ca10ec071043940ee291903a831316440c4501f8a2a407a7b2c3b924fd024e02180928e770c6439d441ba3323d9213cc58d083503c613c80f0893f163c24f46fd80b21bf28abc52322ad4a6604288b290e7016443952978a1e115c29f5043a08607727ccc52b08963e6208bc11702b5485e1268119242d1e3e297878ea52b0c4419e518586fa14848c252938d7e129267eccfd0a1103fe16a82e68077029c01d80fea51f0cc4575528d8a7a4a2e3fa8756a51313d427e8f678d7e3d9a942c6b90e894a063758718a4fb015c8be8feea4f718343a45279867218c43b6441b80a207ec0c7440d881a106c2845277807215c44b352758672036a939c0370ae6259a078c0f104e10a9e03182a6a4db15c40f4927ea4d70f3c721449f80ae127a26bc56d09ad499e1eb8834a4bf01142bf8368a4bb38cc79681b71e293c0e7818f15035e38ca92dc26902f91ee63dc819c84fb09f40ce52598532067a92bc6b70e8d493e2bf924ea4ab15fc0229254a49f01149275255812609a47b750778b4e01c48c090770339494e022857f1ef141ce0129072a49f3ec48db8f78a40715c47d843c7878e480a32ac5d10caa18e28ebd1d70e71491e0289246a43b1604389921ca4971cf43be524980b241aa3d9c8890f65491e2c681fb031549161ed80a2a4871c2c2e0523b8cce488a835c1f120d540b62c8902c9e0f161c7835183a3063de291cc1af012d48d626991d4a46709fc252522d8ada06dc2d852298b5a46ac7775227810a3dea3ecc7d9100d3ace24b84d281ff3acc07f52238b02170a8fdc6eb099d0f562c5804d07aa47ea90fc1330dde0b1a90ec6630b81486e3ba8746a4331aa4349521785be0a3a46cc01d0ad1235e46c84db11ad483e243895881170194045438d80ca0e32906c5d11fa148261a9835507c1480e2c591faa403165c2d951fb88260e028fcc06523eb06e404c51f3836602628f7c7970aa947a614d8b60a3bf01948e7c0e5012947367dc8fb0a3730ffc1dd8fb09097146c18f884a8f2712cc3c9926083130a040c44a6989c229a22fec5f10bfa15a28d9c5111fc940ee3bd903a900b1dec192852322ae470c354919a8fdf1fbc40251b18e5a174c284411b82361afc25351ad8a1e40c28cdc5fb0bde15a28c9c6b10d8615a2862c1c501a20ccc31490c4a3231804214518f812203a28c3c15b1f5610928c2c58f1f56)) (q (ReplayFast.packedGroup 6 0xc74085875f1dfd25fe4018342841f1cbc1078337049a0c6c394810b17360c343bc86ed175647840ad420f8636083c316810b134225f44bf8be51e2a15a412886ad051d268606d92ed063618b45a08f151e7a0c04145828f02ca1ab40d2856913424c644af81931e2d3cf63bc831b0e52467c98b90e69e5b1af42dc871e9e2b060c35e8290841f1cbc12d874d0422083c976810b063a0dbc18983430ebf200c40388270f5e1d7a107c20f0fbe1cbc5cd47df8ef2126a107d2ed0e5e096c3a68211041e1f7a659c28b0a4230c60b68c2ba0da056a3efcbdb06260d0c08588070f5e200c413831d0ebf2c4c55984490ebe039c58f80b7261519f61cb814e887311241c48438841f083c397825b0e9a08445a087790eda1dac18084f50636042c0ad828b019207ec0f784690cf9083e97686d515962f6c107880115e60c4c19e82d51531083e54c8af30fd61f7c0c982d5041d2f8e34a8be188ea47aa5e7c50b0a2e056c0648b1e939b093c8c648a78302043c1484679a13a3f8414c9102822b04548b7441d8ef21c7217ac24d063a042c70f828b0b224c040c587b700a2229a108d2f915be2d14108841d139a4bb417a8679168216f406d823d034a3c5479681b5153119e606d823d1e490bd6394831b05ea084c2de87790e3a1c7c37286bd02164c6433c862d0ed2467c2b4467986361ca433c919f0ee2409c2b484ff258919e618d830106060a2c0b290270ad219e42eb81ef09f2056a17ac0db25da2bcc54c81a51e2e064c565420f9ada0bd41074bcb80f2053a5dfc6950e6d2eae18d81eb255127364e6836f066e09341898729063a042c70f830d05161a540e1816d0686200c3eb88a10e6e142c0ad906d156527364e68b9b86360cdc12687290216387c186828b030607ac0ad851d0d921bcc4404b938d920a3a5acd1bf0bd527362de87790dda1c724bbc23b254e4c7a20ec41d1681229e27a815a912b0c7470f810b02b60a2c06390868e770a4433fc6fd094d19de18e90ba8be3093419c8729231910761088b4525f22b7c20e867f04761de431890a309fe1e2c19c93170b7a1ca4453882915661d7c944871f0d7a19dc336930525ce0d4c1c292df0be217f483992d28cef19dc39d846513991d7e28b85e525ad19fe11d87790c62428c27f84f50f160ce498b85bd0e524a2438f86950d7a19fc18e810b233e056c39d866d260a4b9c20f83848e7719dc23289d125be175c2b4467f8e762aca20ec7790c62126c2de83390cfe19e4232841d0e3e1af45e58616883b1de4318849b0672072c981421184222d021b7c32b159509de85c821398620b545d5421186de4be456f8b450422084c13b87010dda2cfc3af824306262f6c1a18803114241443eb81a517264af45cd841d0bc21ce4285851517c20c74085815b016e40f220ecbb5083a2efa3afc2770ec21d7c380824504ee1bb41898bdb0686200c4508b3f20a206945c986ed06360c4c5ed834310062284394919f179e1ca42ec860b0bf232ca13bc313167e09dc5ed834310021f7c44a48af8626387c452c6950d7e1cd439b85d90a2a4b3c644489597b64bb406d8acb15e6188c79e821505363d7213bc24d066e0b140c892ed15960cac77f862310021f7c10a4213967e4bb406d8f5f0c462b2a108cb4515be4be41b782770eca1d7430d83130422090c44a8bdb0686201c3cc8213114a16a432481a50bc22ed45df841d16b122961898bdb0686200c45089770e35084e1898bdb068620043ef8bd317c60714068821284231d943ae861b06261ca4108889517b60d0c4008803100e20bc450879920a2229445785a90c9209140d285d917262f3e5e792ce972730ac5ef841d172522be189861b0e5208445ed8343100220bc40188a10e36229634a86bf0e6e13ac274851517c20344227843c912b0934440c2c7058a19360408f7a8ba7073c18642118636186c5f1832b1dfe20043ef8211048a06942e944198d2a1afc39b85151949084612682c5032208440e1830c84ef09dc2ad889484ef09dc12188a5167e220487642778c360c4c13b85a9048a19341228313217243cc20c8bdb034a0d0c833871910060a6c34a86bf114240bc616464d8dda2f6c0d285d30686201c3cc844f0c99174e5f18c2f175210760c982d520ad09de38f86ad0e3a1da43b3827688330c6c394824d066e4b7418642778dd60c6c394919f06261a5435f82770ad225fc8ca8eff0a16402213bc31b0e5217440e785d3061a4c9c127827709020814284841d08324b9a1b7c36f168122062f08ab286df0dbc5a28adf25f24c4444088ae99671ce4938850b2329220644093110dda1c0419c8cb2a5bf0c1c17e8ea4a5a700a40b380d704714ade1f092e107c532ce1239303179f0c1c70f48af86720c4c39487b709fa24ac45792ff0686200c4508b3f264a25dc7b7871b0b76091c2b48bcb83a64c0a4bbc6950d7e25da457c24d17963dbc45785bb0e352f2e35e86ad115f0c747524881a62224ac44088958aba155c969488186721db424d892b0e524c9493881d3048e4c0a1b7cb4515be4be4988839b115e0fcc4408785112a15ac1b78cb3179e091c95b48958f0a18cc98883390e5218445e5825119664adc10d8894a56f4b7c8764bcf8b1a16045e74f6f84a21a4a5e7c2471edd25de39a87370bc214545e74881968a2b7c97c93310eba) (q (ReplayFast.packedGroup 6 0x4cfe0238ea8a63f1464214850309512826227931e93ff282430f89fea67b4c54025828aa677020411c5339836a393a99bc5e519254cd62178f40a6630744061900c8e6b0ca419e41d983b21cd2993c5c1264b161c2c18290a64311d48ecc36d23b14c7e2248c7aa62f202c3ac4119863a3d7c08c80ba80fb08d4118807d21094c5614592f103154c462c686108d5b1af43568568a50f1cb4943530b88ea14641b684a0a5eb4814040822ea4371cac97a52059f0208ba75ec31f0d72486a719c519240938be7178e3301be038c75e41158a420c7408a530588fa1422980d16925f30c441a140bba5e202ec1455049866e4122978c28b0b220a3a3f1c11d0fc54bbe19980d10c5214c422283e90ba94b868628b44a5bb147c300874a9c9b393439c52db865a0d0a96bc1c503b94b4e37682c6a55716f438f52a987ee07ca726c4e90eb1392e0dd90609c7b392c71e81bb1c99463628284fb0945408e1ff90229fff1114073c0d101cd3b868c68fff1dc239628c6d18d036e06f47f347bd8a621ef2953c07300ee08ba814c12f20514a2606f8e50a37f397c83381af200d463671f81b11c91402618d8181201145de2b08634a167415c10690b2a2df11ec37386ad1edd44ae09e828e83870c6c0e14ea39e36397a10ac333042938ce7198ea301ca3ca2879cccf1b2a06fc6cf4e2f9c6638bc0708e54a1db36546be81b3199d3d7697680db1e4938de7ae8e4e9c6b21b42f54e319c6238d40dd8e36a1cf370470a81bb1af531f663e8ecc8fc702240a741c183822c123add0711c9e06e47fa42158c5214c410a87e30eb5421e12686ed058941b6117902f80ee3e0275fcebf1cae037c7955013890e43e22ffc5ff254d402606281fc842b18a410a4f5f8a3a4b6a7aece4703623a5a10ac0d1042935b612687d3102e1cac6b64c2f9fb61a925ecc3130e6d2eae37b877292ef1ae4109c77b22ad070697782130382042c18f852302b62f64196897717561ae489e92470e9525de10981c1063e148c40187d716821ae48ab874b12ee2aca109d2ef038230bc35c8bd91eba084a617c10b063e30ba109c10b063e148c0ad874d0f0645440fb81fb21720a2c12682129ebb07045a08f3d8c061dec9424f1b9d86037c7984d6d902e32ce3968568992f1bf41484c958d7e044c1484c7d81be39aa617c523227a056c0fd874a97d31ae43ba915697b32d040e086b922ae1dd45a24bd58bc632520e0c1c116852eb62ec81e284031814100497fa07a0c443eb897e97570d0c1888bd4975301ec039814e92ef042c18e852302b602dc2ec873d1e7922968ca8eec912b181c3a547e18c021d2217ac5310fc1070697781c084ef4c2407441c18382093470f831d02160a2c2c8827703160144559815b2596148458f41c184ee0704085831d06264bfc1a188030fae22845598853163e14840ad8b3f016e178444a41c184ee0c7408581c1065a0bd41268e1f05161a542c8831303160d0c028880302b622842858736912b1cd44bb81e085eb09dc45281c104ee0cb4085831d06260d0c400917515e62acc3c792cb163e14840ad88950186031c0b5824f0a621d5c4958b350daa00bc108c131071e13520e0c277038208445a28631049a387c18e810b0516164417a801d031510161ae8404842309dc397825b042222924d0d283047125de0b688af8d2a44f2452d2ff06260d0c40387af063a042c55992cb163e14840ad80b716262a64224918e8be313dc2818428883308ec0e583390c624c0a13bc41904ee0cb418989a084ef070411d8419065a072c18983431006228413b824d102e387c6d48695212a1cdc28b88a484ef0c4c196834310062284085823b0e9a072c39782771e2a22bc18083090be122be1898e1f115e1a5478d45f1863646348cf82510be224ac95145f1863625dc2ec8baa88330c6c189872f04b608442f8841918fa32dc0858b9b192e45dc2d58bac88331ca40e088170626106497f834288331cbc0e085f10636042c5cd8729102e096c10883131006201c45087af17b23c54990846f062631ec5d48c2f1926106416a80910a2e115445380e90e720e045edc3ff21e92f6623787850426440c58f844f08aa31ea5e7c4f5202517c60e08b450e520ce431885f112ee176497f810b06360c4c1a1880311422eae5e7873893430d0c40188a10636042c5cd93228387042c5cd41c1838607044d0824d17562b2c189832d0686200c45087d7049a0c740858e1f05161a54559816d0e6e07140ee850b26112eae1898be917b23bfc96581c51006325c3eb831d021632ca4d0cbab0381174e39685d28fa70c6c0c186bd0519070656581c103862d148628ab284ef1dfc13b41c195960c6c5ed81c306261cbc77f88011006201c3f588a10fa6042c5cd8af3163e2a6428b82d503261ce439b86951c3e44f4124816d134235b40e08c898daa44aa5dfc5bd0e3526865cd877f04263e2485c81ef25e2056c76690f90a3a123c1ff8c88841f01cc05141c3841e2efc4d0824d066e1ca4189836f0686200c3eb88a1063a042c70f830d0d2a070c39b850b02b602dc59f889315653cf6955913c9e2f17840e281de977f26845d5c24d06de0c6c1898343100622840858e1f179e2efa5cdc0c92615268610780db25da2bcc1228a9905aa3c923afc1470521083e565872f04b61d34108820f25da) (ReplayFast.packedGroup 6 0x9ce18f87270a460c34139874aa0970ee411f4b9397262842808c5830b0e0a327f9c5851f813fa6288850d189d3ede1968c1a9cb3016472c4f7f965e136c59c4f5d863e464c3a54f398a564a32143c58d050d3c6e1278f7e9e1f14442878a7685131bf4251828909413c0e0d5849097b72f6c8804ec9a266450c1d78e8086fb162c1be4e678b164ba25e9cb0917a62a72722c0791c83012c05147a38e5209343d14e3d9c8a399c72081b1037a38f2733ce45037e06d471e4e419c8206dc7f44e459c8a399c0d681b91c79399e83781af1ccd39168088ff30366391272cc31b00a6015c9594e499cb2415c83081bf1c9139667648e59036a3942764c1b7036642ba750c14d052139962c682909b7f14442878b2492f30c441898978989314442878c4898af467c98e830c94fb462c1734a6994d229f260fc69518370c4c9948bd897df31342708c3a97a70b5457b4a9195220b5455f4b9390a628a2504d081155122961958eff25f22ae23b6c5110a1e14346474687851e1a1c9788b928dcb20ac2a044bd8a4e12f2355cf391cca037c76446138d564d4224ec51b26bd0d961968b44813b455c04e91508437162430941f78a363bf43a340a9838209ac0548339048a4bea054c0a906ca2cfc3b680a91532086c60f40a99532086c5f78365064209ac394824503960c340fb80a9259a2c1456f830f05ce200c4509323168507de8ab80f103ed02a66df8b0515be0c3c17392ff1002200c3f388a1168602a4991421b95320d9459f821b0dca127485c876da59a4b92372c2e104d6126c376821b0e520d94190919f25f6072c3b3830d04a60954372868b269200ac00e93468dcb072c9ae934f0e2d086e10d8b40893b315c60d421b84d60d9412286ed0936088410d81f7029204ec164421b85c20914135849b0442412427e86ed23c21ca41b2832103960c3412a919f0592086c09d83530ab64de438c43658dca2cfc1358a99093a1db41728237064a091c54c876d17a605540a688a50dfa412c1b2818722c60f8400a91d4914b091c8df8e5f25ee3c6a3b6cbef048e42e23b3c12f03460b22372c247093a2a645f78fb7048e12741358f030e52467c59f82371e1e1db4372876f09ea091c54c81490286056c3669361156605bc59a8ea11f391b961358633048e1ca43b388a50dca1c2c4958bd326921484504476d9e1e09ac123849d1e061ca43b690a30dca1c2c27a892b26064b7c504c247153205240a6815b0d9a4dec5049283256d3c3e123849d183e2a62781ca9917de036c97681a51eba053478183651e1d12765a08a99048e0b8413586ed093a2c1456f8ab325370b5c99b449d893a0d9438b468b8b02162438b402d805a1a2a452c52311492dbe28e929a83ef0c8429181f722a12d9e5f78b6f16ce0b445bd50d58a3a128a5e9c61517a611ac64990d498fb31f47a0537b829a3b8292ec017002a035a79dc18d0042156412c4f0f834a497231cc5d30c711a368ca868d0a11315e16b8c569c6338c40df8f0e9e0b3c1479d81bd1c612366816859111b14de625186d0a6ef182435a8744a66f05bc7fb4fb785ca42e2347c68f04b10bde29880d105ed36f628d84a0985b1624368480b90161e3a5eac31305a2407c8c58fb684d709ac5a24b9b86422e6a135c1c115be2cfc58280bf861e45b2054c30f03960c840648b9b259a03e40a3810d185a092c1688bd504d636f47668e6b02da03bc05480df017e3d040d7821f0eb5045e28e8321018a045a98fc49d20961b344398393263d4cbe235800e83ef07dc0ad4bd7841a419a5eac32101922e6c0fe80f902da09aa5e9cbd317aa2f5a5ddc30f06222eea3d5c1f7048509be1898738817f00f419081d707e62e6c05f80f90f5609bc3e2857d1ef14bbe373847b099d4b3e37390269e2f2c7c55981c525dd111630292ce85ef18a42224261828e056a0efc7d705ee09840ef425d8bc20c64450825d09da1ce212ec1c506321c8c3eb82f704ba3c5a5e9cbd30bbe4cba5e9d33717a549ee191927a8d171a2c9a447ef84960ca439a87ef05494dd619186a90e8d4dce191830c8f1b0e44281851908521e3421353718b1a183a06ac029004603529b7c6eb245d4db637687728f1b0db4236432f865e1e329b5c6f7245d4da6348847d04b14c5e12a82c484db092c1364ec3865a4c5a23fc47f0d2530ce72f8ec301ca436a504c46d1412436a016c565005a0962616cc33203e30b28cbc24b05a2465a9b3c6992569495e28d9256888b0fa4222843ca6cb094c1635363889e10da9b0c1c115bd3ac628f8eb0975b1f5c5d64eb18c0e1ad43a14bab866e2eaa3a4c51f0e921d1c2fa86071d614d7e35b8742a6bb072c8ce935b83fe4d6602882178b0e0632052c2170149086e39486ed0936086c186825526921c642c1871ca6af1bbc099926f244e1352787c1b91e1d4d568ec85031e451aee35d86ab2691019e02c8066a32f0cf48cb826ca6a7160c3654c1fa1722fbe9a98bef05ae307a9a9c2d305aa2fd29a8c6bb0ad14d3e10181ff112f01447d246a7912e41ca351c35906a612822a3c6a70a8e1a8a9a6cec71cc6037c79b534b865a3b7a944c31103bd3ae675c92891e494d2631985689ea7421403f807307bd3b4e7a98ed301be3a029a3c92b005d4d160a880ba9927113c2228c92a687007c00a80caa6830c7c362851b0e95)))) (q (q (ReplayFast.packedGroup 6 0x151a34fc6e106d61a7c40a90e1110e151a370d0a71d7606b40238ea920b11a7e1cf836b102a221c2a390cd24d63b0230ec247200d17b68129055090e411a2a8c5850b721c0c3838fcd21c643c424390c0832b1604383915082e716042dd8707032a05cc8a88c3c82e7065414885850b0216ec381870702e62e3424e925b1d622e0c5aa861d170105ce38387030e1616ec2c385810b0a0a440ca875505ae405438387030e1615ac2dd85870b7216042c28291032a1d542a882d7220a05cc2c2870b0e061c1c88786e121f1154616b9105221e43e4885901516d201140b783691026205443688870d3e15442f683f308ae11bc8524755a27a301c24e925b1d622ffc5db8bfd0c3b178c8b24195852216142c085870b7615ac38587030e0e44f457e8c09032a2d8c61482d517d5065660487070e061c2c2dd85870b0216141488afd062615ac36a8c0305ae065487c910f22164054196834b0d32177c2ed815d203607cc400880f22ea45fc30e875498072dac16890f9221640542ef85e1249d065660482910e0e1c0c38585bb0b0e16042c28afd0ad60b5c85c90f9221e442c80a834b0d32177c2ed815d03e6203c8bf8c5320e2065462584ad1805314e97b9283034a3d0487e8221086a4432625c1af0b4e39ac13d90fc98131bb437787030e1616ec2c3913d15fa1b546258c0917ee3002625c5bb0dda1bbc381858515fa1b5458c832d18a6129c6254c53865a0434625cbf718d630e628a869d183530a687c910b202a177c2f08045239930565b491049807300c37786ed18f1300e61286eb18512fde196852f211a458a5f8d02f213d2e9689d839725063f8c14c909e85231c0c3858587227a0a425b4d013221d1f4e38587070b76161462542918e0616148e585b905222da45fb87070e1616ec2c38585181a1f4c5d2901322092e966068c0305aa2fc43778c1509ba449c823939b091e06b474a8f97213e2df60248ea88fa716e42dd829118062da45fb87070e061f4c16a8bf10dde398460a47d38b7216ec1488b7d18050a4638387030e1616ec2dc85810b0a454414887d3171230e416b91cb18da1a7488747d3974a1f4a625d105186a43e2610c5850b0e411c8129395077209ec7234ba58b0a1c0c8e54b7d8b0a1c2c3818c208fa71c1c381870b0b7216042c2915105221f4c5be8b9d0d3a2e945b882d1184343dc383870b220a0e7c1dc8c5c974b1bbc7308ba48fa71c1c381870b0b7616e42c0858522a20a443e98ca718961a7465a82d318421bbc6298e6189ba457265ad105073e0ee487d88351839329e38387030e1616e42c085850b76454414887d305ae441461ac39f077230d262ec7030e1616ec87d88351cd130d6735883521f91f4e3e98c4b05ae43e23e9c69d224e43dc26e82d705a6314c3778c20852316142dc85bb0e060a443e991cb194d1f4e3e98c80983b39842438e688fa7138465a42918e0e1c0c38585b918ba2ec42c3910505ae0b5460e8c35052209343e981471762091c7fe4f85873e43ec7c28487276d4ee6847839f20fd4ede1348c1097730ffc0ed8bb8a76b4e7c9d384871d3e41540dc910ea74f4e9c73a53b3a766391c0d68e6aa7671d6c73a9299073e39fa9ccd39914ce1144539539988be11646335165a73245929d8c147094d4ebe0dc9000a75b47dc1b553aba72a423c0d690fc9e3b3c74271528b8a564a2a9d4c51909413ee6022848704ca3ee29d3d025037243e27dccfb906d54e9622e846314c54296007915504ca440a829d10b20a606b485253a3a5324e8637792828dc3121c370539fa20a4e7682381b91d294e6e82381b9220946de8db836aa7334564243912ca72f3f6c2a35395a06a0e7c812441b861e178420d53938a560c4c196853f109a213c42b917511421e6c810873706821b5434a82cf0e3542ee12682dd21753ece18985e11f664be29b0c6b926c14e46225861f068e192c3cc8850a6ef17d40e64f058c0e1b043a54e319c623c12843c2df210d430e28e90c2a4e706f493952bd8d7e4af2925c70f249547e601b91f8a4b70c8c9bb42f586660bd290bc31d242d11fe020925a84af095c23f51d7806e003a009c1b70025410e18a90428ff70c4c3fd5045862a4112056c34b01593c0628891d68ca3136c58d411b8a563c0429e40f38d7e1a8c08d865101e6129a764d1371d924e3e73883b31d154e367d5828aa7170c6439b51bb826646ea33fc1130d7e19fc64a53898dfe1c6a9c3cae90f1e2c324dfd05d137e136c4dd4c9585c6325282ec4df09c2277a78dc1031e35395672a81af20b94e16295852716794e0e2c78384a70314ac515537f9676136c59846c7894a128c36380530701399e20f8e66a6fb4df45c184db17094df627084df1731396672c837ea6f344dc959ce7125663a2a9b0c31f0e954a2e945853e9e033c04426535f8a5640829aec52b065a3bda9a8c541268f10241735337804e006406552db82ca4b6a994c5230e954c8e0db8d7ca63b0cb443552fb860e09349814f5f863a3d7a976c18100b54ba61dd9118a5cb180c9a052df845607bc21241fb83f644f2946c8d308a2233a89bd28d224a0e8c89b52db82d207fa95bd28d1ce24ace1d08e78a51b0ebc1dd91129ffb42b472b81b91ff9462e288850d13d9458e18992daa203163430b4f1b88fa3c6a837c50f0a1a29ba830cbd305cd) (q (ReplayFast.packedGroup 6 0x42e2207c7070e1605cc7de9103220a01ec7ea83c721fa12d4381910f01c642e47a0841720e20dac40f91e7244a05447c443c78e0e1c2c0b983c9078e103c7de910301c60a547a0440f81123b3463e80e51e1a440a1e3c7070e1605cc044807b1faa0f249208fa907e601840b8840f22063fb41e38f0d1d9a442c7a08033014e02543cf87a7017a076c80a8f072171103e38387030e1605c40b9807b079202249208fa9087e15447e08dc10932103c30e917c893305cc0b883c90e0e1c0c385808900f649047e08fa90aa2126428c8dc10bda103430ec4c723f917b60b8842723fa47b41f586e720e5154604492411f8214648bd91fc81a7120c2458fc100ae3e2203dc1730e161c1c03d90fd07920e5a03dc7070e16499483881730e161c1c03d879d1f5e1c2c38390b906d612b40b987070e16424c881842f085a3d04886865b044e18ec37680d280f701ec15fd103212642e203dc065085e3d0403d90851d9a00cc8e74291806e48e2120c1ef0df905ce385870702e642e20cec4b509c505ce383870b21f24414381910f052239ac7b288190f4a00e40b9819d220609047ea80610132025407180e51e823b3420b9071035e4054142c1ef25f90906383870b033a440c148817104821f1c1ee4241872e43f42e1865b085a44320cec1710ce6170c383870b21f24414381910f052239ac7b2881523ce05cc5b48171079a43f42718e6b00ca19cc7b288190f4a2054443880f230215ec6e084ad096a3f5493290710b4e067480a824100aa06340c5825b050a09d40f386a5061a1a0c15f86ff06721da488680d3086a3d02120c6731cd600e404a846b17364bf40c58c7d002e3f220cec1af0fda06740eb820904810a460b987070e061c2c8828b6921f2443c0b890b905223d3488142918522138c2bd883d23820d8c91b83f707f201148858ecd248e40521b5c5a720bd0a46256827b21fa12d410ec1411fa905ce385870721f244141cd8c3482e31c2c383858502e60dac2a8817121fa0e7c87c41718aa21a5c30e836b02fe05c40b982910b0a16e42c3856b0e061c1c9ca8245048e08240eb821d073e011492985ed2281087688b913104ca05e43df87c32302104410e82d90d4241fa370d123073e44d2350c297205d1a5e1b5817f02e616142c087070dc21a5a30ec36b02e616142c087070aa2187434bd12d073e44fa30ec55106d605c40b982910b0a161c2b5870b0e061c1c9ca90c1073e011487e91410f5217b62f684870f8a177c9d645518dc205fa1b5c17f0dc20dac383913a86d71c1c38591050e0e1c0c8ae87070b0e16e40b8817f0b0a449c1b587bf2302438c8238045048a082412f821d052e2fc21b5c7070e061c2c2c3858502e2449c1b59047008a42e43d490e086d71c1c2c385b90b0a05c4893824703ae494c823417f8b0a1c1c0bf91270e0e05fc74a87070e1616ec0b9817f220a05c42c3870300720e8c823915d04be0a5c5d2417f82e205cc14885850b02161c2dd856b0e161c0c383817f06d6154474f8e471cd617b6022848704ca4e5c3d445518e0e1c0c385856b0b76161c2c2829102e605c42c0817f1cea0dae1d683b9204a44c487c803704ca05f412f87bf0f860a5c8c088870d42153488b8397250641fc7d38fd8832b3f6c0be417f82fe3a6c1dc912c82ff05fc1d683b921f2445c8989025072e00dc7ec825f052e0a64941907e82ff17842ef8e471d3e39d42439253008a46da0b8c1730b0a161c2dd870b0e0e06540b893a7273e0ee41cf93b31c8e1bbc0d6875b250639fa0b8c7070e0616042c281710aa2449c1a581950522161c2b5904722ba45640ae81ad008a09942ef85db0bc2438c84f817f1d6e40bc3df87c522b61bbc8fb827b06d644ec34b859f22fd15460ca85850b0e1c1c2a89025035a430483f84171d6e40bc7a3912f0dde09ec21a91168aa305c414885510bc2177c0ca81730b0a161c2dd870b0e061c1c1cf85ed0dde40bc41a93aa8bdb0e7c2b5827b18423ee48a0455182e616142c085870e161c1c8969053073e01dc7c0913f0dde09ea0cac7d302e505c60ca81730e161c1c0b885510bda39ac0488a608bdb15440b8819502e6161c383939d0c3a31622a8c19502e217b40b985850e061d549d88551189e2fec26e82d318aa1bbc61147558b721b840ca81710bda05cc14885570aa22fec1698c230dde1bb462a8c610c6a0e2430f91388c3b138426f8c4f18aa32543778bfb05a6308a2f6c5850e161c0c3838c152762313a0b8c7070e061c2c2dd85870b0a05cc0ca8171276a1b8460a85ed05ae0b540d6861d00923aa49dc909e8c3b05cc2c2870b0e061c1c9928bf30dde306426e912722ba123c7cb45518b0e1c2c381875e82e31c1c381870b0b0e16140b981710ad6187438387030e1616ec0b9819502e21b842c285870ad615449ca875500923aa49d593b9073e06b487c47558b0e16149ca9325094e304416b8f8521f11b862dd88348d3f01140bf4551a08e449c8ae9105008a09942a8461da74e4e7c1dc8e471cd63a7c02282d70aa3151c7ed817e82e316e42c3870703ae154430e824702e60a442c285810b0e16ec2b5870b0e061c1c0b890df217e42c49d7839f035a396c8649063274209ea0b8c17102de178c0ed87550d3e1b8486083b121c51b8686c86e121791d568b081b91ca63974370c36b1112) (ReplayFast.packedGroup 6 0x1f0c66f839b1c89312e0b2858712952f1e3968729178e30d63308634985319746f34c2380c21322141cda50b6e3674141886298431cb4394863f0c8218d46d14c198d0a0f5a60ac039019d30262c68da08bcf216c95885e6980f18d432e8ce8980714449c942c18e561ca416086fe97fb17741b14bfb8e561ca437d4bf38742024a5f8ccd7077a337242fc59b00c6217c6cb4beba356102a5e3c72d06160c143948295045e18f25dbc7091c292da639587290df21bec256829716d12e968638c3a96d33c9c1b54a8b8e0e33a24a6c66f19d1252e396872b06aa15a24a2c3f3112f01440f790968f8f19b43e348898e5245da42fc85f0ae216ca42fc86724261322019c0330ada46e242ec3ff1f6120fe1e18d86904736343f9c65f1b251f1e39687270f8d1fc639687290c691fb61d58cdc8fa71cb4393863f0c8233843e3c1f1262113261dd84c88f870ee46fe45af8ada19042d747b98786376a3d8cdfd075e33723d3cde70ebf375c1d18ce88eb71b746dd8d910532357a3aac75519ba376c1d18dca8eab1d5466983ad1b851d561cf83b919a91a9e3538dcb076637a2370cdb1075636b2353c3b7077a371234bc69707420eac6e546979bb60edc6e1468d8282355a33ecdad00e235fa33ccda30c8a366a32cc72d0e5605941a98f1e8c3b15d424383f706c517b62cc859b1b05168e6ff83d51bd116862b8856f1ba5167e03b8e408aa3115c2ef8f008a93152454585e514e515262f185e114ed12662b883a123a11126243857b0d49103e25985a30dc509d613a81268817166c2d943d784ce1eca1e9c27f0d990f1e2cd87b8870330140b78bc681f7102439a40ed8c4221aa046c3190bc23c02020c0ed008203ec3d8808d23021f1442f817c856f0a0444b421d9d6a12d42a684e30d4a220c41e408f811e0adc73f40959e92223201dc7070076025402b804d0e1600541cd821d212647b472f90cf075a438a10ec39b0cfa05e60bc821d22760ea48a4421d875a0efc89a41799d2a3a241d28e7e81a71d6c0d981ad1c8d025601d801507361c1c06991ed012a44d488b83b12275034e01d81710736170c33980150e0e47b4069412589162d92069d0e301a6433a01dc1710736170c383803b024a0874339817921820ee487142b7a22e0ee489d417982e2170c3398178843b087473a8e9507623a2210ec21d077e0ee4891421da24e0ed48a441258e0e1c0c0b8807b007604941cd85c31f820e0428c821d1d2a457489d8f21072e427c7f181b305320f1c15b843f0bda438c1209047006e097a1e3c66721c508761cd87070076049410e83bf056f0adc0b88fc10702146438390db0816433c0b891fd23da1b9c26084c70d4d0ade0b88fc1070214642e1807b0e161c0c38390930cce44d48aa85ed072e3c841208679213a475c00781b304bd08760b88fc1070214642e1807b0e061c1c74f8e7f1e420e5c7278e3b00da0a640bc90932476196c2f68e9d048216847238265035a0b647a1926282f31c1c72f4125811e04941d283ad1d12424c72f4125811e3a541d4821c811f023c74a83a3224d023e1cf83ad1ce900ee0b887070076023c04a8f4d21c6034e1cf90c0812b0254893839d229102561c383a50dc1023e01d81710e0e023c88b913b07621b847a690ce811f0e6c41a403b8736023c069817107023f042e1807b0e061c1c4ad8ea918ca083c8478f5122823b4402e80751fba0a6401d82ad024a00f40d6825e807701ec14c815f0e0e3b4428c81710e06181401d81ad024a433c10b9093012900ee8a0803b031a049401e825e8077120c12d831b022642ec7c6894b01da00ea069c08f0e0e034c0928241056d034e1cd808f01a605c41c0841f00f61c0c38383c703ae256c7548c65211e450489f80750aea09947ee8179053220fa1e3c39b011e034c7de81711f8201ec381870712b6450489a867f04ca112451742bf929225341688944856f499c86740d380f61c1c0694173835a419a092d2672069034e4ad8ea9211e06b481a8241219d023e1cd817100f61c2c381870702e63ef415b83a522aa034c047800f0482436a047cfbd024a3aa463280751fc219e425a808e856f05c47de870722920f1c8714173873605c43838173056e452415f83c790ba10b48ad42bf8e0e05cc87142b79e9a438a10ed0e3212645220b9c39b02e20e047e085c30e161c0c38383a502823aa4632802302e60f5432c840b028e14641c8917b09fa141423b868d039a0c1c18182c30ee21bfa0b9c51921b6199c0a38f6a824b06b4754909c811f01bc6fd82d90fe61fc43e09181011e0adc092909d000615243d4800e81a7096c0c690a4812b109c2818f6680f705c43858707220a05cc03d80951cd6499c87e83a522063d3485c4095877e0afa03dc70b0e0e01ec735821d0e0e1c2c0b9807b1cd6499c87e8171220a1c0c88783d701a60d4c2e183c700ee02521e3ceb50b4e167c838910d02ce40bc95d8f7a812b41c42d38eb480f705cc383870b00f63f54030840f1d9a00cc1e3809501ca0afa1e3c7070e16441403d8fd5078e43f425a81730e06443c0b8879d0f423ebc8f3836b111e138c838859f01a644341e9910300624cd2207c7070e160f1c87e81731f7a440c99a840f0e0e1c2c0b9910500f63f541e390fd096a018424c9071082e42e224cc36b10461e9414890150482))) (q (ReplayFast.packedGroup 6 0x218c2d6863f101e3ebc44784890316141c27d81290742369c3e381ef085211aa1d0c1b51d821c046c942cb9b9a34ec24481411aae12d475a8545059504a625991af0f25000e72d80f3012a000c6e68e110d1a15ec25a82cb028e34ea037c57b012a052c69d8f6d102a479c0a28d57096a1f22001ce5b012a16642d080031ba604a44478d5d028a000c72d80950b3216846e98129111e35746dc81b51b1e369493287c71d6e38640378e228253025440e88212382219c7b68d41029636e40da8d8f1b4a1f1c75b8e1909ae388a001ce5b0a0a13ec25083870a02000c094840f023a12d426885eb07421c2404a85991cb6223c40e91c102962fca2f5c505070e140408e84d10e560c14394830905861bfa207c0030b42103c0a08d49036a3532207c5991cb602543968729103e051475d814b1a52206c8e088630b5a135c31f86351ab504a600185a11cb60254094840f090e37546a781451c9d103e00181291cb603cc2f586a1081e207e0a28d4e881f12cc04a840f107a20ec8e08faf246e000493046a1828a357a2f5c501070e141426784fb09421c6c2f58ca3036a12cc6c8440f812a138a094c501070e396c28284cf0b42166427d84a101e6025425a888f103e208442288670b5a18fc09484871946394c38a41299baa360434282a3081d000e72d85a10b3202540018129111e207c4228c17090e375434286a1081d305e04a8eb48253396c2d08003012a04a40a28d5f1a9e121c3e1c4b321ba1e4a1d0c7271962328c34e84870916305c13f8d328253168400180f30e3604a41d045eb8a020e1c28284cf1b761f0c6d543a18742369a094c0f31cb61c6c28083870a0a133c27d84a10f8e3adc653806f1c4a1f0c6e8406f8b42012c04a82ff0612135c32084350b96218c42d806f027a0a3c0c381d703de081c2f58ceb07fe3452037c30506120b1c685821f23a5000e2cc8e5b012a4994001888f1a963adc1038d5b086a342a001d02f052e396c2cc8095103a207c41091c123e2219c2d68ec100de3b4462a9237000604a2768c5990c823ad42438dd11d9b3adc6cb4ec1a4ca3aec6a586411d6e356a094c4b502513aee6a587c71ab125864b092b117393a7e3308e409d3b1cb43958e9b92a615a273fc72b0e520acc37d4d519aa216c273acb8d17061a745b14e69829634e272dce5b1b3a19d47054e618db24ad272dce0b1ca71c9c39487809c9f36046d586df80e21b7a723c1ef085139063968729044218da3aac75519c138ee0a28ce89aa333a40db8d9297e738ac6eb8bf31a8927ae6da81bf19c11fb670687c71b3d08760db8d8e81e7161c3f6821d01e6314c1d0c50509f6128428083870daa133c6cb8d9d0f863692079c501070e141436a84cf0b0e1cb439584fb02ca15a4839802b003a085c0798d971b3a12cc4ef8489090e34bc0ea8da4843b1fb41d08587012a1cb439584fb02ca27ac2b490730056007410b80f31b2e096c0448da70e061c2c10e92651b3a3694876920e843b36746d28d4b0af6121c10e49eb8fda365c28284fb0b0e314c25087ed0e5a1cac0b285691b3a369424389ea994f141427d84a10a020e1c2678e191b9e37fc3e1800698f306cc94e4c538e561c9c0ea918d0d912a2e04a8dd11c02385c71280390aee21dc40e91c1246e3db471181d51a7d1fb614287ec929b375c705927f1c551fb6339846a87431fb41ec83a10cca11b23f6c3a10eab1f1c66743a18eaa0e84670475587b211b4339866f1b510e862c38cd30aee25341d087550b811f0e24384b319451d563aa8a8b19cd1d566728cd30b0e0e1c396872b0a0213ec28281650daa128466e84cf090e12cc4ef85688743334c2c380950e561c9c0ea8cc7231a3374364870319ce12cc165409587361f0c04a83a110821d52142c7a70a0e13ec3e3828508510e8604a87c307360e8411587548f4f141c27d8423248e10821d0c7a70742015408982168f73314c66a8dd9077e376a3d3c3a107361fb42e387b925fa07bc3d38fbd18f1314e6298cd7074a3372629c3a9075a37a23d3c3a107361fb42e387b9248e02543e1850709f6108433787a68f73141c27d87b90dfa108c33284288fdb02543e187ed00ce1d523f6c4fb0a0a4a4a3dcc30b0a0e0bfc27d8605084e19cc10143a1874202543e18cdf1bba0eb43d843a1812a1f0c1d083af0f710e863f68cd484833f1c66b83af1bb102563e1804b012a085c03382410d2e3772120c7c3012a019c025821704820e8465342418d2e373204ac7c3073602546a88c53048221026a8c09518f331e46cd83a51b3931e63e18d98812b1f0c04a8c791bba38ec6cc4c7998f201d43e18d5100ee360c18283091c820b3c0da8cb585320b0c549409598f2096c03a8077196a0eac7208d871aaa0a640da80949c831f0c1cd84fb0a0a1a5c370822b1dca48ca71dc39b0ce611b265acc79004a1cb439581650cb215a42c38dcd194f0e7c6fe4c7980960e6c0514c61877a0e946ee45a39bb637f41d385a298a7314c6308ddb073a37a2630c3b1073e3762629cdc31b8a0e946e547c387361f0c7228c5298bb0ef46ce42418a0e13ec9248241084d1f0e62e8c4b0f8637340b28593129531763e183c30cb2372a62cc5cb0c8217aa62acdcf0f8e365a5b9c29b16e5314e3e1865919a51f0e3e183bb07360edc7228cdc989f19d467447c39896) (q (ReplayFast.packedGroup 6 0x254396872701ba37bc2c6860f0c7e06746f585991ee212246f440dd80de03e400187a7012a1cb43958165231a03ac2c880dd05561514244854b92b215a22a2c72d0e561c9c6ff8dfd0c1e16f474d42ab8a0e140427d85050b32069c15582d99bfe491c67e40eb80de03e48c68003070e025407583a1091e2e0c4ac83db05b212c6396872b02ca12be2c6856881d703e417f84fb261101be27d850500de075425080ea881f16643238f34874338649238d0486c31cb4393819d0c1d0b2e4aa856881d703ac03780030f4e0b2c6f781d51bea0e1c04a87271bd2121c5c18ba117222e7c1ed85df0b7a2e721afc03f10b90b2e0ea8df50af602543968727248e16343078cfb0c7e00fc0ce8deb0b3216c443191c1246e37a20cec6631bf503ae037819d07ee0fe416580ea85b3161c16c8d00859701542c382cb248e0b662a98da0859734048358cf281d70fe41fb809505022e0c1af8361028e0b2c67f8cc300ca126443380eb0a950b2e9238e0d12ce3382140c003070e0f6a0cec0030f4e255404a8b81070e1cb4395816507b6161c2b4406f80061e9c1c380951a6e06645c0918d00de2e4469c83dd090e3b946a0419987ee0fe4079cd3d248e33b2037cd391a62000c1c3809505fe1c9c1848165231a01bc2c8858725e235041ed8e7480df0e1c396872b0a02141403784cf1a8612cc0ce406f80de46341c3872d0e561404282819d09a2499469680f306d634ec4108867033103ce396872b0ad22da44ac8703090e3502037c4ad1a6e1cb43958729085a34fc2b486f90c6a254c019c5bd25e5000e04a872b0e4e396c00180330b3201bc2c881d501ba4634368828101e615c40d38d310596350c3808d4485970e1c396872b0a02141436a84b30dbe133c4ae8fd11a5903ce03785910e56396c00183870e5a1404282816501e613446a784b5033b25742b440f380de16440b2809501e6000c0a0838707c23a72037c0330b32000c72d80f3070e025439584fb0e4e1ca428284a10b4201bc6e985b310c221947d78411111e353c0ce848b1a6604f41f08cd31cea21dc1c6825b04fe37542568dab1e220b620cecdd30a0a13ec250809505fe0c245c183e1027a34cc0a2819d1b5501be72d850509f612840198599000603cc1c3809524ee01bc1658b8307c2052c1d0887510c2069c7d7888f028a34a21d0c5991a82206c4078faf111e05146ae42cb890e1224672814b1a8101be01980031cb649dc2cc809500de121c2448ce51a8204f47a58d5d10c23ebc447406f8066168472d850509f612842cc800301e60e1c04a82ff0e4e0c245c1895717420f84025806f027a0a3c0c68b650b1a0b2c0d38d40859716641a688750d32218c43081a722fe47045fe8d3c80df1ca45d18727174216641c387210a0214142688b99096612d425884af1aba32ec785886323820d8c28b83e90f2222c48108b788067000c72d80f3070e025428084fb0a0a373401984a11c22121c5c183e100de0b2c09e84d11aae12d45cc42cb9b66384417f83091a760676147826716c900ce0798dcd0006396c1c3809503aa463469d848917060b2c1f040039cb603cc04a872b0e4e000c0198dcd19be01940ce859103aa463469d86d109120a040a787931b66384c0d992651b11067607980331b9a000c66f80391cb60e1c1f0809509f614142508e11090e3d94637880f102a20647d791e70f4a21dc0ce8e131aae49946c491f3176e36ca06ec59118a500ce2cc80031cb602540198cd3036e36046cb8e9f0f8e37446e784d710c23ebc43b888f1baa49946a7403381ba16640798e5b070e000c1f0872b0e4e0e84019821d8b220754140918d0da100ce72d80030b3200cc2ec87c70eaa1c9c3948da524da18fc3c08da88067396c28284fb094203cc001838707c2166406e83a1069a02540198da51b421c9c2438c6f137231c4667857124da3d946d485db101e1c248bf86851b4d00ce72d850509f612842cc80f3070e000c1f080950e5200cc70c8ce1090e06dc9368c731b163a7c30f8e168067396c28284fb094203cc001838707c2166406e83a10066103c10e8ce4881f025428384fb0e4e121c638840f0bc2177c5e28e4718c5103e243926d081d00ce72d850509f61284079838707c2025474f803319c633943e98487081f313c63640338a0a13ec2508095081e388c26b8863238200cc21a8d051476348a207c599012a49b4243863f0c8231bc7208e270e122a2a1d0d0f319a21f1c0db89eb1afe0e846dc926d0c7e19047208db68743025428384fb0b2207542a9918d1a6210a41d08cf481bb16640798e5b070e000c1f080950a0e13ec16781bf036a43cc6698ccd0eaa1f1c06e859103aa154c8c68cc70852330c1d0c48907fe318a06eccd3059e0e1c1f084fb0a0a128467284871d6a31bc66492650e35000e72d80f3012a012c001859103aa3b940c582cb01ba15c41d08d31036a34b469787c71d6e07bc69e8d3f19da135c01f902281bb02540798e5b0006075477282cb0b3236ac62a81b51b02365c75b8dd109ae21847d7888f086a353c68a821f01b90e8604a80f31cb6000c0ea859118a63b94165918d103612244078faf0742103c3808dc0881f0e1c396872b0a0214142678dbb096649844ef8fd10cf90e8604a80f31cb6012c00181d50b22314c7d2825b059615c42cc881b2382) (ReplayFast.packedGroup 6 0x3646e2854d189637ac2b880950bb60d8643191c106be0d822edc40b036e052c66b454d8a96312c6f5859b0ae202543948d370126470443185ad09ae18fc8d28df08a970d54396872b02ca15a21c9c0031bb206261aa872d0e56059406ec5910ad103660018dd9189637ac3d3809502ca037467d81891bde03646fa80eb8b22252a06ccdc50ae20d7c8e088630d2a03ac6d784d71be203640cec1bf036a366c66b8eb71b0906263968727220103ae6e283ff01d61a546e284fb0e4e14146f484a1090e323a075cdc50ae20d7c8e0886309ae37c41ff869509f614146fd80eb0e1237dc6f484a10b2e121c2d685e1179103ae5e685e11b36197c64c40dd800637646258deb1b8a1e9c04a924700a21b346f7818b04b616446fa80dd04fe34dc24780930f6601bc40a8685110e37dc6fd85470e12177c2f08bcc81b337d46e284fb0e4e14146f484a1090e2e445ab85e5174101be2b880930f6647042a687cc8007000c3d380d9050206740378cfb00a2062c6cd8729112e346421a8df1234a197c6fd40dd80a2062c36682ff0612042c978406f80061e9c03780dd01b203ac6f58189050206746f785710b320254396872906be4704431854b072609fc6d781b51b0a366c26b85a11be1152e2b8835f2382218c1ff8df509f61c9c2828d370952123c5e48c8f0bc216b2140c2cb1b3506760eb80dd000603640758deb0ae202546f782811be2172c320819d19f60ffc2a2cb5906bd067606c800303390a0606c800305020d860ce8cfa8503036400180eb1bd601bc396830b05fe1ca405b82030b4236140db81b519ae05346d741898ae2025439687290b22366c16585531bde33ec1ff835f102621b40c481d718b237c42d08d85036e06d414041898b22062c0c4804b1b5e06fc66b428199ae3b946d740eb800603643d3858706c2161c396872b02ca03ac2b4419d83de366a075c0d9000637bc0758df10b9603742bb85870f4e0254394801d1eea075c0ce855319f60ffc1af89dd1026187c71a419d81b20672075c0d900061fc432b8dfa81b31cb439480d901d618d432d86571b5104a6113863a81d703ac3f880d881d7036400187a701d60a0492382cb19fe10bc0948cea85030364140865f1b3e0364140865f01d604a42178d10825300c46798d7d00a201bc0018387036e04a4667428181d6036403780030f4e0e1c39687290d02168470a842f0a8a225c67881b70502330a2a2cd0f036e06d4662814d1a2503ae31f80d901ba000c2a280eb0d023854394872d01b2168406e842f1dde4704431854a8b43088431e454b81ba15c42cc8003070e025469382811aa103ae31f80950cbe03ac6cf454581b2194c2a240eb8b3203aa2a2c0030f4e0b2c6d440d980061e9c21680d91c2e0b2c6d140d98a9610b406e80950aee0fdc06c8ce300723ec48e088630a8a368c3388e268a8b383c2cc88c081b317642a5842d0a0e140427d850501b2151421791fe8a8b151470740d98e5a0c2c39582ff02ca161c156842f1a423c24101823b01b1152e216800301ba1e9c2a58e0f1b46161c2078e1707ee15dc04a85531a0600fc1af880f102620647d788910f4a16848ef8ce28b43161c2a98d030a0e140427d8505055a075c2d091ff01c2029c05e45a18096085c2c3809505fe1ca418484171b1a169c038836b095a38049308f611c4a356c92187b52255152e06e842d00061e9c2078e1707ee0e1c04a85a90c8e0f6c63345458b52000c1c38280893336840f78246881f1cb4393937085570fe467940eb8ae248a206ec0030f4e1cb439380dd1b9a161c0758dcf0c1e198c6eb40eb80063714396872901d618fc32186351ba103ae0018dc501d6176406e8dcd0b0e000c6e287a70e5a0c2c39582ff02ca15a400e818b055633dc10183fb0cb6275a155c0dd1b9a161c15542cb8e5a1c9c2c681f10c2d0a06025812980e6491206ec0031b8a01bc216842f1ba234540188d81036a06dc6d5814d19a501be03782811a6603740a88cf681bb01bc06e8dcd050234cc02a80031b8a1e9c6cb906b1b9e0fec3238b951bae197c07540dd80de000c3d3872d0e4e161c06e8dcf0252183a140c00300de1e9c39687270502373c2c6861703e2365a140c0f9000601bc3d380950e4e05941408b8d170217945aa8e9d012a13ec39385050b22060c2548e751ba50a0614080dd812a05942c38e9d0b0e000c0378dc50e5a1cac0b2812901ba190c6e888890ad10aae2a98d96825337146eb865701d710b46e840dd81ba25942b440dd8b7a25ac2b4406f80061e9c396872b02ca03740758587055603ac2c3806f01f2000c04a81650596463439587270d921b44381825b1bd237dc2448128859703e4396872b09f614142548df5091e152a075c0dd00de010c07c80030f4e025427d87270a0a03ac2c884a9059616642078df5091e2e845c885df1ee1103e06791ab081d0b2e6f58e1107ee123c5c840eb81ba000c3d3872d0e5605940758deb05570fdc16540eb81d6037400187a705560fdc3238b94855703742bb8003012a06742a98cfb06be47044318498833b000c6cd40eb81ba15dc03780430006025431f80eb0b3216c47b88863091247040678de881d718fc06e857700de010c00187a7070e02546f58e1507ee2e047d883df1026012c436818b03ae481c707865f1b3d037603780030f4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5de1fe861c800b001c1fb85950ada0254701800506c605868e080ea800b0fdc1a585950ada190c2e5809509ae218c8e085e7000a033a06cc6430c36176421f84fb0a0a365c33d8da507ee03646ce40eb90c6230206ec04b000e190c2e580951b9a15dc1fb8d9f01ba062c2a981d70a8a33fa06ec5911c22001c6e683f70aee012c321843f0f4e025427d85051bfa1284243861d102620544368887240e075c0c3825b0d4a1ca42438c910e4e323c3428c4117ee3c7206cc4a1090e322a003c00301b2037400380eb1bba058466f40eb8b0e312c66a83d902ee0f3c6f0400781ba036400180eb1bba161c0038de70cde0a0638985c0800f000c6d68587000e1cb439581650ad20a046cc85870006370c142855312aa0ffc67c428182ca1cac39685870ad2000c6e181b31b32360c14284170aa6345c67c83ff01be234a13fc6751ca503ae07580dd1896036439387291c2a060e33a878081d7312c6cf80dd81b203ac06e8dd10fe219746eb40dd81d6036406e827f030618fc0018e531bcd060e001809509f614140c1827f1bc236b46ed82810b6e218c8e0881b1a6a07546f184a1090e30a45ce4281836a0a2213fc72d0e5209fa0c1c72d0e52060c13fc161180e338a0c1c0070ada000c04a8cd50502470443185ad0b2e17b43fb8de481bb03ac2d480d90006025404480dd1bc2060c13f821d05050a266cc8e9f1b050a0e6f184fb0a0a376c1f084a1090e30a4636427f8006378404485a9012a36b40df83e118522e220c1c0390006025439687290c7e366474f8d830bda06dc0c18dad1f7e18da0c1c003012a08746f181831bb5037607580d9000e15b406e821d04fe388c141863f1ca6389a141c2891b1a166c1414289a5060acc7128597050749b47004189836e062213fc72d0e5218f431a8283041218fc1c99323012a35f40c4c063078d037607580d903120a0c6db81bf06aa1c9c39480dd0c7e1e0471340dd812a1cb4395816501ba09fa141c72d0e5230d213fce011c462a247b2418986aa036400380950e5a1cac0b285690b2216a404490f30072308414140eb81b2001c3208595051209fc0758d97199e367493681891b4903ae06c83d304fe0a242ca80070c82151c2a691c10b3e001c2b6809502ca176c0df85b110ce484c2ee80eb1ba517762b6809506be025401c920307e606fc264805f0312341444b8d228bb736ac6d88db910360754698459f81b2001c1e986410b2a0a242a3854d2382172c04a859f1b563d946d8459f8d2a15b42d48727037e167c5d88bb30cea1c7a2cfc6950a0a13ec25091c1129a19d44b189608a9b1654320856d012a1f322a3c0070ada02543e68cd3000e15b404a84fb0a0a4704441835f198607bc2a986cd0b22337412d8ce5090e151c25083630bca33a433a8bd087a709fc1448595000e19042b680950a9a218c43091c12302167c10e83930bb6334c672835f0126330c1e98cc68bb708748e080070ada02542ed901d1b02363c1af809319e234b41e9c1ef07a5176e003861b238217a410e85950ada02542ee85eb02be06dc03182a724c60a5c2ed45eb9b02343c1af807f213233c22f4c56d012a0c2c182820904720a9c6c0835f007233c44a292028bbb15b46c785dd04120a9a10ec72b0e4e08722eecdd31a460d7c03f90991a09176e10491c10b2a19042e586950bb62fec384894c8bb71a548e0856d0b52176c34292b512d2258c33a87148bb73754692835f00fe4264683459f812a333c1c98d7d036e217a2a6c0070ada02542d642b7a45a35f213fc2890b2a001c320856d000602546e18d9919aa15340f4809506be33e40f782b70d9a378c13f80931a6915362ca86410ada025417f83091b5a06fc79a886323820d7c67c81ef268a1b32144c0070c8215b4001809509f614140b08dc31b32376c26b88632382220c1af881b19f234d40f781d50d9a0a246f1825b090e151c1b185e517a219d46f343fda382218c26b43cf8096186c04a830b060a167c1078d831a2e08e41068ac2872714042829283010a0ac4159923486c3051c69a42818006370c04a8ee51bc6024c0a58d34800f000c0038ddf0f8e36620fac6351bc1001e62587ed06aa1cb4395872902ca001c2b486350b1a1974710419da4622f1a003c1630f8e373c70b859502c2338401c80071b9e02546ff81831c3207540d38d3c830748dc8d58f4a800f1f1c0b08ce100720254396872b02ca27ac0db8d8b2506002c46c82970566356470c80071bfe12dc756416382ca30244a54161879e391206cc7a701b20a046f740d981b237140018dd9189637ac2b8809502c237c41b084d682c305846d780031bb2312c6f580d91b8a15c404a872d0e5206740b1863f0c6e366c0f7822119f636145f5835e82c703640b2872b0e5a000c6ec83550ad2060c6258deb02c236bc0ce83931bea371404a85b710c6219c8e09213012634dc0b1859b0b2e36146fb92651aa6308c0a38cd682c737d46e291c11bd615c41a584fb0e4e14146f484a1246e121c002836317422d942ee936682c3000c6ec8c4b1bd60e4c6fa80d903ae371465e80950e4215346c29283010a0a5c1598df702c237c49268d9a82c3165c34285710696172c32084d70da6218c43087510e9e216c8e092b5258e31642f48161000a058c37183f507fa1cc40fa83688a9b000c6ec83931bea) (ReplayFast.packedGroup 6 0xe7474042ab86aa0d4c15583a9076a444a155c35506a644641d19132851316f41ed40fb81f61502092c12506aa0d4c1428e6d074a39ba142c3b1073e39da092c3b902490a0e4278540843b08ec7cf41f59dfe26ca0f4c35506b247ea0ccc35506b2248c8fd8942832b1464351418b81fe267a0c4c8290801061e46f81c1132505de0c3817713e9061e26d89e502ef118c46b4163889a22fa0b0c8bf08b2245a092c35506a60efc1d6911081e70f6433985c681d73bbc1d981e881c300ec2df40978afa01140ca844880bf017c07183c1012d036603080d881bb15cc2d840d9806e47d205ec6c52175029e18c85e10a221ce204ac4130cd2119a037c04506d1012e4478d4c808735f40da8d94807f10b46d14039885e10b4690400788b23262001c659000500162168d988007000c01c8c4b000a0224003843f07ca48c201cc03f1b2e001c01c8095000a000c625803f1b3e191c60a91c110c60ada01fc00318960014044800702ca00fc0378043009501be1aa872d0e561ca42b491a50cbe3852025cd1d0862383a021c43f00fe12aa01fc039000a001c21f87a7012a1cb439486470ada00fc6c081b7245a062443082092302010c1fd8cf7112e345480e863d1ba1010e0018c4b000a0224003843f0f4e025406c403f800e00e43238005087e1e9c04a83f7182a4704431922d007e06fc6bf821d1b1e010c0b08d86808716540758d8c807f02540028039000e191c60a91c110c648b41fb843f0f4e2e5479a8595104500e60018c4b06aa0014003843f0f4e0254396872b02ca00fc0218dcf1c1a00e41fc8d010ad2164470c804b1b16166c0db80631b42225c68f80e3012e484c4338f0a8097010c001804b1c2e02149268da08097010c6e7800318963834002800702ca19142ca894b0b2238649368dfe808700fc003843f0f4e491c16582ab000e10fc3d380f2807f001404480031896001c21f83e50006312c0028007087e1e9c04a8b81007e0b2c70681b72462362a01fc1630007001c21f87a7000600fc0218dde807f000c6e1803f1bba001c21f800501120f7c3d380950e5a1ca41fb8c15170247040db88631b32360c2d084d71bc100fe00280031b860224003843f0f4e0254396872b02ca161c01f8ddf07ee15a41ee89b6807f000c6258007087e1e9c20786631bcd001600180051896366400280031896335415681d71b86161c003843f0f4e0254396872902ca0b2c2a98ddf19f215dc1fb835f102621b401f863f0c8607d201fc72d0e56481c6f0865b13ae15a2002c007087e000c0028cd51bba012c06e80a719f24914001806f1bbe012c039803f1a2d029e06e804b000e10fc3d381ef2686491201fc0070006370c1fb8729007e3bbc07080a71026224405e843103ae37840c591a50cbe379a06ec0031b31024e2188d1680df000c003843f0f4e010e1658d98800b001c21f87a7000a03740218ce10596333a021c2851b42024c0bb8285024a340414181650e561cb41aa8e170ad2164470c857100f2012c0038095249a07bc6c581870086096c085806f03310a0e31f8498824b024c0bb82851bfe0594395872d06aa385c2b485911c32121c0928571000e10fc3d3872907f23bbc8e088630e7e01e404a85ad0b360a0c6c5428586aa12c20bbc3550e5a1cac0b284af1b9d024e003843f0f4e024c6e780f38596365a049c595000e191404a85710b5a218c8e08eef02ee206c04983a103aa03ca0bbc5070a0213ec28282d8812702542ca80070c8a15c42d688632382024c2438363028e0662092c4fb0a0a46340ea84a081bb0014003843f0f4e38341658d9e800b0d5400380950e5a1cac0b2800501ba04946e685690b2238446fe861d102a471c0a08147029a355c69d8db304ce48fa092c1771ba20594395872d06aa15a42c88dd3012a13ec2828dcb09423b346c0814d1b5606d444e8d4f027a36ac17f83091a664bc4133812482ef001c03c843f0f4e0c1427d83090a0a05941fb81772506252c2c884a1050a49347118e01090e47546468207243d0a160b2894b0b2236940b281771296164428284fb0942001c1fb843f0f4e01e4141848f090e051c69c428382ca252c2c8928323aa081c3fe8c8c840f140428282b11d6505de0038355012a1cb4395816502ee15a42c88d7d0b3636946ce816182c218720bbc09502ee36340a0814d1ab622746db4177800e0fdc323856d06aa10fc3d3872d0e5605942b48591008603ae6c784fb0a0a12846c384870fe6322a021c1650e561cb41aa85690b22001c21f87a70b36010c16781b5172a197c38f8b9680870594395872d06aa15a42c88007012a010c0f48f628087025402181e9012a0d8c07584871a82052c2ed40eb9cd236c206ec00506aa001c21f87a7012a1cb4395816519be338c66983f70ad2164467280dd1182218c8e0861d19b9037666f859b0b2e33346738085249a125c87980d987ca2e02002c007012a001466f8cd30b2a333c06c8cc302c23bba06cc00719a602542a9859119ca05dc66e400581ba16542b68079000e190c2e5843f0f4e02542a5859101b200146e58dd309ae218c43291e70862345410388971b0233dc0af83fb23aa12b427184e50bce11344684005812a001c2a5859101ba16540758095000e00140bb83f70ada012c321830910b64704903881b03ae35040c3814b1c3d)) (q (ReplayFast.packedGroup 6 0x6bc70a8d93082e059c005923b1a4e35842b492110b0a38ac6eb818b0ce6382c25080e1090e0ee471684d3096e31aa0c5cdd71c42141c27d8dfb0842038c1da83f714c5061e7108dfb000635ec185850705fe13ec2138d09040a0fec0ed8bc282ef11341a2416188c63bda070c5c702fe170a019c6150b16108a015c16f03c10076495801d03d224da00ec937003a20044958355005614341ac918b068200cc8dd8534806724340c58958805700ac00e884d12560fd429f843f0066061a015c01d109a0384495890d07ea0d644dd850d0a7e05dc21f8161092e2714015845c804b1ae489e401da2ea03844868943065a24ac1fa8911004a24f439382ab123a14341d181771246215c3c7879b120e007449892f90a9a23d440b8343061e24021d1c0e11222009449e890d1256250c8ba935f0daa0d542a984d50b7a0e8c3bd81450e39161e187901a8aef0cb497c456588c64d421a9c32d0a5614441a9456190964b943c1455b88c6150225dc4bb1c59154e1968edf126115364a1901911f5152e29590188a8f118c2a2c33301d914e67988bd721dd0b2e29582ca89c738dc0d781bd214112664da8499035a392a26ec3330c5203443de44cb800635bc6b484871aed1236185848c896337c4257c4351a3112ae72a800e8933415c0d890ae892f4a3422c845f136d123600181fe890b457c8944413863e40aa1fac52b12850f76189905086a70c4c77a41878896061a13bc46b229107a601284130e5207a498d83dd06a60d64290827687bb104c49841e9882624c401281e906a71dd449e41e986b200940f484130ac2156c1a984850c1e0f744fb89ed13b2149c26d84731c0e3824893915907ea3aaa242c41306b20d04291827784ee247222ec45d11ca117c4e0445d88c611744674467a732115c9d244338eea49ea1b1c2e106c5104e49b801d01c2244200ec35506a600942de83db08ca0f8400e893c881f14ec1ffc82910a10ff6195834287f3110429f43df8c0245421eec5110a1e27621ecc00309950f4e35f92c086b304341ac43cfa2ae19ac3a543b38c0640ea130c6012075049619186030e8900ae28f8124803b00740158523064a40ec30180cb04c10e8e2de92088743200c94a439d821a2e6a1c9c60325490d661a9835921a90e2e192815a86d3147c75e4363849a0cdc969435786263faa1a4c3172332407a1a0c7270a46465208dc333023509de0708911121a1494012893d064a45448ab85d90d720d041a4895f04ee230a1a4d1570d2a45442ec832505ae0b9c40188090fae1f9c41590450692237c463929724f6234a1a4c27701510d064c988cb04ef1434231835506a614fc42887af0f32193c2d483e10112051c13b4025804a24320c3c44d11c90096012818712010a2642788a1203d061e0c3892b0a2205841a98359218606644ae89590a4e407c8de817683330b5c1734187804a0d4c1ac88031142061c4c990c3203e278a0c3c8091056200c450802502c20d642888bd90d2a47ac0bb852713be407c4c741778a7a05dc29f402585c60d649508187004a1a5470f824d0a22058418981991246247448384db06523bd20bbc9bf06aa0d4c21f828902ed07d622c8ef68333149429585270331061e12d8186804b0584189851117b222a4455882b0f36009439a82d512ba256429384db0a790096171890722c609342ad8025003a0c7408593150516000c265881702c607d44c14163866e421a0b0c34106aa46ec0f4816302c2250a0b1c31306a60d64861931913c61cd440188a1203e061a0b0c16302c20b4416a894682c314ac288832906260d541ab835306b21cd48d98801101217648ba882b204214fc36a843f099e13d4210816082c714ac28881e906261cbc07082e302c62f6434a83490e6a20048ba90210daa1c6438d87810b7a24421a4c2d511e10b2e22c853e82c70d548dd81e9115222ac415879b05960d0416a896d0a56058c29f434186aa46ec48342cb8e6a0d0419689a285671fd429c412586ae0d4c88440e1803a00941cd80a30736156c1aa8353024a03840ca85c30cde023a0cad137075a0f0c1dc911481c3049407082cb0cde0acc0ca42cb86a60d5404742b78a661422159c35506a60acc156c39f075639ca155c6b70559049609282aa832b0d541a992b281c30e6c1aa835301c20e4c95b83631d15038615b85610ab60d542b280e1095a0b2c1cf84df06d227ec0ca82ad13a2183c50185df1cf90b2e1aa8e7907120382156c35306b236f2070c2b706a60d541cd855b07264adc73c8e911d1615ec2df82cb01c227cc4ef8485055a14a41c5874d13e6143445c82ab087e0d4c1aa92b71d16336466d8349011e00ec77987751d26213442789a913ee1a148f1884311420c4c2e68738855b27e44fa85610c6a0ab2070c2cb07260d54155843f1d2239e466c8cdb056e15841ac80e1099e149429986351d1e27fc1ce89e50c3e27c21cec485091a10cc51c8ef281c30e4c1a98355256e3a2c1cd855b01c10b2e2ad839b07260d4c1aa92b71d1616fc2b08359032a128427a851b0c1e3a34165803b099d0e4e2ad839b06aa0adc1cf83b70b8639ea1b4d05d13e613744f14363946e023a16cc13b09a10b2e4e589f50bbe27da0f4c53303d10ade1cd83531ce211b409242b39cda0ac61db8e7a855b187c74742ab86aa0d4c1558e711cf2) (q (ReplayFast.packedGroup 6 0x24c6f0414b80ee21fc10f87ba800b366c6d1800502470214103929881e748c40a680ad848237ac66f83a91bb9025e27d85051d5d01ee3968729045a18f201fc70f0d9500ee005803b007e1c4c28384fb0a0a4afc2e3921d2422128421086711b3a366c6d08d971b4a0fdc1d8848718c501d60d08290807f19bc729403b801600ec38985c70cae19bc338803f1b3500ee38985c70ce23662005c0031af600ec03a8de7012e3854056818b1a8a03cc6eb857f1c160e7c7b6880f1f5e002c6c9807106d6498425681e104f638b2005c03b00ea379c04b8e15015a382c0c58d45000635ec0798dd70afe0e7c7b6880f1f5e01ec67484890a0a13ec251800b02961fdc6b084bb18d501ee16780031af606bc43b8d931c5a01ec73f40f3803a01d46f380971c2a00ec2c281231c5a1cb439585010a0a382c26784b301e626f42b440f39c16025c70a8585015a062c03a8de7007613ec28283ad074a33a46fd804d1f8236a4252871101e502b604b8e1500ea379c01d85010a0a02b40bf870b03c2133c7058187075a38ea0bfc07500761404282817f17f6422413d417f80ea140428284cf02fd061e6b08e2d060a0c240c38d93059a0a8c5b6417f974e01d46f384ad02fe09ee39587290df102b604b8e1500ea379c01d80ad17160786385817f9c5a12cc705414b8a02141400584d0815b00745c280971c2a01d46f3803b000635ec396872b0a021c9c282894f171a48442b48e2b0ad616146eb92551a8a02b440e836b1b26002c0a584d902fe39fa056c04523821f04037869d02f9025e03a8de70a02141470583ab012e38b426784b3170a000c6bd82ff09f6062c0d881bd1b2633a499f815a812f00ec0018d7b012e06c40de8d930fee33a204bc0751bce382c1d5803b012e39fc5b48d92812f0eac2cc80031af615cc38285b31c56218c43087c11f5e11fc4478d45027e358203ac0031af602b404b8e15036201d204bc0ad0316351404b8e2d0076000c6bd82ff09f61c9c1848505242238ac149826903c2375c254848f1822262c4a585811c42382c0fcc6850afa1124607888b0b721e5c60685e10d3d078600e8d45000635ec715826906120bfc149872d0e5613ec28285850ad2382c252848b131502b670580971c5a140418283090a0a02b46eb81f91ac2134c25b92991b260b341518c25076e0ee470a827b19d102b604b8e2d000635ec2808505015a38542b981e1240221848c082af1ac2134c91092991b250abe04b80ad03c200ec1578ce905b6002c6c942db800635ec7168e150ae6480401b8867242649a2157c145007507860568e1507860782056c72d0e56161483991ec812f00ec167872b0e520e5c6b080971c2a01ec73f8bfb0df2364c256806d055e4afc14b8e0b0076000c6bd8dd70afe02b40a48d44855f025c70a8e0b23da1cb4395807920e633a42c283b91bad025e04b81e1906a33a204bce0b072e35840018d7b006e0f0c0de80610132484c4338573081601d69188d928077000c6bd8dc100ea33a40dc81e1007638542b98097055e379c5fd83971c1635841e1806124b24e8c6c942af800649cc6bd4097800635ec01d8e1500ea33a404b923124e6379a04bc03b1c5a025c38b8e151b82000c6bd807519d206e46c98c7905561f2c1dd87c11bae21a47d58d44812f00ec70a81e100ea33a40018d7b24e6379c9418dc1000635ec67481b916e6364a01dcdc1000635ec03a8ce903720bfc1848e0b007638b41578e2b051a1c641328685180a265404b83ad1bae379c2c2894a855f0074396872b0b0615a401d8e2d00ea33a46e08e0b03c2000c6bd81671b260a6c157899b04c60ee46a28fab1bad00ee00e81e11b82000c6bd872d0e560bfc1848bfb02e21c0c01d85691c560a34132898883c301d467483551c2a07840b383411bce252c0018d7b1b8200dc0dc829704be38ac2c78dd707764a6425683050e4e1ca418481331ac20b1c06c86ef0f42382c6428c830822479c16d84e506b314447db435583c2059c1a08de7129637040018d7b00ea33a40dc80370b0616147158dd70f521f148fb8f651c150d0600e81e102ce1cb439583551c2a0d042b44355800635ec03a927319d1078614b8dc1000635ec03a8ce903720c141848d93058a0b0c1cb8de7111a07843e743419b82000c6bd807519d206e417f83090b0616148088e2b0ebe07a61328b6283c3484c8fc8e0a80eb01d46d44187803a059c396872b07560e7c70a8dd70b0a15a203ac1e91b26061c6e083050612078403a8cb51ac1078617f84fb1c86078405141e985fe13ec99f8ea903c301240ad4187830e37040018d7b0616141c17f84fb0612062c87381ad1a8a0a2c6c98263267e01dc91d8d090ff2388410284291772375a0c3cdc1000607840f490e71c2a00746fd872d0e560d046c98167267e3adc2b48d09030e389c2c585950c8a139c6eb4341800635ec2b9859b0b66218c43087c1230221a40908d45027a35820f4c01d03c237040018d7b0e5a1cac17f84fb0e4e0c2428281e91b2606b44a785690b0640442c28e2b094239d2155c30506121b541628fac83d34cfc91d818683c337ec0f08dd70762382a0f0cdfb03c2013470583a512b6379a0f0ce15077a382a0c5c0031af6062c6e081b9035a33a45be8d92831700740018d7b0e5a1cac28084fb0a0a36a40a58ce9037a) (ReplayFast.packedGroup 6 0x186282850109a6000c18482ff051636546ce830506120b0c6a58da7053a12dc5f6405f8006017c6b38d7704ce34aa02fcfc504ca09a4698403d8b0200f2020c4fb152d00f6331861080671c1c5fd40059b3e00740018d71000236cc005872d0e560c14184800519be06e401b803d1b12018c020803300be384c162829b20f225243e587c10f5238442b4872716ea000c6b880370ad6163c2c48f791b9a38341da85e11bd619d45b8405f9b12000c6b880371b6606e439583050e520c241cb8d5705860a6437d870104be3842020c00b0002001401e8d89000636cc6b88cdf03720c1418482ab1c2601041cb8d5705863f3a020c00b0e521c9c0c1872d0e52024c32f8634807b00740018d7119be00dc6d981b90e5a1cac3938729007a355c02080d90f3e47043e081830f5237ac7088fd1000635c42c785891b9a4aa4706404199be09fc6f583bf1bf900f60b380031ae2337c01b8db30372057417f8309007a0e5c4a58e130ad637f402083b9077e37346f5858f0b163a7c1468e110e36383470782650f521a144cb859d0b9647ba020cdb31bfa000c6b882ff061201046e6858f051a384438d8265180901060018d7103723dcc09d8d3a807b000c6b88cdf006e36cc0dc87271bba019401980990f3e1e748e087c11f5e1ea4708803b1b9a15fc2e4817d0906096c30c8dfd0e024984709403b803a059c396872b245500ce3938729030602b2002c0031ae200046d9800b05fe0c2413f8deb028e05041458d3b1aae098c0199231000900ce6fe8d570a0214146308ddd09a212d460040059b1206b40204001800a00ec005800104fe367a009c065075a03f2002c0010016004c0198d7d000a05346674005807a003400281bd1b4e36741e1920110c23ebc43b92311b3100f63848e7e806700340ae80050e52166c0d8814d199e425438787091b4a369c6ce8685078625445c785b310c6218495a918100660a9c3128da280671cb40ce865d20ee3662009c00b04fe0002006c00304fe3592002c0030e520012000c00b00061ca40458001000b15cc2b680f31aca492c6b940018002002c002803b00ea01ec04580610066003403182970006004c2058867242600f40558d788027022c0058005007601d403d800100c200cc006801310c6102a009c06900be022c0058005007601d403d800100c200cc006859b02be1f0400992b480d3002c002803b00ea01ec045800100c200cc00682a10b360b3c3938729138e270c2d989a510c20c4c19f918110020a9c8ba82f480bf002c002803b00ea01ec045800100c200cc006829f0542166c16787210e4e1ca434286d90b66321464388610e1e46046608e23187e0a9c10583131f760cfa009c00b000a00ec03a807b011600040308033001a1ca45c7859b00061c842d9886110ce460490982a70c4a07246f88d75197e00dc0be815300be0c54009400d852e018400187270e52358c6c28d8d1afa05742b9864500da165406e800d10c600f46c88069256a172c6c5866b0f0101a639486850db2363c3878c8480c3000c0db81bd1ac500ce000808b00f6002c01d800500ea000c0198d751b1a15cc031819e80670004045807b0016000c39387290b2a0184031806924c600cc8c08d65001e35e443086450e1248b43be866b1ae50186045800100f600146c2806d00c2050c6a4406d8006358c01b85950c8a485406e40698b2a000c394806324c64604430929f006635940078d770c8a492c9168d72806715cc0cf4001829a022c03d800b0076001403a80030e42333c66b8ccd19c6332c65c859b0c8a15cc0d880dd085a218c4308cd50f8246044388069198a01fc01980b702520004036817d02a633241cb8ce7027e048c0cd413f862a00340af81970542092c09f8e610c5504fe2e785cb044504a60018ccb0362166c06e88630f8200cc03f8573078e048e1049098807b1c245fd40338006332c396850709f61c9c661803d02f6054c67081d70cd600cc3084069841a01a41e3408b8076022c01d8005000635c46f58d89035e01ec5c3844d146901ee01d807a80eb01d46cf8d9b18ba01d40918d9f000635946be81b11715048e6cf80031aca15cc6be81b10b361c3c38485b31b4a369c43188610f82460423f92211a5e04fc6a540758e4e1ca432f877d0e1e1c240a6812900e903ce00185730ade35da03ac0030e5a1ca431b820900f601d40798ce71996331466685970ae601a40d8827c81e703cc2b98037037a05fc430812323020a9c6c2417f881616cc2cb8d9082472184433918124260a9c02f8d0e81e7000c6b18d771af206dc1538fcb253d01d60018d711bd636247098d1d0b4a01a466f81af01c601d203dc07b1bd637f41df808b829a337a03dc14d00732fc41e083c31bd1001600580050072197c720403980f6366c6888123085e3662002c03b000a00e433c8d9e8073001431f803b246203cc01c84b11bb100e604580390c8a3782079c21f0489001601d9231000a024e6f5808b9c1e10b46ee40058076001491880f30006022c0078dd91be2024c0de8cd7029612ba049c729171e18a421a8b5d043e3462045c03b000a48c4079809302fe022c51d803881cb000c6ba81bd19c5022e001842d1aea338c68180e5011505fe00185070a0213ec394850519aa3fec6f081bd171e18a42188b5d043e345a049c14b0072)))) (q (q (ReplayFast.packedGroup 6 0x34cc6a7813d19a5010e2b987270e52010c6d6859900ca06f46ca8cd11d6e36dc04585ad0c8a01b2045c59910c621848e08faf1036223c698813d1a9901962cc857324ee47440d38cd110c234c409e8faf0095010e2b9872b0a021ca428281bb047e010c03292771bc6022c02285730e561c9c8e087c100de07cc929817d0906096c36885891bbe033c2f185e51b323764049c675190101962b9872b0a021c9c2828cd519ca3e8c8e8825b10c647043e0806f03e6494c24186d10c3216243808ce1099e339c2f284b318ed010e0dd804300c9022e43192011bca1c0484540659ee60d82021c1bb1ee608fc2b98fa323a2096c43191c100de120c0a3933f0e561c9c6a08ced0da20d7c2c48d3c801b000c283850109f614146b38d691ff61664006800f00ca332c0218d6480cb06fc93b40438ae2000c99f8eb719de35d432280ea807348c40094033802600140198001000a004c01c8003008635bc0dd92310b52376c2cc87b1074e168c6f480650f82218c2d78e011d3e3672032cddb0b521ec40018d6f0a0e140427d850502f64cfc67e40438072000c1e183ab077a48c46b58cd51bb206ec1ea8ddf008637842ca85af10c61f040bd933f19f1010e74f8d98807348c43704033a4621a5a009c0050002002c001830b05fe0c240098033008600e4045809300ca02646658cdd19ca0edc669858f1f5602543a0828b198e33846618205012d0266001830b0a0e0bfc28084fb061214141e183bb1ade380c6e5858f1f5602543a0828b1a7237fc1028cfd012f098c0ed8b52812736c41e18cd0811720fc666406580060c2417f8695051a004c182808b1996337413283ab00ca33541cb82c319920a645b0408b80060c2417f8695051a004c1e183af1ade376c01b807b0f5202643df8397230204846aa40618a56227c454917510561d64322853e8087001400080131716001400080030e52004c5c78727171a0bfc1848b8716ee14440218b63051a1a547db4043800a00043948013171e1c9c5c683050612010c5b582c50dde1b545fb8b848087096c002800100261c9c5c6804301f2092c16887d5021a39d2021c00b0002001400980030e4e2e3418482ff05162d8c02f8695060a141427d8061058a2dac3948b8f06622e1c5bb851105a20d5a019c0330016010c32f86750cd600141858507060a13ec04586a7009a083c0a38239012e08f406484268117002c00080050026000c17f83090282051c84a808b05161c0402f8b628027000c04980131acd024e00181bb036a358a021c1410002000c002804300160bfc18287270e520c2416180ab16d62e345c7808b170e2ddc36a809326be0c4c14688b716c61e6c168873481570004002830506120b0c001804305fe051c1458d951b3a35f46978d4b16ce137c2cd839481271c045fd408b8e522e3c182830905862dac280850509a61d6c5c240618e02186486984a28067394c0054013837606c46bf40058002002c00280330ce2004c2e3870d00c2051c02f407b9b62099470140759bc609946d64061800a00cc00586710026171c38684fb0a0a01842c2804d206e3f02030c005001600cc33880130b8e1c1c000870d00ea018491d850509f61284001830905fe0a3428387270e52022c03d406186120c14162800305fe0a3426580930132121c6dc8d8f00c238a204cc309060a0b146d88d8700c23812049c309060a0b146d58d8100c23752045cc0d1822177c6058183084101ee28284fb0942000c18482ff051a37fc6da8dcf1c3235cc6c58487035a2d9203ac3090a0e140418284fb0a0a4cfc81782c7027a3cba009c005001600cc338800100060bfc27d8727061214140098cd1199633742e380e10e1a339c1468ce504ca48ec2e18ce10b0a1284669848703f23042032cce70006332c6688305061233341628061835a47a2009c0050066002c00086710b8e03843868061087e01d400987b9077e0ed41548dca8027000c18482ff051a141c27d850500ca004c154923b0942108403d81b9035e48c46bf407b8e4e2e245c68e751702177c70c406580060c2417f828d1b62380c0dc81e88027141428084cf00060c2417f828d002606e45b18b8504ca38a42598de28027141428084cf002636ec6d680650f25004e001830905fe0a3424180131b72122c2438d311b56015c7f940138e4e06e473a937d1c52004c6f1407580060c2417f828d0a0e140427d87270a0a35bc6bb8d79077e01d42678ffb00ca12cc3c98c010d3a31da03ac43f0006141c27d8505055248ec2508d69099610846b983f718c5018600187270e5201840c1800e80c319c403085850b85018603087270e5206e4036c1831b5d018633885c70e1a000c18482ff051a1c9c394806d030637a46fa904b1b8900ce00280330e4e1cac005800100c201a427d850500ea01ec2c284a11b3a36940208ccf1b2e121c1dc8bfe80db141427d84a10e4e36e40368e7480f71c1c0308305061201ec0b382c502ce365487682be80f700743958cb280eb002c00085050e4e1cac030806909f617142c284a10b8e19bc6ce8da51b3601046cb8ccf090e0efc5ff406d9b6236ac1dc8cd080c3000c17f8309051a404438685c48083000c6ca8d6504ca3692019c0050002002c001872b05fe0c1439383090282051c1458041008e3aa4161803300c2017c034c70d26a5) (ReplayFast.packedGroup 6 0xc8c1038305054224b449f89130a56143c77b9297061e215c47e810b05161e6c96140ed82ae07dc19382a1064605a40b2833b01da180c10281510682249c484893f122623f4295850f08b20d82076c92702ae07dc150830511ee24b449f89130a1e03b21c6c50f07170c3c0b0434185ba0a2a150c15706461c9c0b4816b02ca0c3419c81f705424544301823302a60c1419c80d502ce1eac86d83410a7223da1b0c30f1ded0d0619c865485431dd44994233848a07f20fbc32302d2059430680c90409055e2ae816702ca055c0fb88ef061205cc3bb87750b8105ce0b38165237e05340b941f783ee055c00d80290542032c0aa856302ce008c0b280d711de08cc18486350cae1f820fbc1f712ea25f48628a0483ef24240fc832703ee1eb43d79175100e0d0497c897a83ef0a840fc8327016e07dc1a088b70f364be4073896e86830bd447b41f7940a2604073c44d01cd055e11e8247003600a415081f9066a032c0a8815702aa1c9c0b3802302ca1f84300877b0cea19c41a0838b05ca23bc71e8141014607dc1b692e6868307041a09341059e2424173880910560d840bb438b8aba159c36783250e950a864938299021604340fc890905420d841938343070320241b5c82b02ed0d86286891886bf0c44286935c86ab0c9429183ce8437086c4c382d513090d060b5816525210c2e8598f2486134dec24c430588b2118c4e942db8a2205ea169c2e126ad08c619c8230851705ac0b2831b0515083e170820e859b04ec26a42c58dba2fda161c2d105830c4c9688736857f136c77a42bb8f36458a157c51117b10aae1948902846318c411842a78a2214f2150c30f062225c214fc4631df10a6e2888c1a83ef159c5b7847506da153c0fb85330df50a66291838a852309a47be417382ce0594803817321710a1623292e284ff1d64321853e84bf097c71f423f941a08fc4ca427da00641940d78e5c84f71c1c162425f83663f9a120cff71ca206bc82b423f8d3a279a11ac2d105cd088e196893e84370b4c16b8998841f04cc937420d8d6e45ea105c53326dd081e11d839283f31c9c192919e83ef008c0f9d1ed09a907a63c191c283c317bc0f0877109ea13fc8e182fd0bad078617c8303238613e42eb41db8886228a0e9c6310ee507263628f9a837b111c2258a66837315245208a450bbe291a045c235011608ba0d3c441143906860ca8ec9050a067e1568e6c833b0f4c4208c948337093416e828e832f074c9bb418b8a4604040ad418789be117c2a041838a4e048a0bfc6f1002505ee189932a82bf136c239853b056a12520aec3ff08010566299876a80c7148c8a891570296086a01bc037035e018c8c1926282a702a446d40a18142027c00640118ae2018c0db84c90022102a0a5c32326ea496c8e185f7002501be8e185d1005d01962bf806502b201ba09fc5d10025002634480090da104a637687948247143429e412186121c9c17f800305161b42088c0531cce0e142c7874a803b00747ae40fd803a315a079c01d03ed03ae00e861281cb007496740e1803a1d2206ec01d0d59036600e9348819f007435d40ad803a4c4a055c01d261d026600e8ea4812f00746b64095803a4b62049c01d24e1022e00e920c80f700748134075803a4a8a036c01d1009017e00e919a809700742fe4043803a464a01dc01d022100e600e90828067007477e402f803a3bb2009c01d0ad1003600e802e801714cc375876a800b01e43e84001803a010c01c800d0066004c0b380050b520004005872d0e561404282805f007603cc38d9265274615a426880750b161664025806d1a9a36dc6da888f247a135a025c5990b52000c3948031234a18fc32f865d0b5a43cc430806b1f5e06ec0254075800636b40dd8d6a80db000c0dd81bf1aea3594665814b086a343202fc00d0002000c39582ff0e4e0c2402f858f1f560a2c365405f80661ca464280430026001400080030e560bfc2808305061214141468c0500be48c484584cf18ea01d4163806c80eb1ca464285a90006141c28084fb0a0a020409e90f3249a039430f862918fe2f7411d821f070238c421a8ffa80db309c36e82d31b75010e00992310085019601b82ba8087007401c800d0066004c0b380050002000c39685070e56140427d850500863fec2cc806500da01d42b488550ad6017c8e888611f5e223c1c68d47027a332a03ac5050a0e000c28084fb1ff601942678b8480db004c01c80430a0a141c001850109f63fec0328001000a003401985a905fe0c2403686d5099e31d4600938d0e3501b6009804300060004006803302ce1cb417f83091af221541468b6280cb000c25684b3096a35e41608d4680870074009872b0e5a059c006922b000200142b980390066010c03a805f0b32474443088671f5e484c447806502763532032c26523f2357409e8ce48087000c18482ff00020a340198b628073003401980050002000c17f83091ade36c42b981bb0072376c8e888630f8221a469c8fab051a01ec5b1400d8066004c0028001001600346e59231000635bc0228db1037615cc39587271bb63e8c8e8825b00f6218c8e087c100de07cc92984830da216246ff80cf0bc617946ce80931bd100360198013000a00040058039001a15cc0218dab1b8606ec2cc91d110c6218443387c11f5e484c434888f23f2)) (q (ReplayFast.packedGroup 6 0x4d04362930682ff441c74b81b3214105f60e582fb04a607fc20b8051001905ce0aa84eb09b905ae0e5823b269d05a6301877722a100f61b6810d218607e423b803c82cf16f423283e482cb14fc2958b4e82ab0ccc226862910d5054e1958ef68297143c165414586224d7209fce5f0366419a09ec055042d03f6125903881e70c048d040ed901220ac4009175065a14ac288827f05b503ae43c887b22ea228472640e5a36a1042070c5df0919037676f844f115903661348c2f02f9006e00d83fa81ab006c1d340a180360282067c01b027d032e00d817e80df006c03740a38036052a031c01b00c5007600d801c812f006c0794095803603aa049c01b01c901ee00d80e080eb006c06e407180360362036c01b019d01ae00d809680d3006c04a405f8036024a025c01b00f5010e00d80748083006c036403f8036017a01ec01b009500ee00d80428067006c01d402f80362152014c01b0065008e00d802e8027006c009400d801a006e0b9815302ce23bc0b280290932006c0118567008203b40358069007a09047fb9057216a256c63280a3035a429c1cd90ad00e2169c243925f101e3ebc44792611f8642dc09e8707094e08fa01ec03f05f200f40a9816711de0594014849902e605ac16b821b04f62652035c31d007d010601f831d088a23ac0b9803d02a6059c47781650052126400d80230ace232403482d704823fdc85a895b18ca028c2be88e70d3a06b4853839b215a1c1c3e190b6807f05cc01e815302ce23bc0b2802909320104035870d019603b446482d7007e3fdc85a81470521032e45d803d02e6032c3c0872902a600a4477804102ce12bc8cf821b05560ce43b280d501fa0c2c4be40cb82a6059c4778165005212640b9806b0e1a010400d80230cde16f405184ab007e264422f898880d7239c076815302ca05a40b388ef005212640b9855d0b82198c0ff9095233e1dfc19b80ed092a00f2020c165005205ac83d403f91de054c0b38165048209f4132825e807b054c0b388ef02ca00a424c817302d600f417c8321063a25cc4c3816f1fee086c13d89ae807b00a400d816b007e12c40a9816711de0594014849902e6233407689b1007e25cc2b1803d019619bc2b3898700d201040b7919f1fee3f9c10d81b3135e083c19a8e3f01aa01aa065c15302ce23bc0b2849902e615740b585c1135a1c342f0828d216240048748265130d00fe46680ed02a6059c4778165005212640b985630aba05a496d81fd0cc603243074029807e0b8c0b9816b0216059418e8293028a48742ae85c50502159c01484450d9100a60b2815302d245cc00d80291ebe07e4065414582a623bc0b38165061100fe0b98155007e1c4c4d7403f82aa261c11881730aba159c01f814911de054c0b381651dc212dc0a281b1135e09a438482e11fce3e7480282a3133106c6477815302ce0594801906503624392118c15501da23320aac14902a907e6142850323b10556167817305ce200c3f387d711de05940b38153029a3b84140866f0e2648740aa80ed0462104414c88c9118a1a5405b816f20850556172815302e61dfc0fc84af11ce03540aa8e2e896f23bc0a9816702ca3da47bb81b11f0505ce477815302e506b6477815302ce05947fc905b035a42a225ac30f26b912c60859314890b19c43339150877744a4242914f07763a22069c0d320e240540d78e6a894706b48504497a20e41c40d89014891b145c0bd422389c638dc7fa81b7209d054e45d890909460c4c0a982230919054e0b48167092e054c31883390472008c01480d68947111449c4153888a24e44848153092e12c439484a28963088c49f831306862024415880122ea14440bd852b26ba1d64321848311c1054e0a984450f021ca424b84a38672128c12340fd917624e447b8909125a240c2318ef90a22306c48f80fd0d2a2f8447e8bd5123112be3948337233d128e190919e891b12341a144a188b23be224bc4451176242449c88f71dfe1236404882b091912561558979068620244158939091b249c241c51102ed11fe231808c88bb1444437901e81fb006c0b4802302d60594014831d01fa0a341938c1e88930c6c3d1444581da22ea120c16702ca090221ec71b0ce21c6221cc51f0e9510d612980f6886321b4442442f8dd20954163442d8a6611d42a78b6e88431adc109441784764672208c3252651102e18c8a7d0e71102629986eb0eea0ce43b743f78a660fda1fdc7790fbe0b84376862d01d61c621e7c40925f10f1e18783ce875b0c3c1e342858a320a12090c72b02410ab61d682ac87ef04cc9b541e18eee0782106c51b0419074e19c81d2817b0c7c05e43f58a3e3c1217fc2ff09190f562fc92d483bf0c540ef402d82d600b21e7c2d10fdd0f1e1949196875f0c749a243ab865625fa1bec37d1cb10ea618092fa83e307c496f42df8a5a10e204bc2df012d0e9e29987b7032e05fa1d2c6b717c10e8e0868298873f0c94408860d01922e6c0ea92ac872f1dd492b43958eee1f821c9c6b7064a043477892b9094e189c14c43618a222a7a1a0c1cb08890c1619584e909d610f42ea883305d24b22118c32304610a86393937285170ce418642818aba0a02118c60325b5081e2948ef683f3059c0b4823083ef0c8c10340ed81da07e20abc52b10f903b619380ed124e24240ab81f702ca) (q (ReplayFast.packedGroup 6 0x10a20dfc1bf267107b60f381ed0619102e39584c288070ce439481cb173603241908275040a156490d8055031909d619080c917360c3413a820488030cb459e406380c615521ffc32b15910fee30280c9179d077e450872304de077c7da433d86260cac19e88030e463ecc2f081c50836077e27681de868308ec1a042018192080217bc62303650bd617b883105e90fe618b855082e711340b943f386522bc21efd20708621a921d3cab108fe2cda1d1d331001905f6025817c87070b8c78a4359865a45ac80c434b865a0c448b582f481d714441a5406181d601843244351888218a498e434f8896187c98e434d889602321a5c853237a0fe2185c6d526590c2628783f8820f041c8ec40ed81da458a182c47b00250a0e28d80290e8509fe12a9218847f45bc01f9284833b0b8c1e98c950d7e164c38c92ab00be067431683d50df90786373801283131a540cd41678c5a07820aec6090e95018e0318928815f02bc006412386da059a031c15d0246018a08ed331018e062a031c9350312018c45e893b089a14ac020892f0a7e2134417823e80c7250408e818902ba018c49d40cf8eea033a031c28304fe24d41928775001601ec02085d100c509fe8a887751269062e1928299031604240064057864a015c8c2827f05310ba609880c7057b04ec14c427b8532042c36786070b1e17c2063c0c3018e0032037c75d00dd08c62c18581082105760c48935046224ec1928ef10bb20e5c2108a0b0d6e0e4c5f089db270a0572118c935031214ac49d83251de2176413d82310726269c0aec34b069e143c22b815d252d09ee210810d07260a64471827b13a908c62108231125d09ee05b827a856b0ffc424427d8a1e22d441583f884f70d2c1a7850f08b2100c1ff853e835717842054189831204740d5810d0a22250448588bd062609ec490852709be24d4487829d17b21a548f592b909fa245422c827d0a7e24bc42b87790f36432c77f88f8853b22a4148c82b090509ee28e8be108ea0fdc34a890505820b4449a8f6711fd06ae28882911282242c48a8283123609ec270892f121e24d42de86eb03561de438a832b183d0a464a0890b117a0a0c48d84e1121e24d429483130a221c8c1a8834f0522210c400884d1dfe14fc0d582bc85230bc40b0892f0ef211942268df8843716f46014189831214ac288811d05060a4426f821b05e20bac49a890f021a22f4485835902c21a5449792b90b7a245422c8c028437086c485429183122482141c92109b6246a0c4c11d031222f4485852b0a220cb41898161123624bc270890f126a16f42268c02843714ac288821a83132f8434a8359121504760c48929023a0d4c485405780ae3eac7f78410823b242c4948189023a0a0c4908291021a246a148c93b1236083449a4283865a14ac3928351069e1434755893b117a0bac0b0892f008224d2140c44d0a8109fe73384108313062449a42218e4e10b41d141c98a4607220c4c11d03122504485893b044222f213dc45704f5088613f892912421444189891505021de4497855b109e215c450879b04de029c77f83430bb223cc47c8329064203243c5919d0442083c4824281846e002c19c861b036623e213fc92112520a0422c854110ae1e6c77f892f03571bac29981d311f106260c48775128106260c4832506960d448a8915724ae1a5413f8a0713b627bc28686010922282c0d5884f140e156c476427f9242033e8ab80cf22a10626020832506960d3c0c48775140e282c2878457050627bc77885d904fe1002141c50f06960d441a7827f08021764208869509220ad42a0427f904e0a0a0c4c041064a45448ab92570bb21a540c480cf124106261f9827f06960d441a78a0713de282c2488457031220da067c6a90b12033c005411d9252047448a811d05d2149c14e84590a1e0a44086829306960d441a7853b1b92371c51c42918a1e0d2c1a7829085d3149c14e834b069e2344287844105d20a46148829885d3143c1a5835101f2043424988d4853b24ec49482e91216149c3918351069e0a72174c5110a2e273a13fc27f13c2144c4e7427f8a1a143c4e4411d823a24ec494852712160c4c288872306a20d3c13f429d862609fe75582f11de9047608e88dd13560a745038a0104c209fc4fe429d91ba0c941ca80a90eea280208ec90b023a0a74293892f064a0d2c1a883df25ba1dec34a89e90a1a0e0c29e429d872624d208ec527064a14841a8834d023a04341c9815b016e23a423185650a820b3c426885110721ebc25f87e301d10476293811d06a20d3c17882f31d56048e286891a823b08c4293834b06a2047447688e911aa1dd4286812322ae213c34a8f02823b149c1a8834d069e118c2b28541109a215c41c879b097a12fc1a1811d053a0bb4175830f108614344f4899d13de0d8c4c64231889608c215ec463125d0aae3c080a885270c9429181110532015c24f83850b161042148c0b7081e100a142c2a3057908c6298834d069e08c213dc34b069e0c4c28b827a85030c4c28b827c84ff0cb476f8831047d09f61a5834f08b609ee2ef85b520a1097e12682dd20f9090622187bc847f14c41a6834f0c3e4d8a118d34b0c3e1f920bdc5df02f5086e3918351069e0aec27941f981a22b320d9c0d10656113429483051dee05dc1749041109906c62208a76835b) (ReplayFast.packedGroup 6 0x164406985668adb03240478b9b02120404115813b028e070c26a8087056a46ec373904d0ad215b400081a5064247248ce456d973604ec26a86e70ad246ec0a3810901920c840d281cb0ade08122b4c60b0bf2004a15ac155144d08ae15a800c816314442868a7e811f023c2b9839e811f070c5cd8155011e01fc2b992cd0212051c0808781001a0fb403f80b101921484190840f045507c623681f0881f3a64207422b81b607f410f8568811f2e6c0aa8571073a051c2b987810ada08ac0478a1a8ae70d0406d456d8ada036a019c3ed006515c65cd81c30212051c06d83410f0215bc2b6c1cb1736051c06483210ada07f22b7c21700ce0f822b6c21f02aa4b342b4c0d3141d159e51f8a2d146628d41b08629088e4c720dfc1bf02fd158e35c88108abb11b4211927d084d155603f84d486fb0c848c2837c87df02d40f283ef03c1154e37387010419146612c85d28857181423643d59d123d5c06f8ed8859746c41ea42bb86f24ea215ac0392019087620886090bee07840c980128093012414c420d87e610420c9c47b0d25009e013847d0855055610681c302aa08740c98b6f1ebe0d6c15a4193964e116410e8b0d02160c8459982bb15a60cac5a782e303f60e0c5a88eff0536202434a882b114e066c2a0838515f60694550848705aa064c83442bb88b22c345a781fb00d62d4457d83130652081a0aac20d0386055410ec50f0a22138c0e48b2482ab083478d810b0386055423a851d022e2f849578f5f0d8e1acc06080a1001a127c108814f05ba1bea0aac20d02aa070c57f82cb109a213c8ba8827161214640e18aff160214ac0358ae906621d5c36a81cb22de3c6c76f8b070476402415d804b04390aee05b80c1109200341ae821115f90556106815503f6154c0bb82bb02e62b422a9c1fb00d605dc42b879b22c62be407f8a9e82ab070c2a788570f3605548b18b4c82ab070c2a7872702aa205c2a4454f82962c8a2a4c85708771e6c830420d88761524288850f0a9e0e740868ca1041a327a2a7c50d166515361a0839e856b02dc15a8b268a9310ec586843b15ce05dc26ec8570f360b9c261c2d7154110ee261843b0a1e13741ce8b2289bb10ec26184dc8a03143c2868c8c89bb1434288832109c62cc4064927b0c1a1e0c20b854c8877130c190843b16de14741ce810d06b6056c05b82b5164510ee261843b099605dc42b879b02aa2d342808ae3046a2bda0aac155159d132e15d84828987132c1ce810d041a36fc261449f8262127a261c4cb073a2f8434a810d041a10ec26e84c3069e055456644c38c7e3edc261835115a1132e26585110a1a138c25b8b30899710ec26e854d0996055455e44cb865a14ac187854902c2132a2a6c173158d132e0b984ca8a931a747db44dd889a0d3c0bb88570f36458c26e443b88762c2229cc13b0a63056c200c0c1080114660b98ac08a030c840e58335081614043c1915722a2182436745018c0607dc20885910d9d12fe3018416896f0ecc1cf4491816a062a21dcad708760e740868be115fe083434a850f05962c2c42783171db910ee580850d087605540bb8ac1109e0d04450839f203e2c2a21dcb010a1a2bfc25b8459059612fc585884d0a8a45d44178ac103963b7c1988ae90dde04cc8dd849103ca0e1c06080b507d2187c066843a81f70b4418780fa89f7455c20886030f050ad615a817685770aec42b44f386264d72273c1cb047607f2272c30f15c9138e286850f1635137625a8ae1071a2b9226cc2890a7d135e5a883b31695132e56683b315a1130e59283b3164112fe58383b3161512ee34e8b1a896f14445808aff203e46f416544b185a21a7416044af88ea14647b344458476072c29983390c62074c3788444893f04b4006449980720c3224ac2d114610ffe034927881e3148c078438d8ef60c8c301816b0249017e92d805e86bf0d7c59c804105210d7e1af8c5114420704609830f19560e341ff4491866a0b843b3849488030314006438d85220d7c51080a90eea32b21afcb37167228841488491071a2c0c231840107262cf4558835f16511006510838d16062ac42468b1c871b2cdc1488491073e2c0c59c8a2108024e1414881fb071912560c582c7018a094c006438d95ba0e3458e447982921c6a072c5a90e1a03920fdc52302161ae4171936103f60a62078c47901e1124658182911442124424a8b3681e30ce4192872717d21dd424991570d521ad40388099093603c412c933705311256558848d163a2ce4249c3250eea01ea248c2910a462ce423cc7750145041e23c8106891b0c44231850f0172178c248929709de101c416879b0fba1232248c311109e215c3eb879b091b116c17792f888b702e42f181e287ff45b465743f38c1217dc00941db8a52034431181da85230a4459d421583260852148cb350a222884581831305224e1420083a7889a3bda148cb0307fe28841d3863105220fcc3ef8b3885230c4c14844498ef24aaa222c04b00fa105a1d3ca21074e2c0c189851107fe28840e5844507e62cdc224852902ee15444278b1d11420e7422d82ae888b2c0c14d844503860e7422d43ff966a2c0c510831307fe0a461a182911011116e56e869d1651111659b80e11639110e4068892886318c419c823b039601f410e441b8a2214fc8de8852874f14a41d3440f80ce))))) (q (q (q (ReplayFast.packedGroup 6 0x7c00086eb0a661ca41908211009e04cc096840102762e6c0ad8143028213dc267808f004e0f2438e871b0ef2163c1c2801701ae38bc12281cb06721edc056802d0619009e000801f0dd60844027812d08020c8409d815b028614cc27b84cf011e13e40a0839b07ca16f42dd844d024e005c06b83d51c5e1c3412287b7004e01c2093c12d0a66127c01c80b524ea036c3b980ad044e085c0fe408fa2e20f3420e404f8dd614cc394832103aa134c0f281e708f611f4200815b0212003401c80b524ea036c3b9830d045a083c0934037811e146490540278d06009c01b804f01be3b5476b8ecf18323a9a09ec13d255905568a6914b1f22446c247857b0d0a0362047c55f2415013e7428e6f1d0e306471c40379cc6037c76340279dce3d5479b83d71e89007e0008533011e028400f8475022e07241ce8b6f021a0fdc268802f07960b940a7401f811e007c02780a10002148c2998729006e05540648027080208c426a8211070e01e45f7827302a2053a139c44d0a660b3c1728bab0c360b9c4008809105e20ac0bb84eb09d210da118c7290a66148c02780c101920fc4284847b004e05a4226846b06421bdc03780cb0d1e0fcc01182310ec2494415081cb01b608ae44c81f91e51055602780a102d214cc0aa84d308f60c841f98013082205662c892ac814304c40968401057900de047801f009e00040b485230a661ca40eb80a101820324235844d004e0fc4200850908f63f7c8a4822b09aa451c03c80851d02004c84890d10ad61694151803702b108ae39485330a46142423d86f70ec2096492890d0814305a42998299028e02840aa84d308f608ac235844d1da508ae13d881082ab013c37880cb07e610442c8815481430a640b4853324ea036c0e5839f054211ac22690d104322eac8268772803f023c29181e70262042c0008533003e134c0f284d508f601e41f9801d029e45440e782730eca175a00fc52303ce04c400f8f1b021614cc19086f100de0fcc00e9151039e1d842eb82730a06053c26880a1106905660f7800e82ab05a419086f107e64ab2027c5f7009e1042047c0010a660c84047851d022e0e745b7810d17c200bc1b9815b0182127c9178e1b22f20e3c0f3408f80020c840ac808f088a05543b68b09059605da0aac00104be2f4c13e808f82b2023c000852101922e6c30292cd0276042c0848101028e15cc115815506fa0fec29984031c5e109c32f8503175613441c78ba4880714cc232865d17562e921fdc4e1165d0df622680c9269a032433a8eb882ab00045cd80c9028e4b34299815510b22f4a0acc0010f0a21640ac876d16122f4c15a4277848a436a0acc8590a660c8429080c91736070c08481010276056419c90a30c66100c3b7860b0195056642c85330e52036c1158277060605643b4821103ca15720acc1590de215a48c442778ede1dc4826863882ab31f493a80db2172089c3b8400788c6001a047c001064209dc222808f02aa2c22165c8570f362b3c1958eff09ca0d0a0aac76d02ee215c3cd8acf1dfe2d32047c00104ee023c29980c9173615cc0aa81471d7e197c5d58bd284ef00043c28155089a09da0aac53301922e6c0a38edb1d2a037c7ac90e30432428c06d408f86fa0c84000808f02aa111406d82cb01922e6c0a386aa86fb023c96682cb8eda0ad69a3817682ab1e140aa92cd2209023e15a8619011e0b2c226915d21c219d48a242cb8f0a0554966910e856b070c13ec76d02ee07c642b879b05ce2c220aac44d08d61e148a4408f97f2317c34e8c4c8003055451581550002023c16581f1074a13ec3578117065a14ac08682990182127c53a827d26be1d6436a861b03ca00a41f992c484fb14ac13e41f182aa0004165906f011e0ad41d981f08437148c2a980a283e30d3c512408f8002055410d837d03e229e45368451011e294c5468a8109c24e0422e41f186fa086c15a8155000207c40478f0f07f629dc5288a6b08a212d21fdc2cd07d746ec918820e83e314ac1be821b02aa00047878a6114b2293452d831708a214fc42788a103e22f8c39b437d82aa28ac0aa8001056a086c957837d08d20fac16cca7f14ee29ac1ae84e105b10fae15a815504364abc165835306e3286c2708a1e85b3114488c421b843605545154201983e0802166ca1f142e12c450a421b856a055400082cb145214ac1898a1d0aa2110410d8a248597055450c4275888229ba100c71b0e3216f43c041f194ba298480f8a4c805f00bc5b741e78642042c78d853083ab13dc7d0408f96de045c017cf5b17c1000600084b71022183493d8b9b01920c843c1802f230e19d40ea8200805f023c93d8783102218340648521071e1194213842507da0fac1b8802f001a04b40f2408f902249ec5cd808f0f061c04166408f902218345cd80c9011e3eac8c885f109fe0b62047c60d17360324290846507f6109c28182d88003023c5cd80c90a42055419092cd073a04240a3813b020208ac2b68085071e0004513820f03e21e041a086050676079c0f28429084e4614337847883cf1e0430283410dce1c1c13a85671c7a079c72441f182aa0324966839d1736051c09d856d011e0424080822b010a0e3c51385210642108c37382cb0ad2072c1a0919d03e20812211c1e50e323eac211842b08510b2e26384c10dce0b2c00981710e3e) (ReplayFast.packedGroup 6 0x26a1f1c32d101509fe3ba827e87c30cdc9b6410f88a61012081c103021e003202fc775250a1ae417185f700be1c6213fd0490dda126c17084fd09ea18cc13f80130d6a1a2c3a143d180d215e20c0c181001909061f4861f04810e8629690ea8377012c0dd402b80560b5c3eb83a08773446c8a183b91d05067e9bc8195033d0d8e190803681b315f406c426f8a2209ba13dc77702ce09ea10bc6f300d200fc10b412582ce049492d83d082c7058c326836287af059c3bb83ff0bf6470a1e8c6a900250f3631887df08310f2e27a81d287930fa442141d183a20dc21e1c695055d0a3e18382fd051d0ede39283e90c3e468c76f843709720bc43c8439f86522bb21cdd347068d0e661948ef6871b194c00e4387862615421c2c16f265d0df623d921886ef116420d437388b2069a1b8c3351fa505f6001817c86a31ddc0aa434d953a05bc55b42b38a560acc3a9432382e62872186c44b164108c6287823086132d444298aba85d32d244298ab4816b14a41844055889a015201cc03901690b962878350835b0c7c0d642d98e5210b20afc52702bd013e226804e80bf1dd402f423f8ef608fa0c1c4db03050b36294834c833b1de40ce42cb825a0ba2012c2e300490b0619184be857b3cf41c642b780020d7a13fc6e904fd00262c7800882bf14340af42a38646180c3a542a186562b12145c32b159d0a16195832d15a509f61958acc81971ddc0b3831f04f600ec27b87450bf600fc0658f6e84f70c7c01d874684f3112c2208c4484e70c3c761415d8dde057212ac32b045508ce3ba800a8463106c42985e509de0f42115c5e505b5089e19592f8842f0c7c3618744831f144427940558882296a028d16f0d7a004a024c18f00aa014414c4047808e01220bec1cb02f9078679d9204835306a40f0420384aa004a09fc13f2171069616981a482b3143c0ac411b8c42046a0fec68f093107ae200815101ed038e79580e31cad016e09d814100b6127a0bec1a302fa0c320f3d28f1dbd05f612a817c83c31ca415b41cf82e62d420dfc307039e0b1c37a8012810f0e3c04341358802054409a843483774d6c101404d87b601341f141b18e3a06c438f41b7836e121c24481471f2506de88f814709163e2a06fc6ab183a06dc2438f3f01be3b2a0dbcec501be3cca026c04d270506d624b81e1036a06ec7fa417f82fe06fc73581b720e10786251904e830b061456641bd8e161a020d8c59103c106be101858d03f904de0d1813724dd06a62829369061902d60068401016906160b98b4a82bb078434785d281af0f0c1db8e6e812b025406b415988ae15120abc0d11581055629990ca827b044c990412788ea133c041922e81af1bac3bc87150b7a017206ac32d06522bea058c46302ad02b603880d4811f111c50d405d88ea14cc375805d0415019602e84d280230ddc1f0400586461ad40ae400186420004299801108ea147408b839d16de04341fb802f02b6030424f820b09a200141c7814f03ce0b92027c44b088229ca00fc5430a7d004600f8011144d00de39481cb051500b6064860d0849009e190800d080204240ad401f8002007c8dd8133041e013c0d19226803f000437585330642007c222877901b6002c11b862d060601940138037005a2e6c23440658ef21bac10885bd009e050c38e40378002007c3bc82370606002c3168321088a036c0b486eb002214cc01384d509a6013c03c847b002a41cc2dc871d0e2a0b3c34a92cd016228641bf82d907760b0452a4027864204c4096840123da0e6497780b50096004c24f81850409007e00086eb004e007c236846b04222e6c09d804e804f1bac299832122de042c78d81c30706009c098814103ce100427c8013039e00dc05687b6806f036c04780b525da127a013c2e302161bac26a8bcb009d007e00086eb00ca0844027812d0802004405085330e520c8409d81431736286401b81cb06721edc319801f0c1e08140c684010642072c1028b9b0162005c26280d7004e0b340d840d781ae12545174027804e43fa01bc0370ee60c0c1938245141e080c2ec80d7236606c485540d785ae0b54525408f835208ca01bc729006e1b6c181918880cb00041908065011e04c40968538811f00440de80010dd613549188371228e3f7c84882a3142d0196375853309ee075402ec4cf026247b2013cf871d8e43d42448bdb14dd007e2ac855704b23d3a008c0010642007c008851d022e082c086849f0182056a008c01f0002033c000801f0dd614cc1908027002204c4022c12d027610040ad84f723da133a01ac2451c5d0046013801f00021bac2998321095a13540ea84d3009e48c423d847d002a017403c807f041e023c5cd815b029e1134234837f05c60964008871326b245247f091231f2a3a2484e800f09120ee40d78064802300443bc8715205a00d2008c72903ae035c008902d04f207ac38a830d06721d941154011801e00d438784ab00223f5c83a8f8b22360a148904011808a004492981550f8a1f042cb921310c613247a58e8081af1ca49288339048900468a38e87213645341dc8010806b45248918f95229e3a241118034811f000400f86eb09aa013c03f80790a66134c23d8027005a042c1908151089a0f543bc808f244604f2047c4790da216240ac402d8dd60754234846d01924b343bc8422804f)) (q (ReplayFast.packedGroup 6 0x40a40e880bb0315020e00c8139262a0c1c0ef4081814a0c7400e877f0216053c040824701a604c4065808281a7006498a8301049e0682040c0a5003a1dfc085814f010204c404180cb02060c0418380d31f020c240bf40d3843e4974069410382161dfc18e83af25e24c541e5925d036a19cc513844d07a9032e7c0813e810702941b08a3d02ee215c21d8a948103042c0a7801d0efe029418e8019262a0c04183824f034204e4040808303be034c32d866125d605e45c540a5849a0cd418e801d0efe042c70f83af02324bc409086c90d0e0dc498b80a504523a8c513403b849a40a40e88102803b06e40aa833902160a64291814f075e0c1c128824f0076007412381df019604e20d0c01902724c545d48081057105560aa81b90f0a042c0a79327034205fc0408f8083430d845e981aa82ab18c419c81b9063a042c147814f06d20c1c12781df027214cc0aa81d30ce219d4266926525d60d2c8428f5f0746068458a41df97524cea0dcc31d0e52093481481d1020602ec14c824d20520c7439481d10206077c05d93150f0a04540dc41df849a077c1b4c11906d100ee03e801d8c6601c401d8e6500390f2e98a80151f010c8e2a08323089a41ba1d4c8570f362bac07f8c3a874f0f6c7a989a0871b01f4317838c8747461464b4369863a0ebc34383cb02b50a3e318831d051e0ea41d792f10232056c8e283ca851f18c419c819b051e4c0a0d5cbb316fe2ebc0d58b5a86974bd411c8631048d0c8e294853c8613196c11c41b98c2a013c235824722a630cc0dc42b1848e438a156c0d525f10a3610f81a30745067e126837100060a320cad379033e065415682b0837b1c240de40e381c6434203ad28700e90bf618382fd20224cca069c17f1eea034a053cb2d014e2aba16ccaf5014e2a9a08dcb071602046c58641658a1e059422c8a26839b073400941b582fe06d470e933c84bf2d24514854716a108fe0e28443014d058e1af816305b206241b4834b0646097c11f8001114a200c40488a110562e4c0a5830886970c8c11f834a8647097c1918b26870332342708c6886d306240b18b0906d200045918255156d0da65a681c90002138c1958529144e2adc18883a686972c2c0008a0914310d1e65484e11909058e1af818905b20d1c25782d903120d1c0c481150a420c741a58381082600044528801101245d44158f1b05c6042c0ad80c3018e127c0a78079013e135436a86eb26be14a45998a2b02c62c621a5ca1902e62c3412fc77904bd0d1e1a3835e839f073c514434796120d1c18e8521021600040ad80b7114a201c3d780e7144d0a06404882b0502289a1a3c0cb169e05cc51342d985b20d7a08dc50d02350b6616c8189068e2c1c1a58b210a1e00045128ab508b24204188935d16922fa45a5434b83120b641a38b0706962d24290831d0656000455a8eff0536200c34a87d705c6042c89e815b02da02dc1ef434b8ac60da455a834b16950d1e16c818907e60f441a3440d86122c9a202c44b0a7d0d1e2028dbf00020d1a186c4570619101617186b9080a18ec0fd824308d6013c31190d687a312bc1e88413056e0d1a1e8c32b063e1ae42b18369087214a42ec840d16662aec22583d0868f2294404882b068d104e288850d166110361958f9887e70b641f98188880b1dd494043f38002286455492af160214342a38b0d17d22c2c1e9c52908fd0b6616c818886eb11342258a2485b3289c5a382f71611084e5968463143d062609e8abc82c713841f9413d827a0624109413d959e084c09e8ac106260b640ce877904be2b1c564818310ae1e6c0b18abf15221cd216ccacd15820c4c0008ac90a4e15440e18ac4827b2b3c109813d03132b4c56084cb142504f65518ac1027a1de412f835f0312067456341898a4e0c4c28884db03063bd4427832911420c740858abf03120aba09ec511080a2b340468fb30a4e0ca409e8ac884bf0b8c940800b0c5a0142109c213159e07ec5684213959e097c10940598d7e0b8c33b8251255e485c18e8c9507a601641cb8f752711097e5608ad115460c7c1cb81c9017a2b4c1428ac9157e4c043c74213959e2b045688aa3158e143435c821317d210140a28ad2815f11d416c80af0d8d04f612f8abe815f14cc3948475027a3c6c28e8f5f218600049a1850906ea02ba202ca1308c62b32201c69104b10ffe3bb884a87f711ac02a90da87e7117c29d43f189b6303a1efc31125ad0f46188850d1ded0d4e196851106a6063c26d84590626149c1a18c1b05b620048ba857517ee1d6436b83de877f03e45cd43818ef6147c20941d9862614441c0873482cf14cc3c586eb00da059a077c24b062a200c07787e704d903be3918801100603bc45081d8877b0cdc37682e1076304ac9b242f981ae0be200cc019002a04e206bc3b101ae0ee21d8c3b1077a0efc73942f9a71e3a02129c2f91565041624f81e4815b094c0828eea812f11d404b8533015a1bc4357816685f305bc54c42bb8bb24a22141c7751d620e5c35b849d05f60be477185f50025059e9858064812f1b0415d406f87ea147c393863300e2025c01484770ec610e420684a880d3147c037819700d101261928523207e0122011c16724f2432c27a802284f70fa41d0421782ce1ddc14180290bf60f4401f41df82ce1ddc13d821723c1026e18982d103be) (q (ReplayFast.packedGroup 6 0x4bc0a740a78dda0032052cb47169209fc57a408384fe2bb203bcae1154a1e24573400d85c21d9c19a83b1001901d67c782692289018640484df0dc9014619683ce80631e3c8b48234804b112c30f82b2803b0b8421782c9058e00c417d819700261ad444a401984b600640b1852700a201842858511004a3af455c8dbf08264af490b819d162e2c2c26f801c804b0184286851100a2006409e81cf00ee042c14c802500b202dc0b68075160101de02c8aae80c301dc12d805105c600640b18527027a01845f4808309be136c0528c951ebe06740b680b700ea2c2c11f8b06814b2c0450f8b1116620cac60d847f0d2a11245964083838a14f442788570fae22843cd822716160c649c588530d2a2bfc89e8521063a042c618406184b6006403b805105c6058c293813d01060c7408580a50a7a060c33f84df00c22c045998b1116620cac5fb8c1b0b7a0c2a052c84d109e215c8ba88a10f36089c5858b0d27161e3c34a819b15d1020e03b805104b600640b1813d00b2042c14c8977004a02dc0b680751602136c08d4061895a136c0528b331662029c2f0862106660c64030407780a2096c00c81630a4e04f45088aa9065601dc55d8be915720c4c77a816109b62ad40ce8aae80ef096c00c813d1552284402881630a8e2ad41a989771571014612d801902c6149c09e807701063d7c05b8ab7169a289c58481c50a220c6444d823f0656014477b408380ee4d042ec8019027a3d7c05b8ab707562c2203bc25b0032058c29384ad027a01dc7bf84130a7a215c3cd88a5161101de081807704b600640b184ad1efe149c09e853d10a2215c3d7879b044e28640858299016e039a03bc25b0032058c09e8aaf1422042c14c8183016e21443d780e680eb089c3ec83de80a32c8c5a3845f007a2c5200ec111054e28a42ad8b488033007433f8018809b0ca457c401d803202bc209804d017603b400e835f0a4e01440c180830a7d0146188807505c6042c18e884f10ae1f5c450879b0226034c27a815b016e4be4177832903ba2be40b680c2803b0134076831101760064057841300ea042c028811300ee00740bb8803143a22845c9411381aa0f3a076c04d003202bc55c8a1100ea2a9c0ec82d5151d02ee0268019015e104c03a810b01da02ec1af85270222060c109853e8223213c42b88a10f364be419482d915f102ee085801900ea02bc02680ed08260b8c02880bb009e0ab44018809114220ac29f852b081903b655c8a11154e2ad4231832901da3be455d80511561013600c80af082601d4171810b063a04445548b0115d22c2c50c831902262c0c293818306ee21344278aff22ea228408a878f27161ce498a8b0d0d2a17641288779009a1c7a089c019015e2c2c554852900ee0ddc57f4111803202bc5548b0b14320f4c58341038a1a2cba069c7792195030e457938a80ef45bc03a82e31e36042c18e81150a424c540ad8301060e031c0988ba9029e41b403b82390cbe3cb4021407582160c74126833500ea066a05dcf1b02160c7408a8521262a056c1238301060e030c063849f254e053a057c10b0a460a64012924726c1029659684db166d0146171916f0dd61e2c319807100a24c9438d4053859a2cb2026c5b905fa010c0e6401d81aa0d0a00cc019003a013408993410d8a0a1c750404d80320074393831f00a6042c14c814d01763c24180830704a2093c8368247090a0d54361804304724a0c03b933f018e0134336867522a1014e12682dd00a502061b588a8803b0074584405380764cf200eca27003a042c18e80190112014c1738803100e22843d780811ebe053405b873b01d21a5429b845908be118c5ec8b17169200f4592408180320c74085805301010076085831d00320074029c2cf17a6093499e403fa596289a00cc03f00a6072400c82cf1612289c173880910562cbc045c50d02ed014e00c803f0a46052414c82cf06be014c045884b268206b43c1866b06020c1c1c6408b96120b9c404882b03062cba029c299059e029419c83ff26821b140d68247094e0c1c1288053083e162c84b808a814b0d7c7bf81f103061504041c44d143d00fe00c803f01060b74052829117c21a5458480d505362d32052cb4f16122bdc1628b4c807f00640a4803f01063d7c28e80ae81070064167808188262c2415a8a26807f2a7400c82dd0522020c01f8f5f016e020426f80a5169a2adc065c2cd168d020629380810561020e1488785007e3d7c05b808309be02965138b15169a2adc01e930d1645020e3c285270103020429e85410a2211345144081909e214442b88a10f5e1e6c8308b0b15522864429844d15fe463c01e8afc807f0a447bf8527082614f442b879b20c22c2200ec28105cd006608580cb0216020414c83af04a2006401f91508033020414c83af060e0c040a7801903920b2c14980a50a46020c00e838d1fe219c433a865f074e08e4918819507520c8c534834702960e02041c10b0106032e00e8081029e032c069829905961e0c12383af013a0c04183930281a70c7412380d281970c7412680bb0531020e08580810106455c8a886b1007d020e0a780190392029418e82990a460b2c1d781111fe20c0418392f50ce219d432f83e5047248c40ca8b8a8033029418e80d300324c541808251049e0d5404186c300850296393831d049a) (ReplayFast.packedGroup 6 0x20ac2a74061964e143c030405d80ba0cb497c8801100e20248ba879910561e3c9af814b030e1b545768b0f05c201d46df8201164901d619284210d6e495c590871b08c6039202ecb27259612345a884211695014e028801d00320d7c9c284e300ba2c9c029806188b2018202ec4e306220cb40a28ef508b21942029c4e306be4e141888b2715ce2ccc05c848d08b2060c0298b4b1dee213c81d82ef175901469c2805d003a2874515832d144e0144210822b145101465128051252d01761af9385062200748378a2b143e0cb415f403d95b22c6c0408b2480531104592402590a60abc25d8ad8803b00a4554801d005200640458025011e00f402e80cb00e900f600e8025011e022c014835f012a00f404b852714c2296428884df0a7902561af8183011e3fa40bb8a5c811700740148019109e2284012808f012a022a02ec533011e1ca401e8be116de38cc02e837b21a60fb4082409595ae2c2c18a901f0a221cdc5f18b0081170d7c00e8025011e213c450802900322b5c58583150102144439b8b0116121a5434c810d007a1de42538afd10e6137c8238f9702de05d406c4025805201d4012852901150096012801d0052033c584402580520d7c2938075004a022e583847f16150096014801d09262c2200ec029155200a400c801d14320094045809481973fa40bb4097889a05dc24185411fd2137c01e8c3c812b120c585408b9432213c450884d22ea148456b8b0b0a22407c9c58b010d2a2c24086803d17c212942538afd160611c41ad845f270e0b841c484df10a220944268839097a32241e24025803a09840148b08803b01d40148b071612459c23f8b0b08c62c3429083931602143429f8547109a2b048ba802506be0b2c76f832706622ba417086ef003a04dc1d8811c804b459c1c98b010a1a14fc427884d22ea0c9458687250a4212b423984db270e0cd476f82f10f220f9c1708b010a1a1c9c5868535004a4e4428486d50bb20ec421c86a9090101d650c802980ea00a455b40758116025c141809500522ae424180290116025c1418ab900322a9404a810d109e215c450879b055e08d434a8aa717c24ae4253801b15622aac2368873089a137c03a800e812f00a455b80290116025404b839300322ef455d8ab90a560cb4288853f02c2117c55a803d1555025e0148ab7011600a41c988570f362aec8b18ab8811700a404a80970116215c3cd884f114200645528aaf061e407c1fe8ab9154603c455b40978052025404b808b81162aba04bc0950052213c4508019154a2abc55d8ab7061e143480f852b065a058455c8261156902560148a10811f0c941ca40818512060a037c06f0305014e286835f270a060c26d8ef5109e0cb4450901f16a100a60298029144e00645718b4d00ee120a037c84f11422b8c80f8b4c8053014c513844d0032014c0148325072a289c037804906222b8c597810d007a0a645a7832d06862024415854101020d7c5b78415069a003a040c4df162901be226850d00c305145a740538052014c226801900520984029806f00da0c440308779010208dc00583270c5a0254209820681030984294835f01021444209803d00362c5c57c84df01f50206188853f1dee215c19583290f3606640408ac7011b006c55f4081a0662a4a030c01900520984029806f00da1484294806106be02042888413021a00f48bd83eb0d2a2be41d6816f153d02062948311028a3bdc59980d5007a0faa030c26106220204288841316a200f41968b1700c20d0a040c14509ba14fa037cae50a2201a2036c44d003214340348311028a01b40378779046e0c9c103406f8a1a14a426c8b5080db1434294835f1dee136c195832908ba2b4457c903316a101a61888529089a051477b8ae706560ca40c4903315a9014e13080190a522854514851100d2287c01e808f0a7e014c42b4069a03e22ac029c79b0332283a014c0530052032c5a6402980a60234188808100520d7c0348221165a088417b8ac7012e2cba034c78322a201a4599916d165901a60868b6f083e0a62014c32500da2d1c597810d22da0bdc5a78acf00de065c034856509be2c5401492b880d3043414c832507ea0b3c1688af7015a01a43b380c68103014c1ba806d010201de42b879b00ee0b9a040c50d068901de16b8a9c80db00645714053811a0dd41888077010201b4076818f02221ca4299805302272dbc1058e3306f60fb424f41118a5211fc5a540ed96922cc48b6847505ee2d440b38ad080db0c44046807701020dd4294835f00da14440c7847f1df214fc5a5827d165a213c088810d114202b417086ed04de1cdc3b385d90d2a031c3c6406d80320c4404080ed16922cc48b6810d05ee2d44568811306c20c440cc816f05ae200c2b287e709be2c5c95c91d90d2a01b427e826d07c22be2040c393165a45b42498b3280ef0064046850d00ee03b408a8081203d045600c80ed02272d241cd810385ae2a7a076cae1059a2b9203bc37500320c44286935d0a4201dc07680cf1696130c1cd40ed864a1434188852906be14fc77b884f10ae0bbc3eb879b05ce03b40af80f904c630aa076c69504ca0aec2084077892601da046c37506222894294916d011a28ac5148493144d02b609580ac81cf0a2c1a140c395c22b9c2a581888177113477c40a58652029413e40af85c2)))) (q (q (ReplayFast.packedGroup 6 0x28a40fa8b24809b0074003802900aa0c3c12d800106420e7408b835f0a4e013c02685110a7e213c42b88a10f361cdc34a83fd23b603b406091eb06c6029c037404d80520c84000835f0a4e0e7408b800700da01541878b491b7e28a4073816123b62b4402680c1014d00a608e801d000e0154033877906be02641e680db00522e6c0648149028e03f40288081143e2bbc1688c7c80a328a40288c7c8053001c1e680990a4e0c3c3b680290102029429f88570f360ff45634029800e02643b683cd061e00a401e8ef680cf0d7c075801d01021444003806700f6149c02a830f04b60c845cd80c9021204040a4813b00c2287c1ba816105ee3c041948ac70bb204dc57740eb800e0d7c033807b00aa2d24514937f02061592033c52700aa0c3c0338125010203aa092c04f04b60184293876d0a7e21341878a29164a2cc40b083e905e20492033c46b009e001c3ba80f104ed015609c812f000e01b400e810d073a01541e68b0680ab14a402a801d023214fc42788a1000e096c06d8b0714321de40ab8b0b1dd20c5c39b869504d2129c0338f12827314a4097800700da00741ce8b0b07f22bfa097c00700ee04ba09bd19d0dda0a34164412f823a0d7c585812b81022c02094c11d06be060c29f8a5d08b2310203bc07700f710cc00e407781e2036c3ba80551432055c7ab812b00f5001e0948123000e2c2400e816900ee143c5914077823a0d7c03b801e825304a4003808f022a2d1c225801d10222e6c34a80f902be2cba094c007025200740b48b46825705a400e4129823a0d7c280863f003e213442b879b16120c3c280834305e20bcc591827b165d049617983a082470e7400e411d80020072003c01d00020d7c5a68081165e289c00e8b4d062e00041af8081023a048c09283210a2204348ed81210f0a007c003884f10ae11ac450879b1f2a1cdc13382e68243072c19c8120824b0e7459741238642072c19c800106be02042938c4d073a476c62383f918b60486318823b00f904765848b4d003a00041af808105162cbc1ce8a2709422c8a08ccc49073a3fa200fc527003d045615b801c8227036c027846b1eae07e45124107833a2c04391884d1432036c0ab83e91a360e82063c82f065e13c416f40338b7a1194091836d020e0f6c03c80c71e4600cc9aa407b864a01ec235411188c611645904105847646a2032c6eb0e39002e005862d0a6616f42dc830500c903f63ef862d05c21bb419b9033025222042dc820281f7228413740f59662060c59d40ed959a154456240eb9636154459640e7861a054a06ec34f15c10196375806481b3177c1688fe481ab1ca4299811280770b7401d405983f60162065c51501f902962268274813b000c0f640998ef6049204bc6e706f902560eb801c80df03d42014069860e0782029c303037d00fe30f80dc804b04b409982588047096404c401d803a008c584401d80462aa4011801d004a00fc02a82310172286201fc03f00462c2a01fc041003a008c012803f0a1e2c1c58685e3272100fe078877504860fea012c023003a2bfa011c023156e14a4011801d155a284422c8019154a0c3c287853f10ae1e6c11a83fd154e2a8c25a8abb01e240cc55c85511569008e0128053007e0064011802500a62b8c19285230a1e01bc05c8459028a01a404a88031012209c415853f09de101c2ec91c30eee059204ac3110332039c1a88aa080d3009403784590032014c5718049003a0e14034406f803200940298ae3141e020c0cc4053804a014c03780830332283c9658a9e80df0094029806f05ce020e404882b016901be16b804100d3283c2468a9a80a7143c00c8a15091a01a4570405185ae0b445ba40258032007401180531b7e2b645928a1d004a2f84028869507ee0b0c5764025853a009202ec2330eea0272029c023003a2c8c50e805300a20e942714053881208cc562861b0365014650e8b27089a0512011c023010601bc01fc03f169900f61958ad0804700f41af8527021a0a6405b83250106143c037851d00a20064571805d012a008c3bb91510bb20eac0298459142501763978297042e022c42b879b00b9008e19280950eee008a04ac3110116213c42b87d70f364be411a82ef142e116c57a408b8a4e4a5c5a34083803a2c8c037c35f00a200f4036801d1b7e0c44293806f0106022c96582551425022e5148ad108b2054a041c01900a200f4293806f010601b400e808b2066025496581a7083502566df831100520e6457c408b81160fe49658a2481172d242468a28810701b40758ae480df149c028803d00da00746df8311164a01bc1508fb31dea0b6c77b8b2109be176421f8779161e16f411e868080df014401e806d003a2c942938a1d08fe2c84819839f017501b61928396807b0d7c00c801d00a200f45918f7f09c6149c29e884f10ae22843cd802500da01bc598406d8032148c1928ae3046a01761138a27159e2bdc97c848d07ae029201ec01d00a2006401e835f003a138c00c852700ba01b422c8a1500eb287c0408a2880db14fc20d884f14522cc4450848d00da0ba2030cb49165a0204570405d8a4e0074271877522a21764078837300a70c4429f8ef7109e0bbc19587d703c602e4509403d95b22c7458d803d0306215c3cd8227046a020c562405180a200741af805300ba018419692f91012) (q (ReplayFast.packedGroup 6 0x19c2004061800e007403781150a4e072c1908001022214fc5838aff1616213442783f90bbe45d44508ad70e664e1c16e8695033d010e00e80070a9a001c00e806f0a460c8403081f705460b0457f859101821164021806a80c30444030406f8a1e2bfa035c1150a4e000429f884d22ea4e1a030c1150a4e2c1c57f80b50a1e21344279175105e0eda01ec007003a0454000803d164e048c0e1854d16662b9c0408b50807b04542938007003a072c190800d0002143c22c853f109e215c450879b161a00f45a8826f17b20f742ec86951696105c11d80c105fe07fc0308ae7102e2bec07f8aa080c3001c00e8321022a000411a808115f62ccc021810d0b26129a01ec001022a143c293800d08b214fc58688570f3600f417384c315cd013e01380170071010e0e583350816010c025c23b03960cd4205810502fa012c0ff400d944e001c00e8115001a013c0308a19065a285451481c300d6144450b86dd00524a2a027c01d001a07ec50a400d80c2013c08a8a19065a00c403781231e1e285c00e832123b6030408b810d0246147400381cb066a02b400680270daa02bc94592a7013e08ec233406f80ea0452033d2a7015d013e003801d06420af429180051432013c35b8ef123d617dc23b8012809f0074003854d20de0184187804f26b901860008a2a80bf180c0b582a280ab0b44065403b8a560cb41c540078076001c5688189003a0adc0408ac7142600045698123158201545624007803a00ec00383b3159d015622c818e80a304ac56b403b80a205cc01d40518076000400e82b700aa2ccc0918b27161a11641428ef900a1015600e82b70002060c42b879b00aa014600e80070c7e000426b8b4e807700045158333000e00ec50f8123000228ac50c82e5143900ee00e82b7000228ac01d8a290a22289c190818309b602044278f39142a228436e810b05c6285c80b83c3143100ee1d98a268033116425a40078002001c00c8184803f007415b81c300c1006600c8123003d006608a801f000e00ec00c813d00be0144209854680bf04f40008b330306215c3cd803d00aa2d4201dc0070076017c209854703122b440408ac680bf001c00f803b003a014623188110d2a05cc56383bf02bd00ee293800115a62ccc573850d09b600ec08d401f803e000408e9385000e019c5938ad300a2143c94b88570f36017c00080bd15f62a8407f8b0c80cf01bc2a380671b7d01be0c48ac50a1e00ec56040678a36000405885d9064a3bc40f4405180022b9c593850f00762c3200fc001023a4e1400384e3080a213442b91750f36007c09e854700a2017e12f80559dfe2c32028c001000e138c08e9385080a21348ba88570f36007c09e8547007b006400081fb169d007e00080c309c600ec00f9019158100ee00082850715007e0008ad3161a0c3c1fe4007822a00049c08a25142628ac80c88b51056060c50f815902462872000c03b0032007c3948001067210c42ff85f30155000601d8019038600f400083130a22001c0c4832b0076006415b852700523bda000c007031200f4195803b00320adc2938001003e014479e819d164a36fc9bf8b3101ea3bd4239884d05da0bac1e4405182d22d3201ec03b0032070c01d8019056e149c00f803d0a222c240ce812915fe2c0426d8106807b00ec00c801f16123cf4585403b80aa00f400e801f079a00ec15b8527000e0d041908121082e476c2ec876d07e214f442780fb15c901361908401233900f600e803b056e001c0c48055009a001c195803c809b001c50a403d81762b9201dc169003f007c0268729007a019c00c8339139a00ec15b852715ea01440e1804f0a7e143c2888c9a803f019c00c805f009a1ca401e8339139a00ec15b8af500a2070c00f850f1931014642b879b160e03fc54d404d80a2013401e806700de1ca400c8339139a00ec15b852703960c6c0e1810b2436013c1c1807100ee14fc285876d02b632540f7807c80ef213c42b88a10f3601dc19480ff1df22a7a03bcaed07ba2be2026c05100de1ca401e806700320ce44e6803b056e070c2938549252e013400f405180ce006402f806f0e5200f419c89cd0076006415b81c30a92014201dc31b05ba074401d824d0f0e40a40c0406f80ce006415b85270636070c037811904f214fc426884f104e2c2c3918aff0bbe15441f491ad05d60e8405b91dc80df019c00c805f1611019e0038ae1003a019c02a803d03960c8400382b70a4e01b45cd80c90a420e740848a1515ca104c56d84630e460c4c29f8ef91e02213417885d9074208141f3840e80db2b641c38ae480cf00f4078800715c501560038ad6807b001c01e801d056e015403381c3000e00f40c4801d056e0154036832b02223be417b8b4880db149c1958a290a220c4c1ba8ef680ab001c00e8055007a06243ba843300be044c17b8a1480cf06241958a1515ca0a7c5704055800e00f40c48a2705ee2d1a028c08b164501362888c9c807b00f408a8527009a001c00e8119160e2864231853f109a20bc0c481db15fd013603b8b08807b001c56b81c3003900a622681a6800f007401e8511009a00a402a830f000e0f3415b852700a2113429f88570f3608d41fe808c80a300a41ce8007009a015450e801b142e020c11a403d803a0134003802900da0154187839d079a0adc01e85271b7e) (ReplayFast.packedGroup 6 0x38bc334871c80370004003835f0422004400681cb000a0c840f281d50046056c09a81eb06020064155823b24090046000800d000a001c1af801d06420f3401b85330dd6084400981330286050409d812d004a2e6c200827125de11ac8ed815b0e36142c1548b670022037c9a6844f194900460008a5f150a2a0c53892ff02f50036003835f003a0c8400d8021004e04cc0a0813b025a0cec200815b09f200e400684cd02ba05c4008400d800e0d7c0138133003a050c19080050036008409d812d0802056c2858b9b00622efc34a8003001a0004527803b1509009e003835f003a006c01080270dde0cec00c803317360032019c32102120404011850703f900c6000802d8556288a013c001000e0d7c190801d0036008400981e503aa14940118b9b02b604d45b3800d000229245438629004d008e084810100710086098809f034a021a00dc001000e0d7c00e85330dd60844169801302860504096840116ce006c2de877900c9006e1228eb90031004e26981e503aa11f40274005800e0d7c00e80a104360e9406784d503ca006c02b83eb005a47b4291800500420214051802301e6004c10e40238a46072c00283b30e4e0c848d391e5041a008c112934e805b0ecc236802d003f003400c401b8002001c1af801d0142086c0f280cf0a4600141d283b30e4e0844051801b003e1c34009861b0c761534149846b07ca0224023814700720a645b39305016e1494013800306ca0b9c400880722ea1ebc3ac80e9089e32da013c001149e297c1398a86803f028410d82110a460014106809704ae0c1c20083ef004d004e354873d258a004a00dc00706be028410d821103ca148c00282e1026a014c248400d80022b2c58f82f51689001e000801f00022b7c0008033003a000c0068317000e006400d803106824bfc5798ab305a20d2402183e316561a545a2810d072213f4069403180a200041e680311689006e000872f000e0824155801b25fe012c4928b3f15e62acc12582d1046a17841a480431002201c04d8b2b0d2a1a6c34c87eb0f32071c08684a723d64ae41bc84fd08ee2c4c03884610f6e192c32786d50b2a16ac42382a500c6047c77d404b8002006c1ce8b9b01f22bcc02a8b2a8037000418b92ff167e2bcc00d8b1e8067000400e82e1000e000c0068317095a012c819836500b20d045a28a9904a614bc16b8349067e2cac4008033263e45d4807902109661b54805876711650166003801d0006012c006801900a200048198365062e08ec02c8b1f15322cac28b82d70d3a3faa02cc1cb06420cd4033404b80020074170800700060034025801900b22cfc55985e100be407c7da8b2b0d2a043425388730079017e455879b0002066454c405980021cbc155839d17360d8c59580f904921a7428a87d505ae2a62025c001003a0b840038003001a1cbc00c82ab077a1bb43b3846b009601460008ab3261a2c7a025c001066a1cbc19081cb0802102c8ed8b3f163e2cac22785170bbe14b41f484730ff637b4616869d1be5010e18b833f06ae13b4077403b8586295a014ce9909cd0036014800c806300c45794029800200a4001801d007601045598789167d00f60008ab3048e4a6c54c403b8002001c0148003065a007415e8b3f1dbe22dc3cd8587153100a6000801d1686000400380f11689001e00380290057000400fc01f144500a60008ade803f00040e0401b8a2e0362003c001003a007c5658003144600a400383170e4600ac55981c521022c7c0198b1325c20004511801b15e608d406880c7100100ae0008acb14460c841ce91db163e02dc77f88070f5e3ffa014c003000e007c000836f15962cfc0008eff01c2200c58f839d1566097419e401f8006001c000836f18722caa00ec0011681001e000801f003a001c0018be706de2f94130903b07662f7c2ec8bb5017200ac5af401f8002292400ec001168600040038003003200745a0826107663c5a00ec001168a05a4047877715662c7c8a880b90bb240f43ed87ff168210845958513206100660008a22800f001c006c0011685001e00380011595001e0008003061e001c2978359167d001e0008b45144602a43ba8b4080072c14000c00d000e007401e80430002048c0e183410a9a104c00f84630076063c57240018086045404a80011b7e006400180290c7e012c22c83531649012e31f832d25161b741a98af8805336fc196852702224a2c29f86dd109e2be45768af511420f72001c01900860454003801d0002149c0e58321012a000c572806d06a500660218115003a00046df8031005200645764029865a001c0e58321066a014411d802910d6186c082804b00fa068c00b84e7035e0f62028c1110969000600e80510002016428784e325ca2b6202cc01d00020ecc02f805100860cb403084591645000602f805100860cb400e80010222018428784e315b201642b04061803a045494586dd15ee07ec56a405f80a2148c3938043000e0074190881715b2143c02f80dc80a3096c291801d0642001c02f8043061e044425a850f22da2c82021c01d022a010c0308123038601445854061800e007408a806100de072c1908ad70007042c16e878700060dc2030c04300c20454035806f80022bfc9c387f5029501ae12d801d000e08ec0e58321022a0cd458580511612019e08691db015a))) (q (ReplayFast.packedGroup 5 0xf456f40158002297c0008a711486017454187e9150d004e1688042802300040288b42801f0be406b800f07720ed4892400f87824ba2006c0011689002e0008bba801300045e08a5f17ea2dec621816f08aa003a002c001000e0d7c00e8321000a002c0e580090dd6086c00c82ab012615cc11d841703fe03140a8908500fe01cc5d4856f002d00260058005001a08ec003835f00120c8492e8f19210a00a4026400d80020074002800b000e0d7c004800d005a072c190800706be0ce41e6878b1e3242140598633043208b402681af041e183c29081a8801b001c1af801d000a002400580cd0642148c05083b3074a03c42a684d508d60a4c842815b028e0034001829500020d941f285a9167e00fc5a2400d8002297c5438a7115060d94120400b81b60012004c1310aa90016000801d0642001c1af80050012002c37780190556024c0068013039608ec012400d80020074003835f0016001400486ef00320aac04986e7001a0c8400a801303960d0411d8417005e0dfc0dd8b6702a2004400bc4690379004e0008009000e0d7c00e800b0dde006436a8b4515e62b2c10a8a98802300048578f7d214e0d9c856400b800200240068005000e0d7c00e832100220064155800b047607cc0a18141025a100402684e71c5e17cc33286690361002e00080050012001c1af801d001a00441f5801905560c8419d800b0286050409d812d0802056c27c8039002e2d9c75c843d0642476c0968271230a027402d400b800e0d7c00881e500462e6c0054011800200240068005000e0d7c00e8321002a04c426a81e503aa021403c801905560044017837f08d2002c0e5823b045e038c717830102a2053c009855903260634908870f0041004e00081bb0035004619092cd01920e743028429230a3f042c2871a8017007c004c00d000e0d7c00e83210a661bac004804500250026000800706be007437585330e520034002813109aa07940ea8079003200443bc800b00ca1c54966800908d22a64589809105f1008600083bb04462e1a008c00706be007400886eb0a66049c09884d509a64da41b1801900f20054006846d0042054401a4021800202a42368b9b029e0dfc389824501c6006e06b8b1280231bac2998133041e46ec0428012801b0004002801d0642001c1af800d0396004400d86ef00420064155823b0126009620b804d03fe03140a88025025a03da012c23b060201a2010c0010dde1b540e5801502620e3c04f856f010e064401082ab0476024c0ff40218002293c52f83c714ad006e0008011001a0014003835f003a0c84108801b02860504096840100320aac11d85bd082e) (q (ReplayFast.packedGroup 3 0xe0008003000a00260088a228007000400e80050526000c0048a5f14f601040008a6514e20d74521800706be11bc02e8a83150e114c2f185772246447488c88070e7a1e640db80e5001d002600e804100020a4c0018005009211bc0058009186d002e002800706be00741498003001600340008147053202dc044800b00ba0d941a188070f5e324c074400d800e0d7c237800100ba0d941a183eb000202a4149880122ea003400a85d908221c3400781e718f50056401882700022acc5958b13167e2c7c05c810e80070014024800706be00740208015000600640a680168033000400180a908d60f9438980178002) (ReplayFast.packedGroup 2 0x158001160a00040048003003a0014003835f001604345f080d526421a541b283eb15662b7c5a1801315e5002e000800915be2d0c595805f203d00260008003000e0d7c00e8261019e00245278a5f150602fc543400980020074003835f0006033c130826a8007000400e8005000e0d7c00183a50011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38011 : (runProg 6 (evenMask 217) (s38011,get4 s38011 0) p38011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108 h115
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R Z7507 u24 24),(R u1 Z3 1)⟩,⟨Z1144,(R (R Z4699 u60 60) u112 112),Z1144,Z1144⟩,⟨Z1945,Z5611,Z1945,Z1945⟩,⟨Z2774,(R Z6640 u108 108),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z128 65),Z3832,Z7597,(R u65 Z128 65)⟩,⟨Z1348,(R Z4888 u72 72),Z1348,Z1348⟩,⟨Z2133,Z5784,Z2133,Z2133⟩,⟨Z2892,(R Z6856 u108 108),Z2892,Z2892⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R Z4204 u15 15) u79 79),Z7707,(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 Z1489 93),(R (R (R Z5261 u15 15) u79 79) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6084,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3079,Z7082,Z3079,Z3079⟩⟩,⟨⟨Z926,Z4418,Z926,Z926⟩,⟨Z1761,(R Z5373 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z6412,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7230 u24 24),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,Z7528,(R u65 Z25 65)⟩,⟨Z1181,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1181,Z1181⟩,⟨Z1971,(R Z5659 u96 96),Z1971,Z1971⟩,⟨Z2796,(R Z6688 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u76 Z182 76),Z3874,(R Z7622 u64 64),(R u76 Z182 76)⟩,⟨Z1378,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1378,Z1378⟩,⟨(R Z2183 u108 108),Z5816,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2968 u60 60),Z6887,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z4231 u15 15) u79 79),Z7746,(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5281 u15 15) u79 79),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6156,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3105,Z7101,Z3105,Z3105⟩⟩,⟨⟨Z962,(R Z4496 u112 112),Z962,Z962⟩,⟨Z1821,(R Z5401 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R Z6476 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3355,Z7310,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3732,Z7544,(R u1 Z43 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4804 u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u39 Z2032 39),(R Z5718 u96 96),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2841,Z6795,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z3986 u72 72) u84 84),(R (R Z7651 u24 24) u64 64),(R u78 Z281 78)⟩,⟨Z1406,(R (R (R Z5224 u15 15) u79 79) u96 96),Z1406,Z1406⟩,⟨Z2229,Z5942,Z2229,Z2229⟩,⟨Z2989,(R Z6979 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4251 u15 15) u79 79),(R Z7795 u64 64),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R (R Z5304 u15 15) u60 60) u79 79) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6224,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3200,(R Z7127 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R Z1011 u24 24),Z4576,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1837,(R (R Z5459 u96 96) u112 112),Z1837,Z1837⟩,⟨(R (R Z2676 u84 84) u115 115),(R Z6532 u64 64),(R (R Z2676 u84 84) u115 115),(R (R Z2676 u84 84) u115 115)⟩,⟨Z3489,(R Z7331 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R Z7572 u24 24),(R u1 Z90 1)⟩,⟨Z1316,(R (R Z4857 u72 72) u96 96),Z1316,Z1316⟩,⟨Z2049,(R Z5752 u96 96),Z2049,Z2049⟩,⟨Z2876,Z6829,Z2876,Z2876⟩⟩,⟨⟨Z357,(R Z4034 u72 72),(R (R Z7670 u24 24) u108 108),Z357⟩,⟨(R u76 Z1449 76),(R (R Z5243 u15 15) u79 79),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2253,Z6012,Z2253,Z2253⟩,⟨(R Z3021 u60 60),Z7039,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4297 u84 84),Z7844,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1730,(R Z5340 u84 84),Z1730,Z1730⟩,⟨(R u113 Z2516 113),(R Z6292 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3244,Z7174,Z3244,Z3244⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4655 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1868 u108 108),(R Z5567 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2749,Z6588,Z2749,Z2749⟩,⟨Z3538,(R Z7376 u64 64),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,Z7512,(R u1 Z9 1)⟩,⟨Z1148,(R Z4708 u112 112),Z1148,Z1148⟩,⟨Z1950,Z5616,Z1950,Z1950⟩,⟨Z2778,(R (R Z6651 u64 64) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z141,Z3848,Z7601,Z141⟩,⟨Z1353,(R (R Z4898 u60 60) u72 72),Z1353,Z1353⟩,⟨Z2151,(R Z5797 u112 112),Z2151,Z2151⟩,⟨(R u113 Z2927 113),(R Z6862 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R (R Z4210 u15 15) u79 79) u96 96),Z7725,(R u78 (R u76 Z496 76) 78)⟩,⟨(R u93 Z1495 93),(R (R (R (R Z5265 u15 15) u60 60) u79 79) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6100 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3085,Z7086,Z3085,Z3085⟩⟩,⟨⟨(R Z931 u84 84),Z4430,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u39 Z1770 39),(R Z5378 u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2553 113),Z6428,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3318,(R Z7247 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R Z7532 u108 108),(R u65 Z29 65)⟩,⟨Z1186,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1186,Z1186⟩,⟨Z1975,Z5671,Z1975,Z1975⟩,⟨(R u39 Z2807 39),Z6704,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R Z7634 u24 24),(R u1 Z200 1)⟩,⟨Z1388,(R (R (R Z5211 u15 15) u79 79) u96 96),Z1388,Z1388⟩,⟨Z2187,(R Z5851 u60 60),Z2187,Z2187⟩,⟨Z2973,Z6918,Z2973,Z2973⟩⟩,⟨⟨(R Z538 u15 15),(R (R (R Z4235 u15 15) u79 79) u112 112),(R Z7758 u64 64),(R Z538 u15 15)⟩,⟨(R u29 Z1554 29),(R (R Z5292 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6172,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7110 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z986 u84 84) u115 115),(R Z4532 u96 96),(R (R Z986 u84 84) u115 115),(R (R Z986 u84 84) u115 115)⟩,⟨Z1825,(R (R Z5408 u84 84) u112 112),Z1825,Z1825⟩,⟨Z2628,(R (R Z6492 u24 24) u64 64),Z2628,Z2628⟩,⟨Z3375,Z7314,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,Z7552,(R u65 Z63 65)⟩,⟨Z1254,(R (R Z4821 u72 72) u112 112),Z1254,Z1254⟩,⟨(R u39 Z2037 39),(R Z5723 u96 96),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6806 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),(R Z3998 u72 72),(R Z7655 u24 24),(R u78 Z293 78)⟩,⟨Z1410,(R (R Z5229 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2233,Z5968,Z2233,Z2233⟩,⟨Z2993,(R Z6985 u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4266 u84 84),(R (R Z7802 u64 64) u108 108),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1659,(R (R Z5308 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u49 Z2493 49),Z6244,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3208,Z7137,Z3208,Z3208⟩⟩,⟨⟨(R u29 Z1057 29),Z4595,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,Z5474,Z1847,Z1847⟩,⟨Z2681,(R Z6543 u108 108),Z2681,Z2681⟩,⟨Z3498,(R Z7335 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,Z7578,(R u1 Z100 1)⟩,⟨Z1327,(R (R Z4865 u60 60) u72 72),Z1327,Z1327⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5758 u60 60),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2880,Z6836,Z2880,Z2880⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4039 u60 60) u72 72),(R Z7679 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),(R (R (R Z5247 u15 15) u79 79) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),(R Z6028 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3029,(R Z7052 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4303 u60 60) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z5348 u84 84),Z1736,Z1736⟩,⟨(R (R u113 Z2521 113) u115 115),Z6364,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3255,(R Z7203 u24 24),Z3255,Z3255⟩⟩,⟨⟨Z1124,(R Z4663 u60 60),Z1124,Z1124⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5580 u112 112),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2756,(R Z6604 u108 108),Z2756,Z2756⟩,⟨Z3566,Z7490,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,Z7516,(R u1 Z16 1)⟩,⟨(R Z1170 u24 24),(R (R (R Z4769 u15 15) u72 72) u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1961,Z5636,Z1961,Z1961⟩,⟨Z2782,Z6664,Z2782,Z2782⟩⟩,⟨⟨Z160,Z3854,(R Z7605 u108 108),Z160⟩,⟨Z1357,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1357,Z1357⟩,⟨Z2157,Z5801,Z2157,Z2157⟩,⟨(R u113 Z2939 113),(R Z6866 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4216 u15 15) u79 79),Z7733,(R u76 Z500 76)⟩,⟨(R u29 Z1502 29),(R (R Z5270 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),(R Z6124 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3093,Z7091,Z3093,Z3093⟩⟩,⟨⟨Z936,(R Z4450 u112 112),Z936,Z936⟩,⟨(R (R Z1812 u103 103) u115 115),(R Z5383 u84 84),(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R u113 Z2557 113),Z6444,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3323,Z7266,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7536,Z35⟩,⟨Z1196,(R (R Z4787 u72 72) u84 84),Z1196,Z1196⟩,⟨(R u39 Z1987 39),(R (R Z5699 u60 60) u112 112),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2822,Z6734,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R Z7638 u24 24),(R u65 Z232 65)⟩,⟨Z1394,(R (R Z5216 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2194,(R Z5860 u60 60),Z2194,Z2194⟩,⟨Z2979,Z6950,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4240 u15 15) u79 79),(R Z7767 u64 64),(R u76 Z547 76)⟩,⟨(R u29 Z1566 29),(R (R Z5296 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6192,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3176,(R (R Z7117 u24 24) u64 64),Z3176,Z3176⟩⟩,⟨⟨Z993,(R Z4546 u96 96),Z993,Z993⟩,⟨Z1829,(R Z5413 u84 84),Z1829,Z1829⟩,⟨Z2651,(R Z6508 u108 108),Z2651,Z2651⟩,⟨Z3412,Z7323,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,Z7559,(R u65 Z67 65)⟩,⟨(R u93 Z1287 93),(R Z4836 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,(R (R Z5738 u96 96) u112 112),Z2041,Z2041⟩,⟨Z2867,(R Z6818 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R u39 Z310 39),(R Z4015 u72 72),(R (R Z7660 u24 24) u108 108),(R u39 Z310 39)⟩,⟨Z1414,(R (R Z5233 u15 15) u79 79),Z1414,Z1414⟩,⟨(R Z2237 u108 108),Z5988,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2997,(R Z7008 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4275 u84 84),Z7810,(R u80 (R u78 Z708 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5312 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2499 49),Z6260,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3229,(R Z7144 u64 64),Z3229,Z3229⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4604 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z5490,Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z6556,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3506,(R Z7339 u24 24),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,(R Z7587 u64 64),(R u1 Z104 1)⟩,⟨Z1335,(R (R Z4871 u72 72) u112 112),Z1335,Z1335⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨Z2884,(R Z6841 u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4192 u15 15) u79 79) u84 84),(R (R Z7686 u24 24) u64 64),(R u65 Z440 65)⟩,⟨(R u29 Z1475 29),(R (R Z5252 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2310 45),Z6052,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3037,Z7058,Z3037,Z3037⟩⟩,⟨⟨Z895,Z4318,Z895,Z895⟩,⟨Z1751,(R Z5359 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z6380,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3261,Z7207,Z3261,Z3261⟩⟩,⟨⟨Z1134,Z4672,Z1134,Z1134⟩,⟨(R Z1920 u103 103),Z5594,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2763,Z6616,Z2763,Z2763⟩,⟨Z3581,(R Z7494 u108 108),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7523,(R u65 Z21 65)⟩,⟨Z1177,(R (R (R (R Z4773 u15 15) u72 72) u79 79) u96 96),Z1177,Z1177⟩,⟨Z1965,Z5641,Z1965,Z1965⟩,⟨Z2786,Z6680,Z2786,Z2786⟩⟩,⟨⟨(R Z165 u12 12),Z3861,Z7609,(R Z165 u12 12)⟩,⟨Z1368,(R (R (R (R Z5203 u15 15) u79 79) u84 84) u112 112),Z1368,Z1368⟩,⟨Z2171,(R Z5811 u60 60),Z2171,Z2171⟩,⟨Z2953,Z6876,Z2953,Z2953⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4226 u15 15) u79 79),(R Z7741 u108 108),(R u78 Z504 78)⟩,⟨(R u29 Z1509 29),(R (R Z5276 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6140,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3101 u108 108),Z7097,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z957,(R Z4470 u96 96),Z957,Z957⟩,⟨(R (R Z1817 u103 103) u115 115),(R Z5397 u84 84),(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u49 Z2578 49),(R Z6460 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3335,Z7285,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7540,(R u1 Z39 1)⟩,⟨Z1200,(R (R Z4792 u72 72) u84 84),Z1200,Z1200⟩,⟨(R u39 Z1999 39),(R Z5713 u96 96),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2836 u103 103) u115 115),Z6756,(R (R Z2836 u103 103) u115 115),(R (R Z2836 u103 103) u115 115)⟩⟩,⟨⟨Z263,Z3950,(R (R Z7642 u24 24) u64 64),Z263⟩,⟨Z1401,(R (R Z5220 u15 15) u79 79),Z1401,Z1401⟩,⟨Z2203,Z5874,Z2203,Z2203⟩,⟨Z2985,(R Z6971 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4246 u15 15) u79 79),(R Z7778 u108 108),(R Z564 u79 79)⟩,⟨(R u93 Z1594 93),(R (R (R Z5300 u15 15) u60 60) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2456 u64 64),(R Z6208 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3182 u64 64),(R Z7121 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1003,Z4561,Z1003,Z1003⟩,⟨Z1833,Z5434,Z1833,Z1833⟩,⟨Z2665,Z6524,Z2665,Z2665⟩,⟨Z3422,Z7327,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R Z7568 u24 24),(R u65 Z71 65)⟩,⟨Z1304,(R (R Z4849 u72 72) u96 96),Z1304,Z1304⟩,⟨Z2045,(R (R Z5745 u96 96) u112 112),Z2045,Z2045⟩,⟨Z2872,(R Z6823 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4028 u72 72),(R Z7664 u24 24),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5238 u15 15) u79 79),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2241,(R Z6001 u108 108),Z2241,Z2241⟩,⟨Z3012,(R Z7015 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u78 Z714 78),(R Z4288 u84 84),(R (R Z7826 u64 64) u108 108),(R u78 Z714 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5322 u84 84) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6276,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3235 u64 64),(R (R Z7157 u64 64) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1102,Z4616,Z1102,Z1102⟩,⟨Z1863,(R Z5502 u112 112),Z1863,Z1863⟩,⟨Z2734,Z6572,Z2734,Z2734⟩,⟨Z3531,(R Z7361 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,Z7592,(R u65 Z118 65)⟩,⟨Z1343,(R Z4875 u72 72),Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z5778,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2888,(R Z6849 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z459,(R (R Z4199 u15 15) u79 79),(R Z7696 u64 64),Z459⟩,⟨(R u93 Z1484 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6068,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3046 u115 115),Z7062,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z905,Z4362,Z905,Z905⟩,⟨Z1755,(R (R Z5366 u84 84) u96 96),Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z6396,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3295,Z7218,Z3295,Z3295⟩⟩,⟨⟨Z1138,Z4692,Z1138,Z1138⟩,⟨Z1937,(R (R Z5605 u60 60) u96 96),Z1937,Z1937⟩,⟨Z2770,(R Z6625 u64 64),Z2770,Z2770⟩,⟨Z3589,(R Z7503 u24 24),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R Z7509 u24 24),(R u1 Z5 1)⟩,⟨Z1145,(R Z4704 u112 112),Z1145,Z1145⟩,⟨Z1946,Z5613,Z1946,Z1946⟩,⟨Z2775,(R Z6644 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z129 65),Z3843,(R Z7598 u108 108),(R u65 Z129 65)⟩,⟨Z1349,(R (R Z4894 u72 72) u112 112),Z1349,Z1349⟩,⟨Z2136,(R Z5786 u60 60),Z2136,Z2136⟩,⟨Z2893,Z6857,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4206 u15 15) u79 79),(R Z7711 u64 64),(R u76 Z488 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z5262 u15 15) u79 79) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6088,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,(R Z7083 u24 24),Z3080,Z3080⟩⟩,⟨⟨Z927,Z4420,Z927,Z927⟩,⟨Z1762,(R Z5375 u84 84),Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6416,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7232 u24 24),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,Z7529,(R u65 Z26 65)⟩,⟨Z1182,(R (R (R (R Z4779 u15 15) u72 72) u79 79) u112 112),Z1182,Z1182⟩,⟨Z1972,(R Z5661 u96 96),Z1972,Z1972⟩,⟨(R u39 Z2797 39),Z6692,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3875,Z7625,(R (R Z190 u72 72) u84 84)⟩,⟨Z1380,(R (R Z5208 u15 15) u79 79),Z1380,Z1380⟩,⟨(R Z2184 u108 108),(R Z5840 u60 60),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2969 u60 60),(R Z6889 u24 24),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z4232 u15 15) u79 79),(R Z7747 u64 64),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1535 93),(R (R (R Z5282 u15 15) u60 60) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6160,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7106 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z979,Z4512,Z979,Z979⟩,⟨Z1822,(R Z5402 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R Z6480 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3357,Z7311,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R Z7545 u64 64),(R u1 Z44 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z4808 u72 72) u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u39 Z2033 39),(R (R Z5720 u96 96) u112 112),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2843,Z6798,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z3988 u72 72) u84 84),(R Z7652 u24 24),(R u78 Z282 78)⟩,⟨Z1407,(R (R Z5225 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2230,Z5956,Z2230,Z2230⟩,⟨Z2990,(R (R Z6981 u24 24) u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4252 u15 15) u79 79),(R Z7797 u108 108),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5305 u15 15) u79 79) u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6228,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3205,Z7128,Z3205,Z3205⟩⟩,⟨⟨Z1042,Z4583,Z1042,Z1042⟩,⟨Z1838,Z5464,Z1838,Z1838⟩,⟨(R (R Z2677 u84 84) u115 115),Z6536,(R (R Z2677 u84 84) u115 115),(R (R Z2677 u84 84) u115 115)⟩,⟨Z3493,(R Z7332 u24 24),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7573 u24 24),(R u1 Z91 1)⟩,⟨Z1321,(R Z4859 u72 72),Z1321,Z1321⟩,⟨Z2050,Z5754,Z2050,Z2050⟩,⟨Z2877,Z6831,Z2877,Z2877⟩⟩,⟨⟨Z360,(R Z4035 u72 72),(R (R (R Z7672 u24 24) u64 64) u108 108),Z360⟩,⟨(R u76 Z1455 76),(R (R (R Z5244 u15 15) u60 60) u79 79),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6016,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3023 u60 60),Z7040,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4299 u84 84),Z7846,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1733,(R Z5342 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2517 113),Z6352,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3245,Z7175,Z3245,Z3245⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4656 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1869 u108 108),(R Z5577 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2750,Z6592,Z2750,Z2750⟩,⟨Z3540,(R (R Z7382 u64 64) u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3619,Z7513,(R u1 Z10 1)⟩,⟨Z1161,Z4719,Z1161,Z1161⟩,⟨Z1951,Z5618,Z1951,Z1951⟩,⟨Z2779,(R (R Z6652 u64 64) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z147,Z3849,Z7602,Z147⟩,⟨Z1354,(R Z4899 u72 72),Z1354,Z1354⟩,⟨Z2152,Z5798,Z2152,Z2152⟩,⟨(R u113 Z2928 113),(R Z6863 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R (R (R Z4211 u15 15) u79 79) u96 96),(R Z7726 u64 64),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u93 Z1497 93),(R (R (R Z5266 u15 15) u79 79) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6108,Z2329,Z2329⟩,⟨Z3087,Z7087,Z3087,Z3087⟩⟩,⟨⟨(R Z932 u84 84),Z4442,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u39 Z1771 39),(R (R Z5379 u60 60) u84 84),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2554 113),Z6432,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3319,Z7249,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,Z7533,(R u65 Z30 65)⟩,⟨Z1191,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1191,Z1191⟩,⟨Z1976,(R Z5675 u112 112),Z1976,Z1976⟩,⟨Z2809,(R Z6708 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R Z7635 u24 24),(R u65 Z221 65)⟩,⟨Z1390,(R (R Z5212 u15 15) u79 79),Z1390,Z1390⟩,⟨(R Z2188 u108 108),(R Z5853 u112 112),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2975,Z6946,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z541 76),(R (R (R Z4236 u15 15) u79 79) u112 112),Z7761,(R u76 Z541 76)⟩,⟨(R u29 Z1555 29),(R (R (R Z5293 u15 15) u79 79) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z6180,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7111 u24 24) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z988 u115 115),(R (R Z4535 u96 96) u112 112),(R Z988 u115 115),(R Z988 u115 115)⟩,⟨Z1826,(R (R (R Z5409 u60 60) u84 84) u112 112),Z1826,Z1826⟩,⟨Z2647,Z6496,Z2647,Z2647⟩,⟨Z3378,Z7318,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7554,(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),(R Z4826 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2038 39),(R Z5734 u96 96),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6807,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4000 u72 72),(R Z7656 u24 24),(R Z296 u72 72)⟩,⟨Z1411,(R (R (R Z5230 u15 15) u79 79) u112 112),Z1411,Z1411⟩,⟨Z2234,Z5976,Z2234,Z2234⟩,⟨Z2994,Z6989,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z605 76),(R Z4267 u84 84),Z7805,(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5309 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),(R Z6248 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3209,(R Z7138 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u93 Z1070 93),Z4600,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R Z5476 u112 112),Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R Z6544 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3500,(R (R Z7336 u24 24) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,Z7579,(R u1 Z101 1)⟩,⟨Z1328,(R Z4866 u72 72),Z1328,Z1328⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5768,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2881,(R Z6838 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z406,(R Z4042 u72 72),(R Z7680 u24 24),Z406⟩,⟨(R u29 Z1471 29),(R (R Z5248 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2299 45),Z6032,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3031,Z7054,Z3031,Z3031⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4304 u60 60) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R Z5353 u84 84),Z1737,Z1737⟩,⟨Z2522,Z6368,Z2522,Z2522⟩,⟨Z3258,Z7204,Z3258,Z3258⟩⟩,⟨⟨Z1127,(R Z4664 u60 60),Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z5588,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,Z6608,Z2757,Z2757⟩,⟨Z3572,Z7491,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7520,(R u1 Z18 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z4770 u15 15) u72 72) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1962,(R Z5638 u112 112),Z1962,Z1962⟩,⟨Z2783,Z6668,Z2783,Z2783⟩⟩,⟨⟨(R Z162 u12 12),Z3855,Z7606,(R Z162 u12 12)⟩,⟨Z1358,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1358,Z1358⟩,⟨Z2158,(R Z5807 u112 112),Z2158,Z2158⟩,⟨Z2942,(R Z6867 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4218 u15 15) u79 79),(R Z7734 u108 108),(R u76 Z501 76)⟩,⟨(R u29 Z1504 29),(R (R (R Z5272 u15 15) u79 79) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z6128,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3096,(R Z7094 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z941,(R Z4452 u112 112),Z941,Z941⟩,⟨(R Z1813 u103 103),(R (R Z5385 u84 84) u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6448 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3324,Z7269,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,Z7537,(R u1 Z36 1)⟩,⟨Z1197,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1197,Z1197⟩,⟨(R u39 Z1989 39),(R Z5700 u112 112),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2828,(R Z6736 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R Z7639 u24 24),(R u65 Z233 65)⟩,⟨Z1395,(R (R (R Z5217 u15 15) u79 79) u112 112),Z1395,Z1395⟩,⟨Z2197,(R (R Z5863 u60 60) u112 112),Z2197,Z2197⟩,⟨Z2982,Z6951,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z548 76),(R (R (R Z4242 u15 15) u60 60) u79 79),(R Z7769 u108 108),(R u76 Z548 76)⟩,⟨(R u29 Z1568 29),(R (R Z5297 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z6196,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3179 u64 64),Z7118,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z997,(R Z4552 u96 96),Z997,Z997⟩,⟨Z1830,(R (R Z5415 u60 60) u84 84),Z1830,Z1830⟩,⟨(R Z2652 u60 60),Z6512,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3413,Z7324,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7560 u64 64),(R u65 Z68 65)⟩,⟨(R u93 Z1292 93),(R Z4837 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2042,(R Z5739 u96 96),Z2042,Z2042⟩,⟨Z2868,(R Z6819 u24 24),Z2868,Z2868⟩⟩,⟨⟨(R u39 Z316 39),(R Z4016 u72 72),(R Z7661 u24 24),(R u39 Z316 39)⟩,⟨Z1415,(R (R Z5234 u15 15) u79 79),Z1415,Z1415⟩,⟨(R Z2238 u108 108),Z5992,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2998,(R Z7009 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4276 u84 84),(R Z7811 u64 64),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5314 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),Z6264,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3232 u64 64),(R Z7145 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4606,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,(R Z5499 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z6560,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3512,(R Z7340 u24 24),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,Z7588,(R u65 Z115 65)⟩,⟨Z1337,(R Z4872 u72 72),Z1337,Z1337⟩,⟨(R u45 Z2084 45),Z5773,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2885,Z6842,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4195 u15 15) u79 79),(R (R Z7687 u24 24) u64 64),(R u65 Z441 65)⟩,⟨(R u29 Z1476 29),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),(R Z6056 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3038,Z7059,Z3038,Z3038⟩⟩,⟨⟨Z897,(R Z4326 u96 96),Z897,Z897⟩,⟨Z1752,(R (R Z5360 u60 60) u84 84),Z1752,Z1752⟩,⟨(R u49 Z2526 49),Z6384,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,Z7209,Z3263,Z3263⟩⟩,⟨⟨Z1135,(R Z4676 u112 112),Z1135,Z1135⟩,⟨Z1924,Z5596,Z1924,Z1924⟩,⟨Z2764,Z6617,Z2764,Z2764⟩,⟨Z3582,Z7495,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7524 u108 108),(R u65 Z22 65)⟩,⟨Z1178,(R (R (R Z4774 u15 15) u72 72) u79 79),Z1178,Z1178⟩,⟨Z1967,(R (R Z5644 u60 60) u112 112),Z1967,Z1967⟩,⟨Z2787,Z6681,Z2787,Z2787⟩⟩,⟨⟨(R Z166 u12 12),Z3866,Z7610,(R Z166 u12 12)⟩,⟨Z1369,(R (R (R Z5204 u15 15) u79 79) u84 84),Z1369,Z1369⟩,⟨Z2179,Z5812,Z2179,Z2179⟩,⟨Z2964,(R Z6877 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z505,(R (R Z4227 u15 15) u79 79),Z7742,Z505⟩,⟨(R u93 Z1531 93),(R (R Z5278 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),(R Z6141 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3102 u108 108),Z7098,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z958,Z4474,Z958,Z958⟩,⟨Z1818,(R (R Z5398 u84 84) u112 112),Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R Z6464 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3339,Z7307,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,Z7541,(R u1 Z40 1)⟩,⟨Z1231,(R (R Z4795 u72 72) u84 84),Z1231,Z1231⟩,⟨(R u39 Z2000 39),(R (R Z5714 u60 60) u96 96),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R Z2838 u103 103) u115 115),(R Z6778 u64 64),(R (R Z2838 u103 103) u115 115),(R (R Z2838 u103 103) u115 115)⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z3982 u15 15) u72 72) u79 79),(R Z7643 u24 24),(R Z268 u14 14)⟩,⟨Z1403,(R (R Z5221 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2209,Z5890,Z2209,Z2209⟩,⟨Z2986,(R Z6972 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4247 u15 15) u79 79),(R (R Z7781 u64 64) u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5301 u15 15) u79 79),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2457 u16 16),Z6212,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3183,Z7122,Z3183,Z3183⟩⟩,⟨⟨Z1004,Z4564,Z1004,Z1004⟩,⟨Z1834,(R Z5438 u112 112),Z1834,Z1834⟩,⟨Z2668,Z6528,Z2668,Z2668⟩,⟨Z3427,Z7328,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z87,Z3767,(R Z7569 u24 24),Z87⟩,⟨Z1307,(R (R Z4850 u72 72) u96 96),Z1307,Z1307⟩,⟨Z2046,(R (R Z5747 u60 60) u96 96),Z2046,Z2046⟩,⟨Z2873,(R Z6824 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4030 u72 72) u112 112),(R (R Z7666 u24 24) u64 64),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5240 u15 15) u79 79),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2243,(R Z6003 u108 108),Z2243,Z2243⟩,⟨Z3015,(R (R Z7021 u64 64) u108 108),Z3015,Z3015⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4289 u84 84),(R (R Z7829 u64 64) u108 108),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1712,(R (R Z5324 u60 60) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z6280,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3237,Z7165,Z3237,Z3237⟩⟩,⟨⟨Z1114,Z4619,Z1114,Z1114⟩,⟨(R Z1865 u108 108),(R Z5527 u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2736,(R Z6576 u108 108),Z2736,Z2736⟩,⟨Z3533,Z7362,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3827,Z7593,(R u65 Z125 65)⟩,⟨Z1344,(R (R Z4884 u72 72) u112 112),Z1344,Z1344⟩,⟨(R u109 Z2121 109),(R Z5779 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2889,Z6850,Z2889,Z2889⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4200 u15 15) u79 79),Z7702,(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1485 93),(R (R Z5257 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6072,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3047 u115 115),Z7064,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z906,Z4366,Z906,Z906⟩,⟨Z1756,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z6400 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3301,Z7219,Z3301,Z3301⟩⟩,⟨⟨Z1140,(R Z4694 u112 112),Z1140,Z1140⟩,⟨Z1940,(R Z5606 u96 96),Z1940,Z1940⟩,⟨Z2771,(R Z6628 u64 64),Z2771,Z2771⟩,⟨Z3591,(R Z7504 u24 24),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R Z7510 u24 24),(R u1 Z6 1)⟩,⟨Z1146,(R Z4706 u112 112),Z1146,Z1146⟩,⟨Z1947,(R Z5614 u60 60),Z1947,Z1947⟩,⟨Z2776,(R Z6648 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z130 65),Z3845,Z7599,(R u65 Z130 65)⟩,⟨Z1350,(R (R Z4896 u72 72) u112 112),Z1350,Z1350⟩,⟨Z2144,(R Z5787 u60 60),Z2144,Z2144⟩,⟨(R u49 Z2895 49),Z6860,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4207 u15 15) u79 79),(R (R Z7717 u64 64) u108 108),(R u76 Z489 76)⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z6092,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3082,Z7084,Z3082,Z3082⟩⟩,⟨⟨Z928,Z4422,Z928,Z928⟩,⟨Z1763,(R Z5376 u84 84),Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6420,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7239,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3656,(R Z7530 u64 64),(R u65 Z27 65)⟩,⟨Z1183,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1183,Z1183⟩,⟨Z1973,Z5666,Z1973,Z1973⟩,⟨Z2802,Z6696,Z2802,Z2802⟩⟩,⟨⟨Z194,Z3876,(R Z7626 u64 64),Z194⟩,⟨Z1382,(R (R Z5209 u15 15) u79 79),Z1382,Z1382⟩,⟨(R Z2185 u108 108),(R Z5843 u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2970 u60 60),Z6903,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4233 u15 15) u79 79) u112 112),(R Z7748 u108 108),(R Z536 u12 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5283 u15 15) u79 79),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2382,Z6164,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7107 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z984 u84 84) u115 115),(R Z4515 u96 96),(R (R Z984 u84 84) u115 115),(R (R Z984 u84 84) u115 115)⟩,⟨Z1823,(R Z5404 u84 84),Z1823,Z1823⟩,⟨(R u49 Z2590 49),(R Z6484 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3359,Z7312,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R Z7546 u108 108),(R u1 Z45 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z4809 u72 72),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u39 Z2034 39),(R Z5721 u96 96),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2846,Z6800,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z290 78),(R Z3990 u72 72),(R (R Z7653 u24 24) u108 108),(R u78 Z290 78)⟩,⟨Z1408,(R (R Z5226 u15 15) u79 79),Z1408,Z1408⟩,⟨Z2231,Z5960,Z2231,Z2231⟩,⟨Z2991,Z6982,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z599 76),(R Z4262 u84 84),(R Z7800 u108 108),(R u76 Z599 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5306 u15 15) u79 79) u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6232 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3206,Z7129,Z3206,Z3206⟩⟩,⟨⟨(R u29 Z1044 29),Z4584,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1839,Z5466,Z1839,Z1839⟩,⟨(R (R Z2678 u84 84) u115 115),Z6540,(R (R Z2678 u84 84) u115 115),(R (R Z2678 u84 84) u115 115)⟩,⟨Z3495,(R Z7333 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R Z7575 u24 24),(R u1 Z92 1)⟩,⟨Z1322,(R (R Z4863 u72 72) u112 112),Z1322,Z1322⟩,⟨Z2068,Z5755,Z2068,Z2068⟩,⟨Z2878,(R Z6832 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z366,(R Z4036 u72 72),(R Z7675 u24 24),Z366⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z5245 u15 15) u79 79),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6020,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3026,Z7044,Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4300 u84 84),(R Z7847 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,(R Z5345 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2518 113),(R Z6356 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3246,(R Z7176 u24 24),Z3246,Z3246⟩⟩,⟨⟨(R Z1121 u24 24),Z4660,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z5578 u60 60) u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2754,Z6596,Z2754,Z2754⟩,⟨Z3543,Z7390,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,Z7514,(R u1 Z11 1)⟩,⟨Z1167,(R Z4722 u60 60),Z1167,Z1167⟩,⟨Z1956,Z5634,Z1956,Z1956⟩,⟨Z2780,Z6656,Z2780,Z2780⟩⟩,⟨⟨Z148,Z3850,Z7603,Z148⟩,⟨Z1355,(R Z4903 u72 72),Z1355,Z1355⟩,⟨Z2153,(R Z5799 u60 60),Z2153,Z2153⟩,⟨(R u113 Z2933 113),(R Z6864 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R (R Z4212 u15 15) u79 79) u96 96),(R Z7729 u64 64),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5267 u15 15) u79 79) u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2330 45),Z6116,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3089,(R Z7088 u108 108),Z3089,Z3089⟩⟩,⟨⟨(R Z933 u84 84),Z4443,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,(R Z5380 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6436,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3320,(R Z7264 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,Z7534,(R u65 Z32 65)⟩,⟨Z1193,(R (R Z4785 u72 72) u84 84),Z1193,Z1193⟩,⟨(R u39 Z1983 39),(R Z5688 u112 112),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2815,(R Z6712 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R (R Z7636 u24 24) u108 108),(R u65 Z226 65)⟩,⟨Z1391,(R (R Z5213 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2189,(R (R Z5854 u60 60) u112 112),Z2189,Z2189⟩,⟨Z2976,(R Z6947 u24 24),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4238 u15 15) u79 79),(R Z7762 u64 64),(R u76 Z542 76)⟩,⟨(R u29 Z1557 29),(R (R Z5294 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6184,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7112 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z991,(R Z4538 u96 96),Z991,Z991⟩,⟨Z1827,(R (R Z5411 u84 84) u112 112),Z1827,Z1827⟩,⟨(R Z2649 u60 60),Z6500,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3392,(R Z7320 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z7555,(R u65 Z65 65)⟩,⟨(R u93 Z1281 93),(R (R Z4827 u72 72) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2039 39),(R (R Z5735 u60 60) u96 96),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6812,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z300,(R (R Z4006 u72 72) u96 96),(R Z7657 u24 24),Z300⟩,⟨Z1412,(R (R Z5231 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2235,Z5980,Z2235,Z2235⟩,⟨Z2995,(R Z6991 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4270 u84 84) u96 96),Z7806,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5310 u15 15) u60 60) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),Z6252,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3211,Z7139,Z3211,Z3211⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4602 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R Z5478 u60 60),Z1850,Z1850⟩,⟨(R u49 Z2687 49),Z6548,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3503,(R Z7337 u24 24),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,Z7580,(R u1 Z102 1)⟩,⟨Z1329,(R Z4867 u72 72),Z1329,Z1329⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z5770,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2882,Z6839,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z408 1),(R Z4047 u72 72),(R (R Z7681 u24 24) u64 64),(R u1 Z408 1)⟩,⟨(R u29 Z1472 29),(R (R Z5249 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2301 45),Z6036,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3032,Z7055,Z3032,Z3032⟩⟩,⟨⟨Z883,(R Z4312 u84 84),Z883,Z883⟩,⟨Z1749,(R Z5357 u84 84),Z1749,Z1749⟩,⟨(R u49 Z2523 49),Z6372,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3259,Z7205,Z3259,Z3259⟩⟩,⟨⟨Z1132,Z4668,Z1132,Z1132⟩,⟨(R u109 Z1906 109),Z5592,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2759,Z6609,Z2759,Z2759⟩,⟨Z3574,Z7492,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z7521 u64 64),(R u65 Z19 65)⟩,⟨(R Z1173 u24 24),(R (R (R Z4771 u15 15) u72 72) u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1963,Z5639,Z1963,Z1963⟩,⟨Z2784,(R Z6672 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R Z163 u12 12),Z3856,Z7607,(R Z163 u12 12)⟩,⟨Z1359,(R (R (R (R Z5197 u15 15) u79 79) u84 84) u96 96),Z1359,Z1359⟩,⟨Z2159,(R Z5809 u112 112),Z2159,Z2159⟩,⟨Z2946,(R (R Z6868 u64 64) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4219 u15 15) u79 79),Z7735,(R u78 Z502 78)⟩,⟨(R u29 Z1505 29),(R (R (R Z5274 u15 15) u60 60) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z6132,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3099 u108 108),(R Z7095 u24 24),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z945,(R Z4458 u60 60),Z945,Z945⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z5386 u84 84),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u49 Z2576 49),(R Z6452 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3326,(R Z7271 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R Z7538 u64 64),(R u1 Z37 1)⟩,⟨Z1198,(R (R Z4789 u72 72) u84 84),Z1198,Z1198⟩,⟨(R u39 Z1996 39),Z5703,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2834 u103 103) u115 115),Z6737,(R (R Z2834 u103 103) u115 115),(R (R Z2834 u103 103) u115 115)⟩⟩,⟨⟨(R Z244 u77 77),Z3885,(R Z7640 u24 24),(R Z244 u77 77)⟩,⟨Z1396,(R (R Z5218 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2198,(R Z5864 u112 112),Z2198,Z2198⟩,⟨Z2983,(R Z6952 u108 108),Z2983,Z2983⟩⟩,⟨⟨Z554,(R (R (R Z4243 u15 15) u60 60) u79 79),(R Z7775 u64 64),Z554⟩,⟨(R u93 Z1590 93),(R (R (R Z5298 u15 15) u79 79) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6200,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨(R Z3180 u64 64),Z7119,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z998,Z4553,Z998,Z998⟩,⟨Z1831,(R Z5426 u112 112),Z1831,Z1831⟩,⟨(R Z2653 u60 60),Z6516,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3417,(R Z7325 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7565 u64 64),(R u65 Z69 65)⟩,⟨(R u93 Z1293 93),(R Z4839 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2043,(R Z5741 u96 96),Z2043,Z2043⟩,⟨Z2869,(R Z6821 u24 24),Z2869,Z2869⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4023 u72 72),(R Z7662 u24 24),(R (R Z347 u72 72) u79 79)⟩,⟨Z1418,(R (R Z5235 u15 15) u79 79),Z1418,Z1418⟩,⟨(R Z2239 u108 108),Z5996,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2999,Z7013,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4280 u84 84),(R Z7816 u64 64),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5317 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6268 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3233 u64 64),Z7149,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1091,Z4607,Z1091,Z1091⟩,⟨Z1857,(R (R Z5500 u60 60) u112 112),Z1857,Z1857⟩,⟨(R u113 Z2720 113),Z6564,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3527,(R Z7352 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,Z7589,(R u65 Z116 65)⟩,⟨Z1341,(R (R Z4873 u60 60) u72 72),Z1341,Z1341⟩,⟨(R u109 Z2110 109),(R Z5776 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2886,(R Z6847 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4196 u15 15) u79 79),Z7689,(R u65 Z452 65)⟩,⟨(R u29 Z1477 29),(R (R Z5254 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6060,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,Z7060,Z3041,Z3041⟩⟩,⟨⟨Z900,(R Z4350 u112 112),Z900,Z900⟩,⟨Z1753,(R Z5361 u84 84),Z1753,Z1753⟩,⟨(R u49 Z2527 49),Z6388,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3291,Z7213,Z3291,Z3291⟩⟩,⟨⟨Z1136,Z4680,Z1136,Z1136⟩,⟨Z1930,(R (R Z5603 u96 96) u112 112),Z1930,Z1930⟩,⟨Z2768,Z6620,Z2768,Z2768⟩,⟨Z3585,(R Z7500 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z7525,(R u65 Z23 65)⟩,⟨Z1179,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1179,Z1179⟩,⟨Z1968,Z5648,Z1968,Z1968⟩,⟨Z2792,Z6683,Z2792,Z2792⟩⟩,⟨⟨(R Z167 u12 12),Z3868,(R Z7611 u64 64),(R Z167 u12 12)⟩,⟨Z1370,(R (R (R (R Z5205 u15 15) u60 60) u79 79) u84 84),Z1370,Z1370⟩,⟨Z2180,(R Z5814 u60 60),Z2180,Z2180⟩,⟨Z2965,(R Z6880 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z512,(R (R Z4228 u15 15) u79 79),Z7743,Z512⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5279 u15 15) u79 79),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6148,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3103 u108 108),Z7099,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z959,Z4487,Z959,Z959⟩,⟨Z1819,(R Z5399 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2586 49),(R (R Z6468 u24 24) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3351,(R Z7308 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,Z7542,(R u1 Z41 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z4796 u60 60) u72 72) u84 84),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R u39 Z2001 39),(R Z5715 u96 96),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2839 u103 103) u115 115),Z6793,(R (R Z2839 u103 103) u115 115),(R (R Z2839 u103 103) u115 115)⟩⟩,⟨⟨Z270,(R (R (R Z3983 u15 15) u72 72) u79 79),(R Z7644 u24 24),Z270⟩,⟨Z1404,(R (R Z5222 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2210,Z5922,Z2210,Z2210⟩,⟨Z2987,(R Z6974 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4248 u15 15) u79 79),Z7789,(R u76 Z593 76)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5302 u15 15) u79 79),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6216,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3195,Z7124,Z3195,Z3195⟩⟩,⟨⟨Z1005,Z4566,Z1005,Z1005⟩,⟨Z1835,Z5441,Z1835,Z1835⟩,⟨Z2671,(R Z6529 u64 64),Z2671,Z2671⟩,⟨Z3430,Z7329,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R Z7570 u24 24),Z88⟩,⟨Z1309,(R (R Z4852 u72 72) u96 96),Z1309,Z1309⟩,⟨Z2047,(R Z5748 u96 96),Z2047,Z2047⟩,⟨Z2874,(R Z6826 u24 24),Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4031 u72 72) u112 112),(R (R Z7667 u24 24) u108 108),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u76 Z1442 76),(R (R Z5241 u15 15) u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2244,(R Z6004 u108 108),Z2244,Z2244⟩,⟨Z3018,Z7029,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4292 u84 84),(R (R Z7831 u64 64) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R Z5330 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z6284,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3242,Z7168,Z3242,Z3242⟩⟩,⟨⟨(R Z1116 u24 24),Z4620,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1866 u108 108),(R Z5548 u60 60),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2742,Z6580,Z2742,Z2742⟩,⟨Z3534,(R Z7369 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,Z7595,(R u65 Z126 65)⟩,⟨Z1346,(R (R Z4886 u60 60) u72 72),Z1346,Z1346⟩,⟨(R u109 Z2122 109),(R Z5782 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2890,Z6851,Z2890,Z2890⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4202 u15 15) u79 79),(R Z7704 u64 64),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1486 93),(R (R (R Z5258 u15 15) u79 79) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R Z6076 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3049 u115 115),Z7065,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z907,(R Z4402 u112 112),Z907,Z907⟩,⟨Z1759,(R (R Z5369 u84 84) u96 96),Z1759,Z1759⟩,⟨(R u49 Z2531 49),(R Z6404 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3312 u96 96),(R Z7227 u24 24),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z1142,(R Z4695 u112 112),Z1142,Z1142⟩,⟨Z1941,Z5608,Z1941,Z1941⟩,⟨Z2772,(R Z6632 u108 108),Z2772,Z2772⟩,⟨Z3595,(R (R Z7505 u24 24) u108 108),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R (R Z7511 u24 24) u64 64),(R u1 Z8 1)⟩,⟨Z1147,(R Z4707 u112 112),Z1147,Z1147⟩,⟨Z1948,Z5615,Z1948,Z1948⟩,⟨Z2777,(R (R Z6649 u64 64) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z139,Z3847,Z7600,Z139⟩,⟨Z1351,(R (R Z4897 u72 72) u112 112),Z1351,Z1351⟩,⟨Z2150,Z5788,Z2150,Z2150⟩,⟨(R u113 Z2921 113),Z6861,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4208 u15 15) u79 79),(R Z7722 u64 64),(R u78 Z492 78)⟩,⟨(R u93 Z1493 93),(R (R (R Z5264 u15 15) u79 79) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6096,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3083,Z7085,Z3083,Z3083⟩⟩,⟨⟨(R Z930 u84 84),(R Z4426 u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,(R (R Z5377 u84 84) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R Z6424 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3317,Z7240,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,Z7531,(R u65 Z28 65)⟩,⟨Z1184,(R (R (R (R Z4781 u15 15) u60 60) u72 72) u79 79),Z1184,Z1184⟩,⟨Z1974,(R Z5669 u60 60),Z1974,Z1974⟩,⟨(R u39 Z2803 39),(R Z6700 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u1 Z195 1),Z3877,(R Z7633 u24 24),(R u1 Z195 1)⟩,⟨Z1383,(R (R Z5210 u15 15) u79 79),Z1383,Z1383⟩,⟨(R Z2186 u108 108),Z5848,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2972 u60 60),Z6909,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R (R (R Z4234 u15 15) u79 79) u112 112),(R (R Z7753 u64 64) u108 108),(R (R Z537 u12 12) u15 15)⟩,⟨Z1553,(R (R Z5284 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u45 Z2383 45),(R Z6168 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7109 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z985 u84 84) u115 115),(R Z4519 u96 96),(R (R Z985 u84 84) u115 115),(R (R Z985 u84 84) u115 115)⟩,⟨Z1824,(R (R Z5405 u60 60) u84 84),Z1824,Z1824⟩,⟨(R u49 Z2591 49),(R Z6488 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3373,(R Z7313 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R (R Z7551 u64 64) u108 108),(R u65 Z62 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z4811 u72 72),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u39 Z2035 39),(R (R Z5722 u60 60) u96 96),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2852,(R Z6805 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z291 78),(R Z3992 u72 72),(R Z7654 u24 24),(R u78 Z291 78)⟩,⟨Z1409,(R (R Z5228 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2232,Z5964,Z2232,Z2232⟩,⟨Z2992,Z6984,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4264 u84 84),(R Z7801 u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5307 u15 15) u60 60) u79 79),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2492 49),Z6240,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3207,(R Z7136 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u29 Z1051 29),Z4587,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1845,(R Z5470 u60 60),Z1845,Z1845⟩,⟨(R (R Z2679 u84 84) u115 115),(R Z6541 u108 108),(R (R Z2679 u84 84) u115 115),(R (R Z2679 u84 84) u115 115)⟩,⟨Z3496,(R Z7334 u24 24),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R (R Z7577 u24 24) u64 64),(R u1 Z99 1)⟩,⟨Z1323,(R Z4864 u72 72),Z1323,Z1323⟩,⟨(R (R Z2077 u103 103) u112 112),Z5757,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2879,Z6833,Z2879,Z2879⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4038 u60 60) u72 72),(R (R Z7677 u24 24) u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),(R (R Z5246 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6024,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3028,Z7045,Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4302 u60 60) u84 84),(R Z7848 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R (R Z5347 u84 84) u112 112),Z1735,Z1735⟩,⟨(R u113 Z2519 113),Z6360,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3254,Z7202,Z3254,Z3254⟩⟩,⟨⟨Z1122,(R Z4662 u60 60),Z1122,Z1122⟩,⟨Z1871,(R Z5579 u112 112),Z1871,Z1871⟩,⟨Z2755,(R Z6600 u64 64),Z2755,Z2755⟩,⟨Z3564,(R Z7489 u24 24),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R Z7515 u108 108),(R u1 Z15 1)⟩,⟨(R Z1169 u24 24),(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1957,(R Z5635 u60 60),Z1957,Z1957⟩,⟨Z2781,Z6660,Z2781,Z2781⟩⟩,⟨⟨Z153,Z3852,(R Z7604 u64 64),Z153⟩,⟨Z1356,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1356,Z1356⟩,⟨Z2156,Z5800,Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R Z6865 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4215 u15 15) u79 79),(R Z7731 u64 64),(R u76 Z499 76)⟩,⟨(R u29 Z1501 29),(R (R Z5268 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6120,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3091,Z7089,Z3091,Z3091⟩⟩,⟨⟨Z934,Z4448,Z934,Z934⟩,⟨Z1800,(R Z5381 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z6440,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3322,(R Z7265 u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,Z7535,(R u65 Z34 65)⟩,⟨Z1195,(R (R Z4786 u72 72) u84 84),Z1195,Z1195⟩,⟨(R u39 Z1984 39),(R Z5698 u112 112),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2817,(R Z6719 u24 24),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R Z7637 u24 24),(R u65 Z227 65)⟩,⟨Z1393,(R (R Z5215 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2191,(R Z5856 u112 112),Z2191,Z2191⟩,⟨Z2978,Z6948,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4239 u15 15) u79 79),(R Z7765 u64 64),(R u76 Z546 76)⟩,⟨(R u29 Z1564 29),(R (R (R Z5295 u15 15) u60 60) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),(R Z6188 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3158,(R Z7116 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z992,(R (R Z4542 u60 60) u96 96),Z992,Z992⟩,⟨Z1828,(R (R Z5412 u60 60) u84 84),Z1828,Z1828⟩,⟨(R Z2650 u60 60),Z6504,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3395,Z7322,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7556 u64 64),(R u65 Z66 65)⟩,⟨(R u93 Z1286 93),(R (R Z4833 u72 72) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2040 39),(R Z5736 u96 96),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6817 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z303,(R Z4012 u72 72),(R (R Z7659 u24 24) u64 64),Z303⟩,⟨Z1413,(R (R (R Z5232 u15 15) u60 60) u79 79),Z1413,Z1413⟩,⟨(R Z2236 u108 108),(R Z5984 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2996,Z6993,Z2996,Z2996⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4274 u84 84),(R Z7807 u64 64),(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5311 u15 15) u60 60) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),Z6256,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3228,Z7141,Z3228,Z3228⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4603 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R Z5489 u112 112),Z1851,Z1851⟩,⟨(R u49 Z2694 49),Z6552,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3505,(R Z7338 u24 24),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,Z7582,(R u1 Z103 1)⟩,⟨Z1330,(R Z4869 u72 72),Z1330,Z1330⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5771 u60 60),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2883,Z6840,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4190 u15 15) u79 79) u84 84),(R (R Z7684 u24 24) u64 64),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),(R (R Z5251 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z6048,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3035,(R Z7056 u24 24),Z3035,Z3035⟩⟩,⟨⟨Z894,Z4314,Z894,Z894⟩,⟨Z1750,(R (R Z5358 u84 84) u112 112),Z1750,Z1750⟩,⟨(R u49 Z2524 49),(R Z6376 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3260,Z7206,Z3260,Z3260⟩⟩,⟨⟨Z1133,Z4671,Z1133,Z1133⟩,⟨(R u109 Z1917 109),(R Z5593 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2762,Z6612,Z2762,Z2762⟩,⟨Z3575,Z7493,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7522,(R u65 Z20 65)⟩,⟨Z1175,(R (R (R Z4772 u15 15) u72 72) u79 79),Z1175,Z1175⟩,⟨Z1964,(R Z5640 u60 60),Z1964,Z1964⟩,⟨Z2785,Z6676,Z2785,Z2785⟩⟩,⟨⟨Z164,Z3857,Z7608,Z164⟩,⟨Z1360,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1360,Z1360⟩,⟨Z2170,(R Z5810 u112 112),Z2170,Z2170⟩,⟨Z2952,(R Z6873 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4220 u15 15) u79 79),(R Z7740 u64 64),(R u78 Z503 78)⟩,⟨(R u29 Z1507 29),(R (R Z5275 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6136,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3100,Z7096,Z3100,Z3100⟩⟩,⟨⟨Z953,(R Z4459 u60 60),Z953,Z953⟩,⟨(R Z1815 u115 115),(R (R Z5387 u60 60) u84 84),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u49 Z2577 49),(R Z6456 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3328,(R (R Z7277 u64 64) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R Z7539 u108 108),(R u1 Z38 1)⟩,⟨Z1199,(R (R Z4790 u72 72) u84 84),Z1199,Z1199⟩,⟨(R u39 Z1998 39),(R (R Z5712 u96 96) u112 112),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2835 u115 115),Z6742,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z247,Z3886,(R Z7641 u24 24),Z247⟩,⟨Z1400,(R (R (R Z5219 u15 15) u60 60) u79 79),Z1400,Z1400⟩,⟨Z2199,(R Z5865 u112 112),Z2199,Z2199⟩,⟨Z2984,Z6953,Z2984,Z2984⟩⟩,⟨⟨Z558,(R (R (R Z4244 u15 15) u60 60) u79 79),(R Z7776 u108 108),Z558⟩,⟨(R u93 Z1592 93),(R (R Z5299 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2446,Z6204,Z2446,Z2446⟩,⟨(R Z3181 u64 64),Z7120,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z999,Z4556,Z999,Z999⟩,⟨Z1832,Z5433,Z1832,Z1832⟩,⟨(R Z2654 u60 60),Z6520,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3418,Z7326,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7567 u24 24),(R u65 Z70 65)⟩,⟨(R u93 Z1299 93),(R (R Z4844 u72 72) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2044,(R (R (R Z5744 u60 60) u96 96) u112 112),Z2044,Z2044⟩,⟨Z2871,(R (R Z6822 u24 24) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4024 u72 72),(R Z7663 u24 24),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1424,(R (R (R Z5236 u15 15) u79 79) u96 96),Z1424,Z1424⟩,⟨(R Z2240 u108 108),Z6000,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3011,Z7014,Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4285 u84 84),(R Z7825 u108 108),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5320 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6272,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3234 u64 64),(R Z7151 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1095,Z4608,Z1095,Z1095⟩,⟨Z1860,(R Z5501 u112 112),Z1860,Z1860⟩,⟨Z2731,(R Z6568 u64 64),Z2731,Z2731⟩,⟨Z3528,Z7354,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,Z7591,(R u65 Z117 65)⟩,⟨Z1342,(R Z4874 u72 72),Z1342,Z1342⟩,⟨(R u109 Z2115 109),Z5777,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2887,Z6848,Z2887,Z2887⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4198 u15 15) u79 79),Z7694,(R Z455 u77 77)⟩,⟨(R u29 Z1483 29),(R (R (R Z5255 u15 15) u60 60) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z6064,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,(R Z7061 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z904,(R Z4352 u112 112),Z904,Z904⟩,⟨Z1754,(R (R Z5363 u84 84) u96 96),Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z6392,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3292,(R Z7215 u24 24),Z3292,Z3292⟩⟩,⟨⟨Z1137,Z4688,Z1137,Z1137⟩,⟨Z1936,(R Z5604 u96 96),Z1936,Z1936⟩,⟨Z2769,Z6624,Z2769,Z2769⟩,⟨Z3586,(R Z7501 u24 24),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7527,(R u65 Z24 65)⟩,⟨Z1180,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1180,Z1180⟩,⟨Z1969,(R (R Z5658 u96 96) u112 112),Z1969,Z1969⟩,⟨(R u39 Z2795 39),Z6684,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u76 Z176 76),Z3873,(R (R Z7617 u64 64) u108 108),(R u76 Z176 76)⟩,⟨Z1375,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1375,Z1375⟩,⟨Z2182,(R Z5815 u60 60),Z2182,Z2182⟩,⟨(R Z2967 u60 60),(R Z6882 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z532,(R (R Z4230 u15 15) u79 79),Z7745,Z532⟩,⟨(R u93 Z1533 93),(R (R (R Z5280 u15 15) u79 79) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z6152,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3104 u108 108),(R Z7100 u108 108),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z960,Z4488,Z960,Z960⟩,⟨Z1820,(R (R Z5400 u60 60) u84 84),Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R Z6472 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3352,Z7309,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,Z7543,(R u1 Z42 1)⟩,⟨(R (R Z1249 u84 84) u96 96),(R (R Z4798 u72 72) u84 84),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2030,(R Z5716 u96 96),Z2030,Z2030⟩,⟨Z2840,(R Z6794 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R Z272 u14 14),(R (R (R Z3984 u15 15) u72 72) u79 79),(R Z7647 u24 24),(R Z272 u14 14)⟩,⟨Z1405,(R (R Z5223 u15 15) u79 79),Z1405,Z1405⟩,⟨Z2211,Z5938,Z2211,Z2211⟩,⟨Z2988,(R (R Z6975 u24 24) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4250 u15 15) u79 79),(R Z7790 u64 64),(R u76 Z594 76)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5303 u15 15) u79 79) u112 112),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6220,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3197,Z7125,Z3197,Z3197⟩⟩,⟨⟨Z1009,Z4568,Z1009,Z1009⟩,⟨Z1836,(R Z5449 u112 112),Z1836,Z1836⟩,⟨(R Z2675 u115 115),(R Z6531 u64 64),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3488,Z7330,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R (R Z7571 u24 24) u108 108),(R u1 Z89 1)⟩,⟨Z1315,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1315,Z1315⟩,⟨Z2048,(R (R Z5750 u60 60) u96 96),Z2048,Z2048⟩,⟨Z2875,(R (R Z6828 u24 24) u64 64),Z2875,Z2875⟩⟩,⟨⟨Z354,(R (R Z4032 u72 72) u112 112),(R (R Z7668 u24 24) u108 108),Z354⟩,⟨Z1443,(R (R (R Z5242 u15 15) u79 79) u112 112),Z1443,Z1443⟩,⟨Z2247,Z6008,Z2247,Z2247⟩,⟨(R Z3020 u60 60),Z7037,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4296 u84 84) u112 112),Z7835,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,(R (R Z5335 u84 84) u112 112),Z1729,Z1729⟩,⟨(R u113 Z2515 113),Z6288,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3243,(R Z7169 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R Z1117 u24 24),Z4652,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1867,(R Z5554 u112 112),Z1867,Z1867⟩,⟨Z2748,Z6584,Z2748,Z2748⟩,⟨Z3536,(R Z7370 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R Z7596 u64 64),(R u65 Z127 65)⟩,⟨Z1347,(R Z4887 u72 72),Z1347,Z1347⟩,⟨(R u109 Z2128 109),(R Z5783 u60 60),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2891,(R Z6855 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4203 u15 15) u79 79),(R Z7705 u108 108),(R Z483 u12 12)⟩,⟨(R u93 Z1488 93),(R (R (R Z5259 u15 15) u79 79) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6080,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3051 u115 115),Z7066,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z908,(R Z4404 u112 112),Z908,Z908⟩,⟨Z1760,(R (R (R Z5370 u60 60) u84 84) u96 96),Z1760,Z1760⟩,⟨(R u49 Z2532 49),Z6408,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7229 u24 24),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z1143,(R Z4696 u112 112),Z1143,Z1143⟩,⟨Z1943,Z5610,Z1943,Z1943⟩,⟨Z2773,(R Z6636 u108 108),Z2773,Z2773⟩,⟨Z3613,(R Z7506 u24 24),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38011 ok38011)
