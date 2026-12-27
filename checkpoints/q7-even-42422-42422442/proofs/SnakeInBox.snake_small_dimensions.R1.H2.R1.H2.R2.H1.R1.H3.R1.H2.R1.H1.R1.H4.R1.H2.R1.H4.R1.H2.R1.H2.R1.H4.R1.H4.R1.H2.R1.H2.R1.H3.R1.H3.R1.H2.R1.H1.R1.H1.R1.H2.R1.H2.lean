import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37640 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 1130537659237564472) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 1135014320024813612) (lf 7674638250666331865110) (lf 130304007577741)) (node (lf 57729259987013) (lf 9297969747952281223198) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 7896107283534492270646) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3522875) (lf 5534662808028219293704) (lf 9597722763)) (node (lf 12282388627) (lf 109964249645128) (lf 9076734934150581715000) (lf 12282388627)) (node (lf 61028331806791) (lf 12080234548) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873069) (lf 1080976068271784012) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283283) (lf 3309941) (lf 7305577262904345001996) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 774706000279355420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 783720898397323308) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057660081) (lf 1130484879725854732) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15033958558) (lf 86866653634590) (lf 9076545759876487626766) (lf 15033958558)) (node (lf 4362592311) (lf 918844280247222300) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 900815588220796974) (lf 16980353229) (lf 16980353229)) (node (lf 1117028513516011702) (lf 9932333076) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 1089541) (lf 3424537) (lf 1130517868967493702) (lf 1089541)) (node (lf 61026049777679) (lf 918833290969448500) (lf 8781587010278994346006) (lf 61026049777679)) (node (lf 128107132035269) (lf 7896107270340352737310) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 9150666024534118629430) (lf 16040911015) (lf 16040911015))) (node (node (lf 112161729912970) (lf 3342663) (lf 7674521149379438624776) (lf 112161729912970)) (node (lf 93091568025196665124454420) (lf 1080976068271767619) (lf 135253084520516) (lf 93091568025196665124454420)) (node (lf 53331750412365) (lf 138550679928886) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 1135023662652096590) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145171) (lf 86865915133980) (lf 9002749775282748817420) (lf 118209782145171)) (node (lf 136902151184567) (lf 13422362652) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116164807) (lf 864785691690139692) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 10403020812) (lf 2007157) (lf 2007157))) (node (node (lf 125906229502117) (lf 12080930868) (lf 127552879132686) (lf 125906229502117)) (node (lf 4362543153) (lf 963886874261880860) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 9150666020136072118318) (lf 1843297) (lf 1843297)) (node (lf 136905775554745) (lf 792723704772952100) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 1130537660848177232) (lf 11074183301)) (node (lf 131403384938639) (lf 918834390481076278) (lf 129753378816036) (lf 131403384938639)) (node (lf 44535388921925) (lf 8855401012569777553438) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835915977) (lf 8265096213702441074752) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95668115988618) (lf 3539285) (lf 8707691939896383438856) (lf 95668115988618)) (node (lf 9002857885867424759956) (lf 138551552344142) (lf 134155988795496) (lf 9002857885867424759956)) (node (lf 7584096337) (lf 136352864600136) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796782) (lf 9298240000213807661152) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 153933104447496) (lf 112155286855708) (lf 8707745985290935238668) (lf 153933104447496)) (node (lf 1548459) (lf 1080958476085461020) (lf 1548459) (lf 1548459)) (node (lf 12765570287955020955674) (lf 8265060173910305767468) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 139104933028053) (lf 738675560569667598) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1035927981061849222) (lf 16107462768) (lf 96766955749396) (lf 1035927981061849222)) (node (lf 1613893) (lf 10603839518) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 7527172400960118521908) (lf 1876131) (lf 1876131)) (node (lf 14020088509751603462204) (lf 16845684774) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13355786375) (lf 3522863) (lf 1130537662861443182) (lf 13355786375)) (node (lf 7583834161) (lf 105558351306816) (lf 114361021104176) (lf 7583834161)) (node (lf 130305886871749) (lf 136350985551916) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 963880277192065096) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023082331226120) (lf 3514795) (lf 8781695088973470040072) (lf 1225023082331226120)) (node (lf 101717107957927) (lf 1135024762163740739) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 123159530176596) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695729) (lf 891797947497889800) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551816850382935736334) (lf 138551552344092) (lf 6493920524759159963662) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 1080962874132037660) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 9150666019036560490540) (lf 1810525) (lf 1810525)) (node (lf 8121147507) (lf 1130531059349127182) (lf 8121147507) (lf 8121147507))) (node (node (lf 59926672416781) (lf 918828892922937388) (lf 8781587009179482718228) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 7084333437505344225310) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 8855392017465150701620) (lf 7315693637) (lf 7315693637)) (node (lf 925793) (lf 1130531061630828592) (lf 925793) (lf 925793))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 936856485035114564) (lf 1335429)) (node (lf 8707709976289488486564) (lf 918829992434565166) (lf 9076590800270807924758) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 7896026205547059920926) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 9298059833138968330294) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3440961) (lf 78074452492296) (lf 13624500363)) (node (lf 1482805) (lf 1080973869248479299) (lf 134152767569976) (lf 1482805)) (node (lf 43435743043599) (lf 131953475846196) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091621) (lf 8265096220299510841420) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 116560313360530) (lf 3219847) (lf 8707529812508821061644) (lf 116560313360530)) (node (lf 9076653869361651826838) (lf 918821190502694940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 7379508371979579588652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8892402629997261095088) (lf 1130494775330652172) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 352291) (lf 1008895937332641822) (lf 9076590795872761413646) (lf 352291)) (node (lf 4228309023) (lf 112155421147164) (lf 4228309023) (lf 4228309023)) (node (lf 6510338127) (lf 918829986730311726) (lf 6510338127) (lf 6510338127)) (node (lf 2039929) (lf 738675561106538518) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 1062958374113345606) (lf 2483134469)) (node (lf 91277957943850287122137102) (lf 954862087988478004) (lf 130851950936086) (lf 91277957943850287122137102)) (node (lf 1044949476249747652) (lf 7896125284738862252062) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 7896107289032050409536) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080497675) (lf 3375437) (lf 9076473698983914684424) (lf 2080497675)) (node (lf 134702591025331) (lf 1117004870861127756) (lf 127556637229126) (lf 134702591025331)) (node (lf 5436465225) (lf 116561118134336) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 1117024657037197390) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145159) (lf 94562496643100) (lf 6789194529629104635916) (lf 118209782145159)) (node (lf 136351858475188) (lf 14362001436) (lf 136351858475188) (lf 136351858475188)) (node (lf 1108007568553951430) (lf 9150449846254446313516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329169461) (lf 1062926485121359884) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1026915284114751620) (lf 13087801408) (lf 6789077440436839301140) (lf 1026915284114751620)) (node (lf 12953559225) (lf 1008923970718318620) (lf 12953559225) (lf 12953559225)) (node (lf 123709958095056) (lf 7379517383576880857140) (lf 123709958095056) (lf 123709958095056)) (node (lf 1121531563521933496) (lf 11007123492) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1105927) (lf 3326245) (lf 15838961772) (lf 1105927)) (node (lf 8781442908838841073806) (lf 954863182198366262) (lf 107763280150566) (lf 8781442908838841073806)) (node (lf 44535388872717) (lf 9298275992726942973982) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 8855401031261475225664) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3288457229) (lf 3473751) (lf 9076680864566774104072) (lf 3288457229)) (node (lf 1499191) (lf 1080980469741125716) (lf 8781713156148537688168) (lf 1499191)) (node (lf 132506252353741) (lf 117661435084876) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 698134917183275016) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 116553870237724) (lf 114358605185036) (lf 1269787)) (node (lf 1564843) (lf 864786790262095900) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 954857684640317484) (lf 2056413) (lf 2056413)) (node (lf 136905641074869) (lf 1130500273023090702) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11745468587) (lf 16644595832) (lf 9076590799171296296980) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 131951999451166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 9298059832039456702516) (lf 1892515) (lf 1892515)) (node (lf 1139548161054572732) (lf 1071947981182058534) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 5460866824533992112136) (lf 11208417415)) (node (lf 132504104607919) (lf 963875879145463872) (lf 129754184122416) (lf 132504104607919)) (node (lf 114912724033677) (lf 109962840309806) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930667) (lf 8855392028460266979400) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10134659219) (lf 3211625) (lf 6789041407241773760524) (lf 10134659219)) (node (lf 105015777091735) (lf 1117015865977405536) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 123159664394326) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 16845438984) (lf 7584161873) (lf 7584161873))) (node (node (lf 86441664369572064459407374) (lf 878296495940796446) (lf 9002677718788222386190) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 918834384642424860) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 7379508373079091216430) (lf 6510321693) (lf 6510321693)) (node (lf 7986896983) (lf 1130537656418992142) (lf 7986896983) (lf 7986896983))) (node (node (lf 90673421238059478307651596) (lf 107213927071788) (lf 130851816718356) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 7822203200455068467230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 9150593965840568942644) (lf 6778560549) (lf 6778560549)) (node (lf 8389599329) (lf 1130534360165761072) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1130531062973005892) (lf 1335431)) (node (lf 8707709976289488437388) (lf 963865983540813870) (lf 101165136543766) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 7379562407478526738462) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 963870381587415094) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167620109) (lf 3178821) (lf 6493920521460625080328) (lf 5167620109)) (node (lf 64324987412517) (lf 1135017070347386952) (lf 108864805060676) (lf 64324987412517)) (node (lf 100949364644900102929465414) (lf 109963377180726) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091565) (lf 8855401037858544992332) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1237015) (lf 3539325) (lf 82472767504396) (lf 1237015)) (node (lf 66524279136309) (lf 1080950779503951900) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761367) (lf 7896017206044386557996) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 1130504670935449612) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400995) (lf 1116982328389730334) (lf 8781478919489890746382) (lf 1400995)) (node (lf 516127) (lf 1080976068271767580) (lf 516127) (lf 516127)) (node (lf 778327) (lf 954858784151945262) (lf 778327) (lf 778327)) (node (lf 8121147497) (lf 10403102742) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 1130537660177088582) (lf 4630814725)) (node (lf 105015240155303) (lf 1008905283517022260) (lf 96768029491236) (lf 105015240155303)) (node (lf 1044949476249747592) (lf 954849988058923038) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 108807751488355205487820872) (lf 7896125303430559924288) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5301854223) (lf 3359055) (lf 6789194527430081380360) (lf 5301854223)) (node (lf 103916265447573) (lf 116553870327875) (lf 135253218738246) (lf 103916265447573)) (node (lf 53331750395977) (lf 136352327729216) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449960527) (lf 9150593983432754987092) (lf 7449960527) (lf 7449960527))) (node (node (lf 963870385950048390) (lf 107214463729692) (lf 9076590794773249785868) (lf 963870385950048390)) (node (lf 499763) (lf 16912449564) (lf 499763) (lf 499763)) (node (lf 1108007568553853078) (lf 7822320301741961707564) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676557187076642734132) (lf 1130534357749841932) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10847144912192639614982) (lf 1335374) (lf 8781325800401094754324) (lf 10847144912192639614982)) (node (lf 565315) (lf 1135039055815114780) (lf 565315) (lf 565315)) (node (lf 942183) (lf 7379562419573154644020) (lf 942183) (lf 942183)) (node (lf 136905574121656) (lf 1130500274633703462) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 16846340214) (lf 2617368583)) (node (lf 1450033) (lf 1080963977066709046) (lf 130853024677926) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 105564659515436) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129425608) (lf 9298167925027583557696) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5436219407) (lf 3440987) (lf 114358336749576) (lf 5436219407)) (node (lf 65424767508503) (lf 1117009263874179139) (lf 65424767508503) (lf 65424767508503)) (node (lf 131956429430988) (lf 138552156323916) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856946225) (lf 698139315229851656) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269907) (lf 131952334995484) (lf 9076734909961325903884) (lf 1269907)) (node (lf 1466523) (lf 1135002771930857500) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1135001672419491884) (lf 2056415) (lf 2056415)) (node (lf 134705544077493) (lf 1130511268139532302) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15772016811) (lf 878297596391964716) (lf 101165002326036) (lf 15772016811)) (node (lf 117111478853765) (lf 7084324430306089467934) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 8265060178308352278580) (lf 1990851) (lf 1990851)) (node (lf 1720439936224313406) (lf 882802294390292528) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1122313) (lf 3408183) (lf 7305541231908302716936) (lf 1122313)) (node (lf 131954281685166) (lf 1080971125838446656) (lf 8707908134668730171440) (lf 131954281685166)) (node (lf 130306960629901) (lf 123156980039726) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722466349) (lf 9150593976835685220424) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 3195245) (lf 8559928838321111941132) (lf 14161207443)) (node (lf 135802102669463) (lf 1117024657037197379) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544200348022960848916) (lf 131956428636256) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192107241) (lf 1071941932593037320) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14966579343) (lf 819744752982736926) (lf 82472901722126) (lf 14966579343)) (node (lf 8389107741) (lf 1116992771199516700) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 7084369475098456277038) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538359) (lf 1130494775867523092) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 130304007577771) (lf 963864884029186092) (lf 9076870022348193775636) (lf 130304007577771)) (node (lf 127008023044231) (lf 9297942726354516951070) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 9298276004821570879540) (lf 15638241445) (lf 15638241445)) (node (lf 8389402689) (lf 1130511270958104632) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1597579) (lf 3490065) (lf 1130534361507938372) (lf 1597579)) (node (lf 61026184060967) (lf 1135002771931029550) (lf 107762206408726) (lf 61026184060967)) (node (lf 110514274869385) (lf 9298023791147809767454) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 8265105215404137693238) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 3342661) (lf 81372987424776) (lf 112711552835717)) (node (lf 64324987297813) (lf 954875276826345539) (lf 9076734940747651481668) (lf 64324987297813)) (node (lf 100949364644900102929432590) (lf 117659958689846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 9150666036628746534988) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832447049751) (lf 3506559) (lf 6125057699778824273932) (lf 47832447049751)) (node (lf 8120639541) (lf 11677319196) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856248672278) (lf 7527091331768779194412) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880275) (lf 1130512367516958732) (lf 16577880275) (lf 16577880275))) (node (node (lf 10773348923200854310916) (lf 11544059948) (lf 108861181181966) (lf 10773348923200854310916)) (node (lf 12819292335) (lf 117653516173340) (lf 12819292335) (lf 12819292335)) (node (lf 778271) (lf 1135002771931119662) (lf 778271) (lf 778271)) (node (lf 8121131065) (lf 1071941933532561430) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 1130531063778312272) (lf 13221568645)) (node (lf 131403519221903) (lf 1116991674574110772) (lf 108862657576996) (lf 131403519221903)) (node (lf 13758980235) (lf 1134993975838097438) (lf 13758980235) (lf 13758980235)) (node (lf 13282196226605860044872) (lf 963875879145553984) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 96217938911367) (lf 3244369) (lf 7305739390291907379208) (lf 96217938911367)) (node (lf 134702591025301) (lf 136347495546947) (lf 134154378182736) (lf 134702591025301)) (node (lf 7583965261) (lf 116561655005256) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090799) (lf 8855446079352376918102) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3825393685) (lf 105557613084700) (lf 9076626823570268815372) (lf 3825393685)) (node (lf 417835) (lf 900814488306286620) (lf 417835) (lf 417835)) (node (lf 761931) (lf 9298059827641410191404) (lf 761931) (lf 761931)) (node (lf 139104664576213) (lf 1130538755796418572) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 127005338427527) (lf 15033172003) (lf 91269397528596) (lf 127005338427527)) (node (lf 1614019) (lf 100066161770526) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 7896071253637961613364) (lf 1892581) (lf 1892581)) (node (lf 2072701) (lf 891803996086911014) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3506477) (lf 1130538761970434152) (lf 4765048839)) (node (lf 4362477615) (lf 900825489529700416) (lf 7674728336952530599984) (lf 4362477615)) (node (lf 100344827939109294114897932) (lf 116559775957036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 918844280381472840) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219401) (lf 3318163) (lf 129751499767816) (lf 5436219401)) (node (lf 93696104730989123407855654) (lf 1080981565829988419) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7718215763) (lf 16107044942) (lf 7718215763) (lf 7718215763)) (node (lf 7584211025) (lf 1130500272620437512) (lf 7584211025) (lf 7584211025))) (node (node (lf 10478164998020038606868) (lf 136347495456796) (lf 134149814779916) (lf 10478164998020038606868)) (node (lf 2056347) (lf 918833285130780700) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 9150539918246993887276) (lf 1728667) (lf 1728667)) (node (lf 9150688575524852891828) (lf 1130517865209397262) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 26941055131685) (lf 864785697394393132) (lf 107762072190996) (lf 26941055131685)) (node (lf 8412670172896167502018) (lf 8855211861385427648542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 1116991671688085556) (lf 7315726437) (lf 7315726437)) (node (lf 1024065) (lf 936845489918836784) (lf 1024065) (lf 1024065)))) (node (node (node (lf 109960357789828) (lf 3391803) (lf 8707493781512778776584) (lf 109960357789828)) (node (lf 3557187603) (lf 1135012667535679552) (lf 9076680890955053170744) (lf 3557187603)) (node (lf 8707854109071898132620) (lf 100067638165556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 9298276015816687157320) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3557007381) (lf 3285391) (lf 6051198665889813790732) (lf 3557007381)) (node (lf 105015642742935) (lf 1135043456478969976) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319301) (lf 138554572243056) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074417) (lf 1130538755527983112) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15101075615) (lf 900806791725080606) (lf 90169483231246) (lf 15101075615)) (node (lf 12685058221) (lf 963875879145439260) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 864786791201767470) (lf 15101305037) (lf 15101305037)) (node (lf 135805995245751) (lf 1130504671472320532) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 103915728511141) (lf 1116987273641484332) (lf 6789149499130388987926) (lf 103915728511141)) (node (lf 8486466154191170060422) (lf 810734799580200990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 8855301946572114755638) (lf 16443547845) (lf 16443547845)) (node (lf 7584096321) (lf 1130531062167699512) (lf 7584096321) (lf 7584096321)))))) (node (node (node (node (node (lf 1106053) (lf 3293443) (lf 1130538758749208632) (lf 1106053)) (node (lf 130304812884133) (lf 810743601377476654) (lf 96767089967126) (lf 130304812884133)) (node (lf 40136939708425) (lf 7379517371482252951582) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 8265042165009354391606) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3350935) (lf 6493893499862860808200) (lf 11476770955)) (node (lf 16308953267) (lf 954873077803057219) (lf 127555697705016) (lf 16308953267)) (node (lf 44535523106831) (lf 116560312827956) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127639757) (lf 1117004865827618892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283269) (lf 3252619) (lf 7674512144379207122956) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 783713199668314140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 7822203208151649861676) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 738675560435449868) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1835200) (lf 954852741804097566) (lf 6789194530728616263694) (lf 1835200)) (node (lf 4362592287) (lf 109956397858844) (lf 4362592287) (lf 4362592287)) (node (lf 1135030266232471756) (lf 7896107279136445759534) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9150697582724241866934) (lf 10403086356) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 872488965) (lf 3473689) (lf 13288824902) (lf 872488965)) (node (lf 91276186993368266130636814) (lf 918841538447507508) (lf 9076734915458884042774) (lf 91276186993368266130636814)) (node (lf 114912455598217) (lf 8855337962174994251806) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 7527172407557188288576) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 3375433) (lf 82472499068936) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 1080976073842098252) (lf 114362497499206) (lf 93091568025198314593222676)) (node (lf 62127843434573) (lf 109964048269376) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368015970476) (lf 1080981565829988430) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615985488007) (lf 1335324) (lf 7305658327697637818380) (lf 100615985488007)) (node (lf 136902151184565) (lf 13690830876) (lf 136902151184565) (lf 136902151184565)) (node (lf 118211661586583) (lf 7822284272944942678060) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867093) (lf 16845471756) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 125905692565637) (lf 12215148598) (lf 130851414065166) (lf 125905692565637)) (node (lf 11806208975238779568176) (lf 1008922871206674460) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348688) (lf 9298239972726016966702) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775456441) (lf 1130500274499485732) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 1130538760359821392) (lf 13221666949)) (node (lf 131404458745999) (lf 918834384642531382) (lf 130852890460196) (lf 131404458745999)) (node (lf 44535388921869) (lf 9150548917749667250206) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803301) (lf 8855392024062220468288) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95668115988614) (lf 3359063) (lf 9076626821371245559816) (lf 95668115988614)) (node (lf 9002839869819446395028) (lf 963886874261880899) (lf 135255500439656) (lf 9002839869819446395028)) (node (lf 101553901350691461298487368) (lf 138551887888456) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 131957436268718) (lf 9298276029010826690656) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 153935386165268) (lf 112163272884252) (lf 108861046964236) (lf 153935386165268)) (node (lf 1548443) (lf 1116987273641295900) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 8855355984270085161004) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 747682759824424974) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8486322024707295297670) (lf 16107044931) (lf 8560081965106489327636) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 116558836432926) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 7822320306140008218676) (lf 1925351) (lf 1925351)) (node (lf 139104664527037) (lf 1130531060959739942) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 1130538762373087342) (lf 10134610055)) (node (lf 11216124835161333678124) (lf 107215269249088) (lf 8560226095687728234544) (lf 11216124835161333678124)) (node (lf 130305886871693) (lf 138550008840236) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 1080973869248528456) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023082331209736) (lf 3162467) (lf 5460875833932270125068) (lf 1225023082331209736)) (node (lf 101717107957911) (lf 1080987066810892384) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 131955623329876) (lf 14430134419) (lf 14430134419)) (node (lf 7584194641) (lf 1130512367248523272) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551960965571011592206) (lf 10940039198) (lf 6789068429939049660430) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 1116991671687872540) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 9298239971626505338924) (lf 6510321749) (lf 6510321749)) (node (lf 8121147479) (lf 1062934733740933134) (lf 8121147479) (lf 8121147479))) (node (node (lf 59926403915789) (lf 918828887084392492) (lf 9002947938064399990804) (lf 59926403915789)) (node (lf 1630279) (lf 7379481342685233922078) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 9150539922645040398388) (lf 7315693605) (lf 7315693605)) (node (lf 925761) (lf 1062946279485440048) (lf 925761) (lf 925761))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1130517868833275972) (lf 1597573)) (node (lf 8707655931444491223180) (lf 918841538044854318) (lf 7231952421693516349462) (lf 8707655931444491223180)) (node (lf 57729796874309) (lf 8855256897381701435422) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 918834384776822838) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3473729) (lf 8707502788712033533960) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 1080973874818842696) (lf 135252279214136) (lf 31339638579237)) (node (lf 61029271330887) (lf 136351522422836) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507057823949) (lf 9150539935839179931724) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087049461892) (lf 3416479) (lf 8781316788803793485836) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 86866653331484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 7527082324569524437036) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1085498367919390896) (lf 792718755963994124) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 417827) (lf 1080953531370700830) (lf 7674674275065304383502) (lf 417827)) (node (lf 516151) (lf 954875276826345500) (lf 516151) (lf 516151)) (node (lf 794719) (lf 7822338317239982850094) (lf 794719) (lf 794719)) (node (lf 8121147509) (lf 1130500273559961622) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 1130533262130511942) (lf 4630618117)) (node (lf 97318524510375) (lf 954862082686738484) (lf 135249997512726) (lf 97318524510375)) (node (lf 936859236700815496) (lf 8855355976573503766558) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1908841) (lf 8855337980866691924032) (lf 1908841) (lf 1908841))) (node (node (lf 3154239499) (lf 3391821) (lf 90169080578056) (lf 3154239499)) (node (lf 134702322573477) (lf 1135019267223158860) (lf 129755660517446) (lf 134702322573477)) (node (lf 62128917192783) (lf 117660629778496) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 1135039055815114830) (lf 7584211023) (lf 7584211023))) (node (node (lf 819742003734659206) (lf 107213926793244) (lf 7674638245168773726220) (lf 819742003734659206)) (node (lf 136352328261814) (lf 15033171996) (lf 136352328261814) (lf 136352328261814)) (node (lf 999917328870719638) (lf 9298023798844391161900) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582389300) (lf 1062934733606715404) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1026919682161262724) (lf 13423370312) (lf 7674521155976508391444) (lf 1026919682161262724)) (node (lf 12953559217) (lf 1080981565829988380) (lf 12953559217) (lf 12953559217)) (node (lf 843877) (lf 7527091336166825705524) (lf 843877) (lf 843877)) (node (lf 136905708437688) (lf 1062939682415673380) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 16846258284) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 963870386754863158) (lf 9076680881059448520742) (lf 8781505959783715651726)) (node (lf 59928820162573) (lf 95669054717996) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 9150548936441364922432) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5435940877) (lf 3539287) (lf 7674737322161552801800) (lf 5435940877)) (node (lf 31339772796967) (lf 1080980466318344259) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353737) (lf 123158993305676) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 1130480481410842632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 237595) (lf 117653516083228) (lf 8560226075896518934540) (lf 237595)) (node (lf 1564827) (lf 918829986595848220) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 963864884029276204) (lf 1810587) (lf 1810587)) (node (lf 139104664461525) (lf 828747553117241358) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11611234443) (lf 16912769148) (lf 7231952420594004721684) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 136350046027806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 918833285265195060) (lf 1990891) (lf 1990891)) (node (lf 1139548160517701820) (lf 1130534359494672422) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13355901063) (lf 3506485) (lf 6051162634893771505672) (lf 13355901063)) (node (lf 132504104607917) (lf 1080969471201902627) (lf 130853695766576) (lf 132504104607917)) (node (lf 130306155323533) (lf 112161863598126) (lf 130306155323533) (lf 130306155323533)) (node (lf 59930564993069) (lf 9298113886230101524552) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12013707411) (lf 3228009) (lf 7305550241306580729868) (lf 12013707411)) (node (lf 135802505339063) (lf 1135030262339436640) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135158341) (lf 131955757547606) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584161841) (lf 1044920334828765192) (lf 7584161841) (lf 7584161841))) (node (node (lf 10671546511) (lf 783715955963707422) (lf 6124994650483552600078) (lf 10671546511)) (node (lf 8389107765) (lf 100060793061404) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 7527082325669036064814) (lf 6241820749) (lf 6241820749)) (node (lf 7986896951) (lf 1130538755930636302) (lf 7986896951) (lf 7986896951))) (node (node (lf 90673421238059478307602444) (lf 954857689941966892) (lf 134150351650836) (lf 90673421238059478307602444)) (node (lf 98531217821735768159698950) (lf 7895990176750040891422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906709733) (lf 9298167918430513791028) (lf 15906709733) (lf 15906709733)) (node (lf 8389599297) (lf 1107982275759226928) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 1597575) (lf 3375377) (lf 1062957274601717828) (lf 1597575)) (node (lf 1433647) (lf 1008901984982138926) (lf 8707691947592964833302) (lf 1433647)) (node (lf 12101424440460528091144) (lf 864777995108745246) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6912794663) (lf 1080963973643878454) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167751181) (lf 3195205) (lf 6789068426640514777096) (lf 5167751181)) (node (lf 31339638464533) (lf 112155421147203) (lf 9076689904751377694788) (lf 31339638464533)) (node (lf 100948774286038799349235726) (lf 112162400469046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 9150548943038434689100) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691241495) (lf 3359103) (lf 8707538819708075819020) (lf 3691241495)) (node (lf 4362543159) (lf 1116979577059786780) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 8855247897879028072492) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 882790748511567884) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 1116979577060089886) (lf 9076626824669780443150) (lf 1466531)) (node (lf 12953575607) (lf 1117004865827602460) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 963865983540903982) (lf 6376054815) (lf 6376054815)) (node (lf 8121147449) (lf 16845553686) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 1130538759688732742) (lf 9463472261)) (node (lf 97318524477583) (lf 1080962877555081268) (lf 101166076067876) (lf 97318524477583)) (node (lf 1044949476249731208) (lf 963857187447881758) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282196226605860044900) (lf 9150503900445091135552) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5301985295) (lf 3408207) (lf 7674638242969750470664) (lf 5301985295)) (node (lf 134702859493557) (lf 117653516173379) (lf 127557308317776) (lf 134702859493557)) (node (lf 5436448841) (lf 138551351017536) (lf 5436448841) (lf 5436448841)) (node (lf 7449927759) (lf 9298167936022699835476) (lf 7449927759) (lf 7449927759))) (node (node (lf 963870386419851398) (lf 100066497314844) (lf 7674674273965792755724) (lf 963870386419851398)) (node (lf 499755) (lf 783720896249823260) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 7896107278036934131756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 1098963530625744908) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88859811120685952352403462) (lf 1597518) (lf 6789140490831622602772) (lf 88859811120685952352403462)) (node (lf 581699) (lf 94568603549726) (lf 581699) (lf 581699)) (node (lf 843843) (lf 7527136372163099492404) (lf 843843) (lf 843843)) (node (lf 2072827) (lf 1130504672680280102) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 1130533264412213352) (lf 4764852231)) (node (lf 35737416622125) (lf 1080963973643788342) (lf 7674674293757002055728) (lf 35737416622125)) (node (lf 100344827885064449117683724) (lf 109962706092076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1117024664621465800) (lf 9150666030031676768320) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3288440841) (lf 3473755) (lf 8560226073697495678984) (lf 3288440841)) (node (lf 65424633258023) (lf 1117009268907638868) (lf 65424633258023) (lf 65424633258023)) (node (lf 131956429430984) (lf 14227767374) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584211049) (lf 1130484879457419272) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269899) (lf 131948912074780) (lf 127552744914956) (lf 1269899)) (node (lf 2056371) (lf 819754091852234780) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 7896161321232462676012) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513108) (lf 891797947900542990) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15771984011) (lf 810742501865848876) (lf 8560117993903508357140) (lf 15771984011)) (node (lf 125907571875973) (lf 7379472335485979164702) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 954862082686828596) (lf 1990819) (lf 1990819)) (node (lf 1024121) (lf 1130511270421233712) (lf 1024121) (lf 1024121)))) (node (node (node (lf 73735) (lf 3424567) (lf 7674476113383164837896) (lf 73735)) (node (lf 131954281685164) (lf 1116998271643877440) (lf 8781695110963702595632) (lf 131954281685164)) (node (lf 8707854109071898132676) (lf 131953073193006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 59930162339885) (lf 9298167929425630068808) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14161436819) (lf 3244397) (lf 8707502790911056789516) (lf 14161436819)) (node (lf 100617327796375) (lf 1135039058432458864) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509879316) (lf 136354475212896) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107217) (lf 1130534357481406472) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14966841503) (lf 819741998096760862) (lf 8781325797102559870990) (lf 14966841503)) (node (lf 12953559221) (lf 918839882200645660) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 7379517380278345973806) (lf 6241755165) (lf 6241755165)) (node (lf 136905775440087) (lf 792718756500865044) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 95119232770189) (lf 1008900885470511148) (lf 6789140491931134230550) (lf 95119232770189)) (node (lf 1035945575462789314) (lf 6715425577628246376478) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 7379562420672666271798) (lf 16443613413) (lf 16443613413)) (node (lf 8121098337) (lf 12349300792) (lf 8121098337) (lf 8121098337))))) (node (node (node (node (lf 1335443) (lf 3162391) (lf 1130537660042870852) (lf 1335443)) (node (lf 61026184060943) (lf 1135014320159031342) (lf 108861718052886) (lf 61026184060943)) (node (lf 128107132035271) (lf 7527172388865490616350) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 8855401025763917086774) (lf 15638257831) (lf 15638257831))) (node (node (lf 94567463469188) (lf 3162439) (lf 8707529810309797806088) (lf 94567463469188)) (node (lf 93089501971846011145191444) (lf 963882476215304259) (lf 127556503011396) (lf 93089501971846011145191444)) (node (lf 100949364644899552838074382) (lf 123157516910646) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 9298276018015710412876) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517546408279781031942) (lf 3539327) (lf 7305649320498383061004) (lf 84023517546408279781031942)) (node (lf 8120705081) (lf 12080021532) (lf 8120705081) (lf 8120705081)) (node (lf 12618104419007622332438) (lf 7896026213243641315372) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577880243) (lf 936833944040112140) (lf 16577880243) (lf 16577880243))) (node (node (lf 10773348927598900822020) (lf 13087637548) (lf 114358739402766) (lf 10773348927598900822020)) (node (lf 12819292319) (lf 131948912164892) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 8855392014166615818286) (lf 15101321431) (lf 15101321431)) (node (lf 66528306077753) (lf 1098963531296833558) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 1130533262801600592) (lf 10000375941)) (node (lf 96218744414351) (lf 1135006073083625524) (lf 8560181053094384680996) (lf 96218744414351)) (node (lf 15772246155) (lf 7896161313535881281566) (lf 15772246155) (lf 15772246155)) (node (lf 13282196226605860028488) (lf 1080969471202017344) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 783713206178758790) (lf 3375445) (lf 7674674271766769500168) (lf 783713206178758790)) (node (lf 134702322458773) (lf 136352529055822) (lf 135253889826896) (lf 134702322458773)) (node (lf 62128917192777) (lf 117661166649416) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 9150593984532266614870) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3825393673) (lf 109955995164700) (lf 7305793435686459179020) (lf 3825393673)) (node (lf 11584834534455200006170) (lf 918828887084204060) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778323) (lf 918828887218683948) (lf 778323) (lf 778323)) (node (lf 139104664576181) (lf 698139315632504846) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819750800901554310) (lf 15033720928) (lf 6789194534027151147028) (lf 819750800901554310)) (node (lf 1630403) (lf 105563719991326) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 8855301945472603127860) (lf 1925349) (lf 1925349)) (node (lf 8389566573) (lf 1130512369261789222) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 1071986464089030764) (lf 9597689991)) (node (lf 7583703087) (lf 900825483422752832) (lf 107763951239216) (lf 7583703087)) (node (lf 114912724082885) (lf 117659287601196) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 7822338331533634011208) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225005487863463944) (lf 3375457) (lf 130851011411976) (lf 1225005487863463944)) (node (lf 93696104730989123407855638) (lf 1117010366271782998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150867) (lf 16643981390) (lf 14430150867) (lf 14430150867)) (node (lf 7584210993) (lf 828747552714588168) (lf 7584210993) (lf 7584210993))) (node (node (lf 10478164998020038606860) (lf 136352529055772) (lf 135249326424076) (lf 10478164998020038606860)) (node (lf 9224227824150015983770) (lf 98961281417244) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 9298113870836938735660) (lf 2056395) (lf 2056395)) (node (lf 9298262528114529304756) (lf 10403037198) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 24741897609229) (lf 864785690951942188) (lf 108861583835156) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 9150359766565317345310) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 1135006070466002996) (lf 7852597349) (lf 7852597349)) (node (lf 991345) (lf 1130517867491098672) (lf 991345) (lf 991345)))) (node (node (node (lf 109960357789828) (lf 3440955) (lf 8781280757807751200776) (lf 109960357789828)) (node (lf 12282405043) (lf 918844280247222339) (lf 108863999754296) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 105565196386356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824868412175078228012) (lf 954875276826361932) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5704491029) (lf 3309935) (lf 6124985642184786214924) (lf 5704491029)) (node (lf 135802505322663) (lf 1135043453861691459) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 138555109113976) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507191877809) (lf 698136016963354636) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1573022) (lf 900827138461597726) (lf 6494001589552452780046) (lf 1573022)) (node (lf 16980091061) (lf 1080969471201902620) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 9150449847353957941294) (lf 16980386013) (lf 16980386013)) (node (lf 135805189939383) (lf 882790749048438804) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 97318390243469) (lf 1116999921515298860) (lf 8781397859094644441110) (lf 97318390243469)) (node (lf 1035945575395639430) (lf 7822230222052832739358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 9150449851752004452406) (lf 16443547813) (lf 16443547813)) (node (lf 14167657960940944228416) (lf 1130533261190987832) (lf 14167657960940944228416) (lf 14167657960940944228416)))))) (node (node (node (node (node (lf 1138821) (lf 3318163) (lf 891820488761327684) (lf 1138821)) (node (lf 130303739076749) (lf 819750800632234030) (lf 8560081966206000955414) (lf 130303739076749)) (node (lf 57729796874311) (lf 7527091324072197799966) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 8855337975369133785142) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3375425) (lf 6789041405042750504968) (lf 11476787339)) (node (lf 16308920467) (lf 963880277192015939) (lf 129754720993336) (lf 16308920467)) (node (lf 61028331806735) (lf 117659824472116) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 1135019264605536332) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 98966046916740) (lf 3449251) (lf 81373255860236) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 819741997224149020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 9297942734051098345516) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085498367919587536) (lf 1130493675819008012) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 303139) (lf 954849988058832926) (lf 7674638246268285353998) (lf 303139)) (node (lf 532543) (lf 954873077803057180) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 8855337970971087274030) (lf 1826911) (lf 1826911)) (node (lf 1117028512710705334) (lf 16845537300) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 16845946950) (lf 2483101701)) (node (lf 91277957943850287122169894) (lf 98966985883700) (lf 127553416003606) (lf 91277957943850287122169894)) (node (lf 128106595131529) (lf 9298059819944828796958) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 900825483825446976) (lf 16577781927) (lf 16577781927))) (node (node (lf 112161729912964) (lf 3408201) (lf 8559964864919107715080) (lf 112161729912964)) (node (lf 101716973740197) (lf 1117004868713644108) (lf 8560226107782356140102) (lf 101716973740197)) (node (lf 5436465229) (lf 112163071557696) (lf 5436465229) (lf 5436465229)) (node (lf 9298226494919463764140) (lf 1117010363385823310) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171532423) (lf 1597468) (lf 91268860657676) (lf 118208171532423)) (node (lf 105565532897460) (lf 639004) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116164759) (lf 7896071249239915102252) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867061) (lf 1044920335097200652) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 810742502000967812) (lf 13087719478) (lf 135249460641806) (lf 810742502000967812)) (node (lf 12953575609) (lf 1080980466318344220) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 9298276001523035996206) (lf 15101321425) (lf 15101321425)) (node (lf 136905641238713) (lf 882795697320525860) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 15570526312) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 100060793167926) (lf 96768163708966) (lf 7010555477762724118670)) (node (lf 42336231399437) (lf 9150666011339979096094) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 9150539929242110165056) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 783713206178758790) (lf 3408215) (lf 7674728314962298044424) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 1008922875703066708) (lf 135255768875116) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 13690847308) (lf 123709085556937) (lf 123709085556937)) (node (lf 131957436235950) (lf 9298276037806919712880) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 153935386165256) (lf 5235040284) (lf 8560181039900245147660) (lf 153935386165256)) (node (lf 2056381) (lf 1135001672419213340) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 9150503889449974857772) (lf 1810643) (lf 1810643)) (node (lf 136905641205973) (lf 1130494775464869902) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1400875) (lf 16107724912) (lf 8781442893991406600212) (lf 1400875)) (node (lf 46734412128261) (lf 117658348077086) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 7896107282434980642868) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703836) (lf 1062940781927301158) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 1130538762775740532) (lf 11208351879)) (node (lf 106114751783085) (lf 954868685058244672) (lf 8781587024572645507120) (lf 106114751783085)) (node (lf 121510062301381) (lf 100067235512366) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 1117002666804363336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 3195235) (lf 5534662810227242549260) (lf 1543675923)) (node (lf 135802102669491) (lf 1080987068958376032) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309182611) (lf 136353669906516) (lf 16309182611) (lf 16309182611)) (node (lf 7584194609) (lf 936833943771676680) (lf 7584194609) (lf 7584194609))) (node (node (lf 10551960982613777399830) (lf 774708756708950046) (lf 7674512145478718750734) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 1135006070465789980) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 9298276000423524368428) (lf 6510321741) (lf 6510321741)) (node (lf 8121147447) (lf 1071941932995690510) (lf 8121147447) (lf 8121147447))) (node (node (lf 90671650296583557193433100) (lf 918841537910636588) (lf 127553281785876) (lf 90671650296583557193433100)) (node (lf 47834058006599) (lf 7527055295275178770462) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 9298113875234985246772) (lf 7852564549) (lf 7852564549)) (node (lf 794689) (lf 1130533260654116912) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 13154607172) (lf 1138823)) (node (lf 8707709976289488486540) (lf 107214061289518) (lf 7305739397988488773654) (lf 8707709976289488486540)) (node (lf 44535120437257) (lf 9150404802561591132190) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 7896125297933001785398) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3522881) (lf 9002650693891923230728) (lf 1155085)) (node (lf 31339638579221) (lf 1117002666804314179) (lf 9076870042139403075640) (lf 31339638579221)) (node (lf 52232104501263) (lf 138550545711156) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057823917) (lf 9298113888429124780108) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954862087049461892) (lf 3441021) (lf 9002677717688710758412) (lf 954862087049461892)) (node (lf 1515577) (lf 963857187447488540) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 810742496161595436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367650955440) (lf 1130500272888872972) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1351843) (lf 1080950779504255006) (lf 101164599672846) (lf 1351843)) (node (lf 4228243487) (lf 963882476215304220) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 7896125293534955274286) (lf 6510338079) (lf 6510338079)) (node (lf 66528440393833) (lf 828747553654112278) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 1071965573368102982) (lf 2483200005)) (node (lf 97318524510351) (lf 963869287243235380) (lf 8781695096670051434518) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 9150503881753393463326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500738633) (lf 918839882334961728) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2080497671) (lf 3457357) (lf 7674593206973476683784) (lf 2080497671)) (node (lf 134702322573461) (lf 1135019264605519939) (lf 130855172161606) (lf 134702322573461)) (node (lf 6510223439) (lf 123158187999296) (lf 6510223439) (lf 6510223439)) (node (lf 7584210991) (lf 1135043453861691470) (lf 7584210991) (lf 7584210991))) (node (node (lf 963857191810515078) (lf 95668450738204) (lf 96766418878476) (lf 963857191810515078)) (node (lf 136352328261812) (lf 16107044892) (lf 136352328261812) (lf 136352328261812)) (node (lf 1108007568553951382) (lf 7527172396562072010796) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434676557187077582258228) (lf 1130533258238197772) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1368103) (lf 13690830883) (lf 82473304375316) (lf 1368103)) (node (lf 12953526449) (lf 1117010363385823260) (lf 12953526449) (lf 12953526449)) (node (lf 942181) (lf 7822239241346715402292) (lf 942181) (lf 942181)) (node (lf 1121531563521933496) (lf 1130533259848810532) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 16846274670) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 963870381587324982) (lf 108862791794726) (lf 8781505959783715618958)) (node (lf 59928551661581) (lf 98967589650476) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621465828) (lf 8855446067257749012544) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3288457225) (lf 3359067) (lf 108860778528776) (lf 3288457225)) (node (lf 31339772698647) (lf 1080980471888609364) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 131955086458956) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584211053) (lf 698136016694919176) (lf 7584211053) (lf 7584211053))) (node (node (lf 253979) (lf 123156241842204) (lf 8781587004781436207116) (lf 253979)) (node (lf 2056383) (lf 95662746484764) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 1080958476085739564) (lf 1827027) (lf 1827027)) (node (lf 139104664461493) (lf 1130504671069667342) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15772000427) (lf 16913031292) (lf 7305739396888977145876) (lf 15772000427)) (node (lf 117111747322053) (lf 138549069316126) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 7822338320538517733428) (lf 1925315) (lf 1925315)) (node (lf 9335178535360133824700) (lf 1130537658029604902) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13356032135) (lf 3522869) (lf 6493884492663606050824) (lf 13356032135)) (node (lf 105564995961004) (lf 1080969474624847936) (lf 134152230699056) (lf 105564995961004)) (node (lf 130306960629957) (lf 11677581358) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 8855401035659521736776) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 3309929) (lf 7674485122781442850828) (lf 14161191059)) (node (lf 101717107859607) (lf 1135030264486920288) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 136353804124246) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 1130531058946473992) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12819095703) (lf 810737553727979550) (lf 6493929531958414721038) (lf 12819095703)) (node (lf 4094009373) (lf 954863182198259740) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 8855247898978539700270) (lf 8389369941) (lf 8389369941)) (node (lf 7986667575) (lf 698140415546802196) (lf 7986667575) (lf 7986667575))) (node (node (lf 97318390292645) (lf 954857684640227372) (lf 135249863294996) (lf 97318390292645)) (node (lf 127008023060679) (lf 8855220868584682405918) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 9150666023434607001652) (lf 16443580645) (lf 16443580645)) (node (lf 8389533793) (lf 1130538758212337712) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1204363) (lf 3408145) (lf 1130533261996294212) (lf 1204363)) (node (lf 26941189349415) (lf 1116988376039227438) (lf 8781478923887937257494) (lf 26941189349415)) (node (lf 114912455614661) (lf 8855301933377975222302) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 1135007169977630774) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3227973) (lf 7305577260705321746440) (lf 42334217805837)) (node (lf 64325255864357) (lf 112163272900684) (lf 114362363281476) (lf 64325255864357)) (node (lf 100949364581849158054887438) (lf 12214452278) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104127590605) (lf 8855446073854818779212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 3383707) (lf 8781325796003048243212) (lf 5838725143)) (node (lf 8120639543) (lf 1134993975837704220) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856248672326) (lf 9297969755648862617644) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662547) (lf 1130511268005314572) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351717) (lf 1134996726899245086) (lf 7674728318260832927758) (lf 1351717)) (node (lf 12953575599) (lf 1135019264605519900) (lf 12953575599) (lf 12953575599)) (node (lf 778319) (lf 1080959575597367342) (lf 778319) (lf 778319)) (node (lf 66528440295481) (lf 1044920335768289302) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 13959913552) (lf 10000343173)) (node (lf 131403519221927) (lf 1080962874132160564) (lf 9076626836764408348708) (lf 131403519221927)) (node (lf 5302231115) (lf 1080950779504345118) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040712) (lf 9298077853035035983936) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 43433863667727) (lf 3457359) (lf 96766150443016) (lf 43433863667727)) (node (lf 101716973625493) (lf 131948912164931) (lf 129756331606096) (lf 101716973625493)) (node (lf 62128917192781) (lf 112163608428616) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 9150666041026793046100) (lf 7449731119) (lf 7449731119))) (node (node (lf 7896026205551422750854) (lf 100060054863900) (lf 101164465455116) (lf 7896026205551422750854)) (node (lf 516147) (lf 819749693805658140) (lf 516147) (lf 516147)) (node (lf 778333) (lf 8855337969871575646252) (lf 778333) (lf 778333)) (node (lf 136905641320661) (lf 1130537656284774412) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 100617059360903) (lf 14228414548) (lf 90169885884436) (lf 100617059360903)) (node (lf 614467) (lf 95668115193886) (lf 614467) (lf 614467)) (node (lf 942187) (lf 864790089736650804) (lf 942187) (lf 942187)) (node (lf 2056435) (lf 882796796832153638) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3375405) (lf 1130534363923857512) (lf 2617434119)) (node (lf 3288719405) (lf 1116992774085738550) (lf 101166881374256) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 112161729380396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621449416) (lf 9298239982621621616704) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5435924489) (lf 3490139) (lf 9076734907762302648328) (lf 5435924489)) (node (lf 65424633159703) (lf 1135023665269669972) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 14362001486) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 1130485978969063432) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478020865789331144716) (lf 131954482479132) (lf 129751768203276) (lf 10478020865789331144716)) (node (lf 1400987) (lf 864790088797028380) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 8265096202707324796972) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513076) (lf 1130512367651176462) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8633859947400709554314) (lf 878300894926897196) (lf 8707691946493453205524) (lf 8633859947400709554314)) (node (lf 125908377247941) (lf 7527046288075924013086) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 963869282075787316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1024113) (lf 891809493645049904) (lf 1024113) (lf 1024113)))) (node (node (node (lf 598025) (lf 3522871) (lf 76974940848136) (lf 598025)) (node (lf 1466419) (lf 1116998268757762112) (lf 8781713125362212110384) (lf 1466419)) (node (lf 8117504253868195217548) (lf 136351119769646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 9150666034429723279432) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 8781289767206029213708) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 1135039055815114819) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726246480931749908) (lf 138553498501216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107185) (lf 1098963530357309448) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 105014031999119) (lf 864780749256523806) (lf 9076473702282449567758) (lf 105014031999119)) (node (lf 12953559213) (lf 105558351282204) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 819750794927980590) (lf 8389369885) (lf 8389369885)) (node (lf 136905775440055) (lf 1130500273425743892) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 130303739125925) (lf 1080971124496269356) (lf 90170020102166) (lf 130303739125925)) (node (lf 963880284776317062) (lf 7084360459103108497438) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676933) (lf 7527136373262611120182) (lf 15906676933) (lf 15906676933)) (node (lf 8121098305) (lf 16845832248) (lf 8121098305) (lf 8121098305))))) (node (node (node (node (lf 1597587) (lf 3375385) (lf 1130538759554515012) (lf 1597587)) (node (lf 25841409253391) (lf 819754099167117364) (lf 114359276273686) (lf 25841409253391)) (node (lf 114912455614601) (lf 900806792127774750) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 9150548930943806783542) (lf 16577847527) (lf 16577847527))) (node (node (lf 112159649513604) (lf 3211591) (lf 9002677715489687502856) (lf 112159649513604)) (node (lf 93091568025198314593337380) (lf 1008918477656555596) (lf 129755526299716) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 131953610063926) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 1080980466318344270) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615985488019) (lf 3211649) (lf 90169349013516) (lf 100615985488019)) (node (lf 106115288719541) (lf 12214255644) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248573974) (lf 7379562415175108132908) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16309182643) (lf 1130517865075179532) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274414894044026257412) (lf 11678277678) (lf 8781587005880947834894) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 136347495546908) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 8855401021365870575662) (lf 15101321375) (lf 15101321375)) (node (lf 8121032761) (lf 1107970730551590934) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 1071971070926241872) (lf 11074117765)) (node (lf 131403384971431) (lf 1135006070465912884) (lf 114360215797796) (lf 131403384971431)) (node (lf 1053954476615417994) (lf 9150539910550412492830) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803303) (lf 1116998268757852224) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 86871016292486) (lf 3391829) (lf 101164197019656) (lf 86871016292486)) (node (lf 6936804533563976614036) (lf 138549404860494) (lf 129757942218856) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 123158724870216) (lf 6510223433) (lf 6510223433)) (node (lf 131957436268774) (lf 9150666042126304673878) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3825377289) (lf 109964249595932) (lf 7674728317161321299980) (lf 3825377289)) (node (lf 1564861) (lf 963864884028997660) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 7822338316140471222316) (lf 778315) (lf 778315)) (node (lf 134706483601589) (lf 698140415144149006) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1035927981531652258) (lf 15033172035) (lf 7231916391796985692180) (lf 1035927981531652258)) (node (lf 1663171) (lf 109961766567966) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9150449850652492824628) (lf 1990885) (lf 1990885)) (node (lf 8389566525) (lf 936839992360697894) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 1130534364192292972) (lf 10134560903)) (node (lf 4362477613) (lf 918839888039215168) (lf 7674737344151785357360) (lf 4362477613)) (node (lf 130306155323595) (lf 123156845821996) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 7896125307828606435400) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080049508360) (lf 3408225) (lf 134149546344456) (lf 1225023080049508360)) (node (lf 93696104703966975552176150) (lf 1117010363385823299) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309199059) (lf 16912449614) (lf 16309199059) (lf 16309199059)) (node (lf 7584194665) (lf 882790748243132424) (lf 7584194665) (lf 7584194665))) (node (node (lf 85837127663780156267462668) (lf 138549404860444) (lf 9003074034455920082956) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 963869282075574300) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 8855401020266358947884) (lf 1663131) (lf 1663131)) (node (lf 9298276040562678857908) (lf 16845488142) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 26941055082509) (lf 900814494413422636) (lf 114359142055956) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 9297933719155262193694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 7896161325630509187124) (lf 7047258181) (lf 7047258181)) (node (lf 991329) (lf 11812429872) (lf 991329) (lf 991329)))) (node (node (node (lf 13422895238) (lf 3473723) (lf 9076428662987640897544) (lf 13422895238)) (node (lf 12148170899) (lf 918844288233209928) (lf 9076689898154307928120) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 109963242962996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091627) (lf 963882476215320652) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5704687637) (lf 3482023) (lf 6493920523659648335884) (lf 5704687637)) (node (lf 135802505322647) (lf 1135043458626453624) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704470319253) (lf 6641611587432091074604) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507057856721) (lf 1130481581190922252) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1835166) (lf 918823944785068062) (lf 6789149494732342476814) (lf 1835166)) (node (lf 16980091053) (lf 1116998268757737500) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 9298023799943902789678) (lf 14832804045) (lf 14832804045)) (node (lf 1117028513516142806) (lf 1130511268542185492) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 130304007577765) (lf 1135001675037114412) (lf 9076545764274534137878) (lf 130304007577765)) (node (lf 1646665) (lf 7896017198347805163550) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 7527172402059630149686) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 1071957876786708536) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 1204357) (lf 3350935) (lf 1130512371275055172) (lf 1204357)) (node (lf 6936768500368374268044) (lf 864786796906020910) (lf 8781442895090918227990) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 819741998834958366) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 9150485880549023481910) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3408193) (lf 7674485120582419595272) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 963880284506996808) (lf 130854232637496) (lf 8929043885775664726162)) (node (lf 61028197556295) (lf 123157382692916) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307900154029) (lf 7896161338824648720460) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 116558232961156) (lf 3187075) (lf 8559955859918876213260) (lf 116558232961156)) (node (lf 9076626847213796245654) (lf 864777994168942620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990909030104334484) (lf 7084360466799689891884) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367919587504) (lf 747682759690207244) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 319523) (lf 963857187447791646) (lf 96766553096206) (lf 319523)) (node (lf 4228309039) (lf 963880277192015900) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 9298059828740921819182) (lf 6510338135) (lf 6510338135)) (node (lf 1112522164304265398) (lf 1044920335634071572) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 1130531063107223622) (lf 4630585349)) (node (lf 91277957943850287122169870) (lf 98961281540148) (lf 129752439291926) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 918821190637289502) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 7822320312737077985344) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3457353) (lf 8707538817509052563464) (lf 1171471)) (node (lf 101716973740181) (lf 1117004865827602499) (lf 9076734941847163109446) (lf 101716973740181)) (node (lf 62127843434569) (lf 12885540928) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007367613317292) (lf 1080987063388209230) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782210711) (lf 94568939094044) (lf 8707610877302113878028) (lf 118209782210711)) (node (lf 1116998273120780468) (lf 14227767324) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804116066455) (lf 8855301941074556616748) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305913909) (lf 1130531059214909452) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1026919682631049378) (lf 12886237248) (lf 6493929535256949604372) (lf 1026919682631049378)) (node (lf 12953575601) (lf 1135023662652096540) (lf 12953575601) (lf 12953575601)) (node (lf 15101305041) (lf 7084369478396991160372) (lf 15101305041) (lf 15101305041)) (node (lf 136905708437736) (lf 891802896575283236) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 16846225512) (lf 7231862348606289805445)) (node (lf 8781505959783715651750) (lf 954863187500105782) (lf 101166210285606) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 9298239963929923944478) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 9298113881832055013440) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1006739465) (lf 3424599) (lf 107761266884616) (lf 1006739465)) (node (lf 9002857885867424645268) (lf 1008922877850550356) (lf 135256305746036) (lf 9002857885867424645268)) (node (lf 132505178579145) (lf 116561923440716) (lf 132505178579145) (lf 132505178579145)) (node (lf 131407344877742) (lf 2056219) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 153935386148872) (lf 116559171977244) (lf 8707754992490189996044) (lf 153935386148872)) (node (lf 1564851) (lf 810743593928343580) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 9298077842039919706156) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 792718756098211854) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3154485291) (lf 16644333688) (lf 9002803822876323872788) (lf 3154485291)) (node (lf 97926681115943860034904130) (lf 123155906297886) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 8855337974269622157364) (lf 1892547) (lf 1892547)) (node (lf 1139548161054703804) (lf 1130533259983028262) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 5239505895649074839560) (lf 13355835527)) (node (lf 132503030849709) (lf 954868679756505152) (lf 127555160834096) (lf 132503030849709)) (node (lf 130306155323589) (lf 105564793733166) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1135017065582280776) (lf 1941613) (lf 1941613))) (node (node (lf 5570224147) (lf 3178857) (lf 6493893502061884063756) (lf 5570224147)) (node (lf 105015777091751) (lf 1117015863829921888) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929188018558074372242) (lf 138552693194836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722499121) (lf 10402988040) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960982613777399822) (lf 774706001822973982) (lf 81373390077966) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 900819985864507420) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 7084360467899201519662) (lf 8389402717) (lf 8389402717)) (node (lf 66528440148023) (lf 1130534357884059662) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 90673421184014633310388236) (lf 94568939372588) (lf 129752305074196) (lf 90673421184014633310388236)) (node (lf 98531217785703672605851654) (lf 783713201815928862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 8855401024664405458996) (lf 7852564517) (lf 7852564517)) (node (lf 8389599345) (lf 1071953478740197424) (lf 8389599345) (lf 8389599345))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 16845930564) (lf 1204359)) (node (lf 8707709974640019669132) (lf 954858789453594670) (lf 7674674279463350894614) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 9297978755151535980574) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 9150503894947532996662) (lf 7986798663) (lf 7986798663))) (node (node (lf 3020136461) (lf 3547567) (lf 9076437670186895654920) (lf 3020136461)) (node (lf 29140480991253) (lf 1135017065582231619) (lf 7674737355146901635140) (lf 29140480991253)) (node (lf 61028197523471) (lf 105565330604086) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 8265105227498765598796) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 116560313360516) (lf 3506557) (lf 9076464693983683182604) (lf 116560313360516)) (node (lf 3825655861) (lf 1008893184392282140) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269653250196) (lf 7822230229749414133804) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1085497268139327664) (lf 828747552983023628) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1368227) (lf 1080971123556745246) (lf 8707691943194918322190) (lf 1368227)) (node (lf 516143) (lf 1008918473160097820) (lf 516143) (lf 516143)) (node (lf 6376054863) (lf 9298077843139431333934) (lf 6376054863) (lf 6376054863)) (node (lf 66528440393785) (lf 882790749182656534) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 1130534361642156102) (lf 4630683653)) (node (lf 131403519221931) (lf 963869282075697204) (lf 91270471270436) (lf 131403519221931)) (node (lf 1044945627757707400) (lf 9298077834343338311710) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642313) (lf 7822338327135587500096) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3154370575) (lf 3539277) (lf 91268592222216) (lf 3154370575)) (node (lf 103916265447589) (lf 1135019269370642508) (lf 134153707094086) (lf 103916265447589)) (node (lf 7583965263) (lf 131954281152576) (lf 7583965263) (lf 7583965263)) (node (lf 62129856700463) (lf 8855401042256591503444) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 963870386419851410) (lf 98960543219740) (lf 8560081960708442816524) (lf 963870386419851410)) (node (lf 516157) (lf 16643981340) (lf 516157) (lf 516157)) (node (lf 1108003719927611542) (lf 900814488709169196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434528969722038816768052) (lf 1071941932861472780) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10847144907794593103878) (lf 13691805772) (lf 8707538824106122330132) (lf 10847144907794593103878)) (node (lf 869299194305118384) (lf 1117024657037197340) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 827459) (lf 9150404814656219037748) (lf 827459) (lf 827459)) (node (lf 136905708339384) (lf 792724804284579878) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 4764803079) (lf 3227943) (lf 16846323828) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 1008906383028650038) (lf 127554489745446) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 100067101294636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 9150593972437638709312) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5435940873) (lf 3391835) (lf 9076689871766028861448) (lf 5435940873)) (node (lf 65424767508519) (lf 1117009266760155220) (lf 65424767508519) (lf 65424767508519)) (node (lf 131955422757064) (lf 136353133035596) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946257) (lf 1130481580922486792) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302683) (lf 123151745310748) (lf 9002947933666353479692) (lf 1302683)) (node (lf 1466539) (lf 1080959575597105180) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 1116987273641574444) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 882790748645785614) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11745452171) (lf 783720904101576748) (lf 7674674278363839266836) (lf 11745452171)) (node (lf 112713432342661) (lf 6420241643651337650206) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 7896125296833490157620) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 1130538757541249062) (lf 974959) (lf 974959)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 6789032397843495747592) (lf 7305658333200028598407)) (node (lf 131953275027628) (lf 1080969471201927232) (lf 135251742343216) (lf 131953275027628)) (node (lf 130305886822541) (lf 117659421818926) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 9298122893429356281928) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 3342697) (lf 78074720927756) (lf 12013723795)) (node (lf 135802102669479) (lf 1117024659922944112) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879364) (lf 138552827412566) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7583965233) (lf 1130533257969762312) (lf 7583965233) (lf 7583965233))) (node (node (lf 12819095695) (lf 810734798842003486) (lf 6789077437138304417806) (lf 12819095695)) (node (lf 8389107757) (lf 963870381587218460) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 9297969756748374245422) (lf 6241820701) (lf 6241820701)) (node (lf 136905775538391) (lf 747682760227078164) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 97318390292621) (lf 954870334929666092) (lf 8781695095570539806740) (lf 97318390292621)) (node (lf 118210990497927) (lf 9150368773764572102686) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 9298239976024551850036) (lf 15638241477) (lf 15638241477)) (node (lf 8389533761) (lf 882806692436803640) (lf 8389533761) (lf 8389533761))))) (node (node (node (node (lf 1335435) (lf 3457297) (lf 1071964473856475204) (lf 1335435)) (node (lf 26941189316623) (lf 1135002774548742190) (lf 7305793441184017317910) (lf 26941189316623)) (node (lf 128106595147973) (lf 9150449838557864919070) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 9298113876334496874550) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3293509) (lf 7674512142180183867400) (lf 112711552835723)) (node (lf 33538661720085) (lf 954875282128011340) (lf 8560226106682844512324) (lf 33538661720085)) (node (lf 100949364644900102929465358) (lf 116560447045686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 9150593979034708475980) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838921751) (lf 3473791) (lf 9076473701182937939980) (lf 5838921751)) (node (lf 4362543157) (lf 11543085084) (lf 4362543157) (lf 4362543157)) (node (lf 12617996332616565440534) (lf 7379517379178834346028) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443662515) (lf 891797947766325260) (lf 16443662515) (lf 16443662515))) (node (node (lf 10773348927599370608674) (lf 1134993975838007326) (lf 107761669537806) (lf 10773348927599370608674)) (node (lf 12953575583) (lf 116553870327836) (lf 12953575583) (lf 12953575583)) (node (lf 6375989279) (lf 1116988373153202222) (lf 6375989279) (lf 6375989279)) (node (lf 8121131113) (lf 1130533258909286422) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 16846028880) (lf 11074084997)) (node (lf 131404458762415) (lf 1080971125033140276) (lf 107763145932836) (lf 131404458762415)) (node (lf 15772262603) (lf 1116979577060179998) (lf 15772262603) (lf 15772262603)) (node (lf 13282196222757368004680) (lf 954868679756595264) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 96217938911371) (lf 3539279) (lf 7231952413996934955016) (lf 96217938911371)) (node (lf 134702591025317) (lf 131954482479182) (lf 130855843250256) (lf 134702591025317)) (node (lf 6510223437) (lf 13422411848) (lf 6510223437) (lf 6510223437)) (node (lf 110620845065368920025317422) (lf 9298239993616737894484) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675913) (lf 105564055535644) (lf 8707691942095406694412) (lf 1543675913)) (node (lf 516139) (lf 864785690750451740) (lf 516139) (lf 516139)) (node (lf 761939) (lf 9150485875051465343020) (lf 761939) (lf 761939)) (node (lf 136905641320629) (lf 1107970729880502284) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 127005875364007) (lf 14228676692) (lf 6789149498030877360148) (lf 127005875364007)) (node (lf 680003) (lf 98966650126366) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 7822284277342989189172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056427) (lf 1130511269750145062) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3457325) (lf 1130537662458789992) (lf 4764917767)) (node (lf 62125695688749) (lf 1135007172595253302) (lf 9076626843361478115376) (lf 62125695688749)) (node (lf 100344827939107644646129676) (lf 11543363628) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 9298276011418640646208) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436219405) (lf 3539291) (lf 127552476479496) (lf 5436219405)) (node (lf 93694038668630720082395158) (lf 1135023662652096579) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167571) (lf 15033172046) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 1130494775062216712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10478164980977407000588) (lf 136350381572124) (lf 130851279847436) (lf 10478164980977407000588)) (node (lf 2056363) (lf 900818886352863260) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 8855392013067104190508) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618382004) (lf 936833944174329870) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1417261) (lf 819749701120606252) (lf 9002839851673342902292) (lf 1417261)) (node (lf 117111747289221) (lf 7895981169550786134046) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1080962874132250676) (lf 1876069) (lf 1876069)) (node (lf 1024097) (lf 1130512369932877872) (lf 1024097) (lf 1024097)))) (node (node (node (lf 9195012228) (lf 3359035) (lf 8559919828922833928200) (lf 9195012228)) (node (lf 3691421747) (lf 1135012670153392192) (lf 107764488110136) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 138550143057966) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630956) (lf 9298239987019668127816) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1220629) (lf 3342701) (lf 5534689831825006821388) (lf 1220629)) (node (lf 135801968418967) (lf 1135039060579942512) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262509764628) (lf 136355548954736) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192074449) (lf 1130537656016338952) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8191210140077751713934) (lf 864777994370547742) (lf 6493992582353198022670) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 954868679756480540) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 7379562416274619760686) (lf 15101305045) (lf 15101305045)) (node (lf 136905775308983) (lf 828743699054944276) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 130303739125901) (lf 1116987276527599660) (lf 6494001593950499291158) (lf 130303739125901)) (node (lf 1035937878814244998) (lf 7379508364282998194206) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 7896071254737473241142) (lf 15906676901) (lf 15906676901)) (node (lf 8120967233) (lf 1044936279022436408) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 936857584546742342) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 864790088998453300) (lf 8560226081394077073430) (lf 61026049810471)) (node (lf 128106595147913) (lf 7822320294045380313118) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 9150593966940080570422) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 3293511) (lf 6493929528659879837704) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 1080976071694614604) (lf 130855037943876) (lf 93091568025198314593337364)) (node (lf 44535523156041) (lf 136351656640566) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167084) (lf 1117009263874179150) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118208171532435) (lf 89620801110044) (lf 8707601870102859120652) (lf 118208171532435)) (node (lf 136901614297269) (lf 12885426204) (lf 136901614297269) (lf 136901614297269)) (node (lf 103367511432038389123694614) (lf 7527136367765052981292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9224480056519836713138) (lf 9395462156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99517413499013) (lf 13087653934) (lf 9076734911060837531662) (lf 99517413499013)) (node (lf 1581121) (lf 138546787237916) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 9150548926545760272430) (lf 14967038111) (lf 14967038111)) (node (lf 136905775554793) (lf 747687708499165220) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 1130534362313244752) (lf 13221601413)) (node (lf 131403384971407) (lf 1135014320561684532) (lf 127554355527716) (lf 131403384971407)) (node (lf 1679437) (lf 9298113863140357341214) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 1135012667535769664) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95667109314694) (lf 3424597) (lf 8560117987306438590472) (lf 95667109314694)) (node (lf 9002857885867424759972) (lf 138546787237955) (lf 130857453863016) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 131954818023496) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913796782) (lf 9150666047623862812768) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1261038683465875464) (lf 112161125400604) (lf 107761535320076) (lf 1261038683465875464)) (node (lf 1548467) (lf 1008900880973791260) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 7896125292435443646508) (lf 680011) (lf 680011)) (node (lf 139104933028069) (lf 1130485979371716622) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1035923583015338118) (lf 15033983072) (lf 7674638249566820237332) (lf 1035923583015338118)) (node (lf 1728707) (lf 112160789856286) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 9298023803242437673012) (lf 1876163) (lf 1876163)) (node (lf 8389500989) (lf 1130517866820010022) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 1130537662727225452) (lf 11208302727)) (node (lf 7583703085) (lf 918839882200670272) (lf 108863462883376) (lf 7583703085)) (node (lf 114912724082829) (lf 131952938975276) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 9298077857433082495048) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023082331226124) (lf 3490145) (lf 135249057988616) (lf 1225023082331226124)) (node (lf 93696104730989123407757334) (lf 1135024764781297750) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916691) (lf 117661971955796) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 1130511267736879112) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 138546787147804) (lf 5534689832924518449166) (lf 1302559)) (node (lf 4362575925) (lf 1008905279020367900) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 9150548925446248644652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023543) (lf 1044920335231418382) (lf 2023543) (lf 2023543))) (node (node (lf 59926672416805) (lf 900827139401121836) (lf 8560226080294565445652) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 6715398556030482104350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 8265096207105371308084) (lf 7047258149) (lf 7047258149)) (node (lf 991297) (lf 16845766704) (lf 991297) (lf 991297)))) (node (node (node (lf 13422895236) (lf 3506491) (lf 5460875831733246869512) (lf 13422895236)) (node (lf 16308936883) (lf 109956397858883) (lf 114361557975096) (lf 16308936883)) (node (lf 44535523139655) (lf 112162266251316) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057873101) (lf 1008918473160114252) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46732801187861) (lf 3277173) (lf 6789068428839538032652) (lf 46732801187861)) (node (lf 135801968320663) (lf 10603446300) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 7527055302971760164908) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856689) (lf 698139315498287116) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15033958558) (lf 918821190502998046) (lf 91268994875406) (lf 15033958558)) (node (lf 1564735) (lf 1135012667535654940) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 7527172397661583638574) (lf 16980353237) (lf 16980353237)) (node (lf 1117028513516142774) (lf 891797948303196180) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 103915728511117) (lf 1135001672419401772) (lf 6789194535126662774806) (lf 103915728511117)) (node (lf 44535120453701) (lf 9150395795362336374814) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 900819986267308086) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195139) (lf 1130534360702631992) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p37640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1854360544f8a220b24098544d8de24d32a25c7130efd512640c8834a88f07441ad5445830e184416a81b0a887061c30981b0a883242c46e85a2a87f186ca1ec18f038150ee10b81aea873084c0625437913e21440d7543580760292477c8ef10a5214646c8850a867153c23954318c3a1e1ca17c5cb0d8d50b69e188e6a85708640d745318b961d4a297c52f0a9a14c29a5c06d269550a626d852ca84f1c4c2fc85d491c70ee4471542580764fbaa0dc2d5283523be44188ef0c65508e1d6817a8613183c28983e8860f0c1c1a38308a76f06149db541b830e506aa10c187059e06c49e68638a83f001c001812aa83b000c096541b8c1201540d854198e261e843c143f387760fca163c06707ed0b0e163833f05854c9e03693268c9710842f7864aa82f1f94a0ac7d919e904ce0198077001a027a097c133001e04baa09c18d007a06923aec0b101662ed23abc0e902091a9e3ae85bd0ead1a8e35385bb0d45215e47e8856a8231c943938e46a81f181c31b540d838e089a27dc4fb0abd1afe32c86bea817020404d540987320c029ffd3ff2565501e074812ca80b1e748d054039156242c4594e7f895e130425c8e7ea803024c5c742ad855a04129ffd2b90f3649fa9fec6590d491e16040809e8f031e042e28784838718940e14459872a11629fdc0bf0396020410753f9877215dc2bc83e0a7ef246c440c33b111e2202439c90510e54fd61048211039602729f9c77f0efa0bfc29553f185e214aa9f7c08101394fb60a9809ca7d7137438f53e9810202f29f3c2a702094f960c881cb003d4f8e16781b0a7c3184c1f3c3b307cd4f7e963879b25154f761d9805907d123fe42288f991f223fa9edc27b06b54f663c79282a7af010c08353d5831e18842ea53d38686157a431c90310c54f4631a93cf835e4f3636188e6a717003c9c553cb8392091245fc905117d4f262ea87b50e32157a9e3c1850052177c0ce53c58c2a19321e4c3b107914f0e483889a833306140cc53c180ba01e29dfc2450d814ee63da93b8a77b0ec42ee840b07914eee0f8835aa7731c542af53b78526177c016819aa76b1d3c3e440a581d2041a050c0a1000a02929d9c4b701bd4ec62be83cd08e94ebe0a68389022605929d6c14d071a02d40b353ab8c92131c38753a98e961ce42ea445983920994125445388a614e422c53a78f6615fc3a087cca74b164c0a6811502c64e8e28c93a1901220da9cfc7d50fa63afa3e5c5810f95043e3d987c90f961c4c2f985d482130424003810e80ff063401b85fb056e06aa03ec07f000601f29cec04307b52006271801d001e14b4295862307ed1ffe00088010ffd4e6e32f843c87f701ac1fd4821920a20821fdc3bb0a4e188c1fd53998bde0f629cbc5f10c9d4e5636b86030c714e4e2ef8198a723063c17681c089ff106c32944f989f213fc2af538f831e186c0df538d810a08ec05d538b802a02f29c4c28306b54e1e3a487aca70b09ec181538182d64e0405d53838086042a9c0c01502594dfe48388e6a6fb4b345c9809316854dee0748130a6f30ee40c68045003d4dde26d855ea6eb17d423683d8920317d423683e0900b201448053739ece3d942af5371908223a29b7c41526b54db62fe804507b94dae46c8896a6d305ac0958015017521064848840a6cf05ac060536588364d8e30c935aa6a303ac1ad484982d64d42403c8071091022e0a9808a846308c4115835aa6c302440498b40a6bf021c05e43f587760fd29aed339085d4d6e1dd83f6a6b3187c3138246a6970eec9a55357a6363d1a9a1c395075d20ce9a18832a6ab124c9a9c80b10714d4605e934f802a04aa9a6c6590d794d2e31383f6a69318940e0534781de04aa9a2c0e902554d0e48a88daa6830724125533f8afa141a99ec30d075d4cee311933987760fea99bc3bb0c4e0fea99ac18f0c4e070a999c579098a11d2998c375075d22c648a88b091e7240c479532f8e261d4a436c57908e9203e407886ca65b15ec995c37b26531ecc3e548939212224a993c6270381230e48a88c2916b206446e480b901622d2404c809118d4c9644b88d9108d4c8e1ba9300a64321a4482882aa63f18dc98ec893121223a298dc14f02a602f298cc6590d3d2436434890512194c5e30e86bca62b11742af53138392091a32ac5b90efd194e32985b90ca94c462e285cb0d794c3e2dc85bb0d794c3696b890ea61718743bf53098722300a983c30b260b0d3c12753038322064c1ad53018392083297fc84b120e224297ec26104ba34d297dc7b306fa1a6c3e652f9800a02f297bc06301794bd6405881701bd20a64438819921620a2406c80d10314bce2db83e911ca242444e48679216219a978c3bd077e157a977c4d70a314bb615292e8a5d709ec974c1c906f20d6a973c14b0aea0562408c81111861462972c27705b5238e2fc83de8d8b20fc361c9071095030e36185c30d890306060800d01852236407888c90c3203c43047fd8ffa238c2db52e3844e245c42ec8fd10b9216e48a885aa5c303a400f52df89b6142296ec05b01794b6e48a8832a5b3246441dc8e11075244e48a8912a5af203441752d58296023c0ad92d381be4b46414890b10294b3e2e685cb0b7613e4273800707c14b3604780911a8912d621b8472895712ac74c84a11d5112ae25584b51d054b2e33283550abd) (ReplayFast.packedGroup 6 0x54469888786aa1f15ec3e2550d80ba501a98fd31f245d542e30f9338aa130154a365507919a209a98fc07d083201841fe923d28e248fc91b911d0c124c7aa82c5770a0d50de0289436a9c715dc2af46eda93e1bb4a715503887e111c04f950184024902a7ad4f5246553fe08080f4a9fb176c3cd8636a98f00aca6354fb8bca0f2a700d4fb1842044c70054fb822e045460154f98dd216aaa7bc39b02ed53d609c91b4a9e70cf418554f1807253be2f783dca4771824309923aa9db185c3d18650a99700e4a6548b98a9a16a231dc6170f3e520a31cc8b9112916ae31d85ab0c7153ae28188e2a9d301841fa53b58f2a4ed2983c399260d539e378864ea9cb4c74a6d54e3a79a536aa70d4db0bba00bc47488930795537e30383e6a93f0144a4f54dd8c1206baa6dc5dd0c6953669f094d190a2510aa63c449277952663d887130f5d5086a1093e0a917176c3cd863aa8cb17d41ee5437a9ae184c10b9420a84f4c443be531f889200ac2ee931f277950864508853035d08d611a93f38c4206fa9f3c62707f14f6630c83f8912f17cc44b53d18c4a4fca9e7c61d118d4ed63049420a5ab0db496a53938076531a9c0c60927a14da630493cea5971824a4c460b8c1650da48ac06326d1242e03193809093018c42449058f6e4b2a481c3b929a123f602d807691cb1b44a4548e18bd6239246fc3b9284d236602c946486130ecc18448d781d64f9a156c0eb055923563c693d8830b06149c9488f8f664ed20acc14b02b105860a6816082cf05340b34197830a065a0cec1850339066e0c2819a82b7052c0ad415d829605720aac14b02a9055e0a58156878f0ec41e34169829a05a20b2c14d02c9058e0a681628367061c0d943e987660fa20d7c187035d0fae1d983ea90eb223c43a483d911e20f2418c88f106121fe470887e91a7238446f482591c22092000c8d90001227e46c889e915b23f445648a791fa229a40bc8fd102d21a6482886890fb242c43e48039216200a455c90b1155233648a88cc90df245443748b9920622e22a0c8d70a8123464688540919f234c2a048cd919a150243fc8d50a8121f64678540867721fc19d487b90f60cea43cc87d0675200e43c833a8003200c00054d78c26016424183e6a9ab187c1f9448f80a6123aa69c05d28e1510e02c9442858f0eec16353eb8f6a4faa9f0c05927c14e6e1de939a8f971ecc3e553ad8b2e4eb29cec3b927394dd61dc937492030ee4480539987724e629c8c06927214e5e30d9396a71b01949c640f582a203d238fc7b50e3d07560c881d4837f063c0df41bd831e06f221ec3bd087906ae0c681aa834f06340d341a9831a06a20ddc18f03750f6e1dc83da87c30ee41f046658f6e19923e4c7b30f911f1e3d987c68f8b1ecc3e243f987760fe2143c193050d139e1df84e6834b06340d24177829e05da3e6c7b30f990f761dc83dc87b30ee41ec534980d24d22a47c623291d516e0c8945aa66b01b499a536d87724db297dc58125f5534623483dca957136c294421180ba521a0d8c609030e52ac0d8420b84160d0410854cf80c201daa66c62326b5532e0308078a99301849ad54c7820a531600a809aa9870184a60c61f26b552fe32c869c85fb0bf40b6812aa6ff00d4a5e484b8c0e212c9bf940ea8c317d4a3054bd80ba01da975c39925d520be417833b11c221faa5dc05f00ed513e0b580ba9107017c0e048539106214a44dc39d0301212e0c383b31096226c0d8944f07d152e621c8478a96f0b841ad53cf830e4e5410c93cea96b016c03c54b380b601dca58c005017d4f460c382190dae4f42a57d3cd0c6952b602e8131000e01da463c7130f0d14662a088c70a3152ae9e68636a693063c17f9348a5f34be403b542da85a18d2a54c18f05de18940de41c1831e0702a53c6d30c6522f648588bc905320a41d1450181da157a27dc50109f50f2e1d883caa94b061c0d8546d830e1824a36545b8cba516aa51c37b06b550de0c3848f044250da0e1c069031e0bfc0e15327831e4c9aa15c1872855528628a8541118f231c48288d0a64f0bb4993549f8c1250eaa4ec0672671526e2ee86030dae18d2a4cc6eb0c715106a2088bc838318940e0533780da4cdaa4bc7bb1d89525698e940ea92717643708634a923019c9f4548f877601ac29383f8a91b15f4284490987fa01f2478c90911e1522e0f085e1089a51aaa44c16b0259521e01c807890ef245443b833aa90b0eb4139543b830e50eaa41c7130ef9123e305848f07cd52063dd8e7887ef0eec30c841f07ed51fe0c793268a1f1ddc183450b8a161514287547d806a01e2a3dc7770a5d0f7e1dc83dea8f3185c32654778aaa153c2945475869e0912a39c03500ed51c60198076a8df0d041224907806601e240dc907103551b616681b0a8c30ee401f9460854f0ac4153835aa8d7195c33c546982d602f2a33c5c70b92007aa32c3b305aa0c24a21885190a2227aa31c16b27d1518623783dca8bf084c05f545d807602720b8c1710179516e11681f1010a07529ddc71706b50bee17a82fb06b5239637f864c882f105c32745b7921223942db48978d3a1a843e193ba900b201444b48fb8bde194235bc89f0d6e236447d5459810202faa2bc01501454f8e2f5864c8c23061c026861127c5515632c86a083830bbc0e054538762009c1e554518de2)) (q (ReplayFast.packedGroup 6 0x3c5c02c8401270127460a8815313a2273c00f56598c061764364815102a6063c00f83b907763c4c78b84010c6a239c9e19658acb7077c781565987763c5c200848f26363beab2bc11502c5223e2bf837b111d595615b81a6aca702540ad467f8cfe1a2c2ea5651877e0eec295564f8942159404a815b2b5658eab26c5f50be61412b25c59f0eee049c29656498f6e197c2af56478322063c12256458ad2571ab21c11f024a007ab20c58b029615a443e563f839e092ab1ec3b9077a11cab1dc5652c0558e6344867d0ba958de39d874d0ba958d62e285b90eb158ce219842b0c324ce2b18c68f08f558be2b4962c83d715542a7852c83cf07ac19981e6ac5b0db4047815aa52f4a5c8698403254951563799454ac57196c21e562989ae13cab13c5f30d3e11062e5875a849b14fc22084f0849309341a48248ac4b199c994562389ae2332113c6b5044d58862bd9328a5c71ad497187d0ac3f18940de561d8e520a7ab0dc4e301e958661bb9328ac2f1514296561580ca06ea12bc257038e19c404a81e8a7cf523c9f38302ac270e4c1ad56098bee06a2430c22710c2125aac5c36d2b6a1ca441889112c114b662f9958b0d4105a63e892d902d1584642f8226ac1f01a40dd560d8bee069a42fc83b10bd582e42c92d702b9582633a85710f81581e44688ae853b0ce40ec829cac0b0cd414f5603886a1152b00c7430f9157fe0da9408abfb1a3434085d4abf719642f9869cabcf0df4af355f987c614a2afbc7770a5957d63a095ecabe7153c23c55f18bea0f7aaf7c55508f157b61be95eb8af61f22af4c2db10e620daaf3c57b2ba557962fc83dcabc718840de55e190622302aefc2072bbb17dc0d555db89b614aaaecc3470581575e21a8496abab019400f55d38d224ca2ae8c06b2689573e9a98496aa231874a8853f78eda09dc9fb55cd8c3a1df2ae5c62307e557263b2876d1d79571e07c8158921b243414f55c589b61412ae1c3490411570633a8bb0ab7f22fc27753f7a7ee1f42adec395049556ee08b82da85230a4443b55b984ee21daadbd5ab08a156d61b3856b012a56ce07f815cab6356ac0ae55afa61e56b630a864e90c3218445b55ab915a20b2ad4c6232991569e2fd81a6ab4b10f42af55a39032207aad0c5f52b3f081c0e6869cab3b1424282959b808651920d2c041034956661908652ab2f01ac1fa53b3812602bc12a81672766565640b8838ab2717c4aa344178bde105a970c06325c1564630981aea9471d643a9827b294513d646688bb09e9563e03394c0a9f713b4a7d558d9016233a9f9c06527e5562e2e58758aaef17f4abb464b8dee192aab2c0412ac956261ad95878e2e0a1aac2c03b0219560e01f83daab0317f402283e0aaff172c2dd8758aafb03a415a810aaaf7010415d9542aaf30adc0d55577808a0f7aabac45b0abd55ce1d68182aae30884a6e556f882a240aab5c5dd2ad550b630186d5090250b2a34c06328d155b62f78421120553ae02194ea920700fc481556b87960f24ab4c56b09ae559e22a942b915a233a306c60d285555962f89563856a06aaaaec2952ab955860359362aabf17a41e4555d8bce066aaadc4370cc9556630c864eaaaf09ec182544f80c6513aaaac16b00c64fa2aa9c06726c555466518cc10fd6330aaa7c70304e5553631381beaa9716840c154b1a96201e2aa4c3ff286d551e01b81a8a85b50b41f35545917e2342aa1c5fb03555506018840103364dc4a07553f80be11f2a9ec5430a5954ee1bc9300aa7317c40d45537908254d64748634aa6700dca5e5531806623f2a97c03700f154b6a1e81bf03564bac0d4552b8bfa06aaa94c3490419549e21387030c9d549601c842300f5548e2fe81a8aa4307ec0d443f780c20fdaa8fc8410335547602d847caa3708e405f46ed8c121bb223ec03700ed11de23b854708f95086309805904321204a10545f8c260164361945f035d52562ee9495298d4fce12093f2a9cb5394a63551787360c12a80c60711d2239c44993c3277a12941f351798e661752055d1790156017ca80923c90a707dc32e8852aa070e4c1d7487990ae21e2a6cc27b0579535e31281bea9a71e44318546d83a21752a13c5f30f614c7e07a801ea45f1d243a383e0a3eb140c1f048a18b861a72429c08303a902ae05591788fff1874a1343c78e921412055d23d01a202ac9184187a61e4f12072c6150bd61bc432640aba2f248bc03e931f084a107c1fe923d247248dc1d9861329ae2274450889310a6032c88e803328e2534c006800f23ea540c05583c7236902ae4498051030e039401787ff079202ac2f081b324820b3437f8201290a48ca98fd31f2a2e48bc03e923f07fa48f4241878928da0eb4a6c832aa8db0ff4a8d94d71142214c029951d28da48caa8ec79d23e5546e241805d297a001c09894d985925362a8bd23d24720184a80d47101964472a7ac44727794c7e8bc922f00fa4c7c1fe923d2a2e535c44e88932a36032c88e803328e2534c006800f23ea540ca7a83c7820e026c27482012a020f1aa7ad1b529ea00bc37f83c92a03178492054f5a36a53d401783ad079209cc2f09500aa3701f42129236aa3317b430b879f0c99545e03e931f083e48e2a7cc59d0b514c7e8bc931f00fa53e491e551582be544e2d0817ca9f30ff491c922f29ae4f0c47394f9247d) (q (ReplayFast.packedGroup 6 0x10b434986d4890f181c0469049029200fc01e8f171fa23e84a168fd908d602840eb8185107e211c9e1936b090d122e824855d0aa6152c2ac80cd01b23e9c2459373207a5b04a3c448b8c0e412436b848b2d8a4fb40508021007e00f40eb8fa50bbe599a245c607009e02340a48027293623a447388932786121e1f383e90916121cab54fa7a09240b480f846b28f25a5c0508021007a40140eb8fa729364dc40c256c7a7da5b16235846f20115b0e0108027004a3f447d0846f040a028ab60c00326355afe5908c53012a32d2b5ec43f2d7717741e456b9882a3c92b5bc4152d655ad632c861f0de61b02b59c46726d95aa601e96a8ad630114b5356af840211ac0504ff79fee04f47c356ad8fba3aa236ac6d51cc55aae37f861b2b595aa62fb8205035151e623593ec9fd71e8ca3c4faf806e5a9a7a3c6ff0bd61a82772c55302221564299834b06aa09147ec8f471faa3ebc7f38feb1dca08842898d92ad4f07f4b0456a5806a041ab51c063263555e62fd9578ad43053ca11569f8d8a0662b4ec0312d37557c44c9699900e0662b4bc03f08d24fb2b4ac3550686054c04e80a1007a0822b49c40307cd5a460a88153031e01b400f568f8742329ab46ccc5164a025462b5327a64e01b431381c10a5a4ce2b45d57903560ad428456898b32059ab43c5d90c695a16a0b8cacad071f7c679554d9fb240f43068fbc9f3b3f642408fd49e3704643b68f9c9dcb1214241902c9d9b01b4aa64ec99d9a3b2406380cb1dc93b2676480cf1e353b367668efb01aa3d5ab40c14f02f559fe2a9854b0b5159f60a7817cacf317aca73c61529cd59de22288cc9dbb3b7477555ad8bd6193a7d5cf211f563f740698ee6a8731bdcad64fab9fba1b4402d94391e413c4e5f580b318651b463688fab2cee3c4cb3c567ba01a411420090229e2717d401c84231e2559e61a183551f5659e401b82071fba59ec01a8f830ab2152c01a85072cfa0774790567d98b203ec58b567b806e3ea2b3cc0771f55514632c9450acef154c2a5814f0b5205f2b35c355069659aab3ac6590c2a1bc435e5673a6364dcab38c7330e3d59be806840d206959b639987c8acd7091c7834fab9f563b9ab34c34306960eba7d5d31b1f563f72b32c7a50c99598e12581beacbf408c201900cacbb002c2ea565b93561752b2cc6150d79519e30a86f326993b8682d8edd9dc2100476e543981923d6a6b5c0f91ad5416e207900ca053031c7ad50138c3e1af27f1d31b1e813ee62e586a49f5703340698efa9ec7010c3ab4f33809e0fa2795c65927a93c962fa8f129e2f17742ef8fd1008a3e82789c46707b93c2e03b842c9a7b1d043e44a1b82a2054ca334a0b864205ea4fac5c30d4927a630d864e93cb1bf432746d19fba4124368834306aa08344f285590a9600e401a85070aba11ec79081e113d2113469e8f8301f62cea4f4c0392019279e37b84ce93cb3b9c0698f20818b3d4c0628fb893a3054c0a780c58482031247ac8f526d60f224b4c2ed283d24ae026860c8da30d0c1aa820d141627941a18355041a05441a5854b02a6279c50d8f1313d225a4123818f003e24acb2e8f2f0da227d4b2c8f25265228043e787d30f763cdc4fd879f1e6524ae789892b01223caa4b4cf1302a6053c4e8896920b6086c05d8f6292d327440a9814f018a05440a98f0b031e007c1dc89689e273c4cb2d8f2a9437279c4f2834306aa08342ae81510696152c0a9847b0772007c0c782471e0e3c2c4e88f1314363caa789c1dd03c23eaa785cf0b0436085c7e44f0b8aba154c2a585591e8608649b94f0782a6053c06249e793ca0d0c1aa820d0aba05441a5854b02a6053c7f18f0b1fce3e8478381e308f60ee400f818f048e3ebc4e88221018a3d1a4f2c34306aa08342ae81510a96054c4f38fe31e1627947d081e31e0e404c23d4f079f42078c0a8815313d211348098fd093cb3c2c7f1834306aa08342ae81510a96054c0c69379003e11ec7e8844d13ca023c4a14a1b9e0e3bec781821703be2742505c15102a640a24f3cf1706860d541068f1302a2054c4f381df03c23c0c0c6801f03c2054c0a881df1e064de42a5855d08f63c1c1aa834b2636091477d8a1b042e19d45054a1b9e0e0d541a1834b0a96091477d82172652286a814c1a9031a16fc00f49e786860d541068f131e2e40a42a5855d08f64c6c4f349e982a2054c4f089e5003d279e1aa81510696054c0a7824513a225a400f89e712ca50e44f04969829e27a44f28969287302d47a7844d1df540a61a18355041a05440a990138772266400f4fc5a636091278bc34306aa08340a881531e563c5c00f818d1f5607744cc4f1786860d541068f131f8a3cac0a9814f07720eec80990290056184c02c94391f5607742f481991e2e20faa1cc5bf03513c5e361943b035e50e47b14f138aba05442a58153031e007c1dc85bf08f63c4c7958f1703523eaa78bc1dd2cc13c4e2a5855d077211ec1dd965f03be178c4f296651e263c5c01896631e4a1b8430384012ccf54dc0c256638a9615741dc847b03be2794b328f13088e598c78d566583be5972b31c6f70dca27d2b2fc5bf2cbe0784b30c9e52cbb024449556599e563cbcb2c965cacbf06a4781565d9e5e3cac2ec834306aa083478581510696054c7838247043227440ef8f03031a4de400f8f130776) (ReplayFast.packedGroup 6 0x1014a4a53d388165392376c40b0dd925a62ed8968a77f186cb3253bd809e5a4a9dbc4a12c754e8e2c99656a6f71604b18537986d2571a9b5c06329114d5e0269570a6130144a1d52ff86da3fba7cec37b1f393dee1b88f7aa3eb00c4aaf505b80b2564281ec5fb2ca9105e30c8416a06b00bca7d48e18be206aa184c61b11c1015e02b8308a05b4f7c3c6879525113cf62fc8f3ca03f0114a91501786ee5882804c42529e140163d9846708b64f4c9944fef8ae6594a7f3d36d28c2081a7f1c56d01f60dc40ac4fdd8ee21dd433f4fd98af213242d44fd586c209741d14fd18ade58b27a9c5731ea53f263a485089f8b3c8c790855e9f7b4e8c0b24fb582ce56540704fa98b2604540b24fa784be4b527d2c38b26113e8621a856b0a813e763a187c69f1f091c12580812ba93dee2ba815a9eb712e406f4f578d361f2a7a9c09102b511b6354870a85970b2c111446188c211b42af42df8be63caa16ec2df066a0b727a7c59726aa058a7a1c03b28ae56127a0c04d29b93cf602191f49e7701749bd4f25822a045c6064ee598ea096465843e782a2054c1f349d18cb2404a4b4c6050f1a18da0d7c00326b5052636994da809352bc0d740238046012477340c5807e10ba025c5eb0c322792024c04b0da2053c9f4804b0da23d0482480c500920ff49f6846f12d2054c04d81d7087e51e479286d513a1012e02483fd1e8241242a9855900c2017c02d805d0a563eac02593ed018a11bc79e80aa80933eac7a090490aa615640a9947901360314a3081d70292286c024806100be016c02e852b01563cf4b3d86150c2e3cec7728f909e7b054c04d81d727da10fc82480c512d21b5479e4149a0923d04a308f43029201e236ac5e92d3905267a093ed2092054c04d868703ae031436a94790092018402f805b2cf6052479d89689e8741247a086d527da054c04d86990c9d3d0600180330da13cf680290091f6a50dc7a749699f423f4401889688c1701643054f3b9e7a41240a9809b040a3cea79ec55d0aa6152c2ac8fc9202e40f4816954926e53cee4e88f25113a20fc361860d2a9a03447a14f25a01203447a749d1a47a03447a0489d806217a40cc46d582a6026c243c6930139008e0118faa830b019c98d402380460ff482494612cde41242439478809751e47d54023890e008c44e8faa8047008c7ee804b01b2407a0a4c35506964efa025cfab0096061436a8fdc80973f7403386d48047012c0118f212092121c0258025004e27440a48fa493a3412424380c582a60312025c48720923eaca3c804b1f563f744e886d5029e3c5e03293e893a30d541a5814f048e030436a404b9f563f74824804b0bd6196437889d10d3a1a7c23582051e2e412423586150de2196436082131e4a090436ac0d90da93c96824846b087e013c06c8fbd2d8a564497f955e9e2f036491e49d1a0923eac2438153013a1a6c04d4969a092054c04e809b087e075c1028fa10bd25a6a245c4211e49121e7ee800300960d541a584870c36122cb318003030a1b42245c04b090e186ca269048890f121c824804b2cea000cb3580cd1e85121e001804b209206b424394672cd603347ad448780061b4401f84872cbe412402585eb00e2122c21594e6891706b4001966b019a3d4c7ab94211ec9121e0259049090e036481a44878c321bf420d95ac809741247d5804b07fa518482d904487cf063401e801e8097012c822414988de4fb2025c14900963eac243848b07ce25a41dd9691007e40321f3cfab0096121c1dd89d12d2200fc01d803d1fa2405c36b83e693a33eac0258149090e122c824815102a63c5c9bc89d1247a40f47ec8fbd0bbe226278bd31b1fa203347a749d18bea55ba245d0492d8a000c9f644878292012c7d59049090e000c03394790daa3f62243c48b0292012c243896993a225a498d86d492d341241aa834b12d12746824835506963f644b4cfc52d69121e24585dd090e3f7244ed4792091121e98d80cd1e86121c44cc04d2701122e025848b00da0d541a5931b04963b32245c06d13a2122a36ac0cd1ead122e7ad80cd1fb9121e2ae85530a961564b3943e7829e3e947bd85df202e180c31a88e910824edc09b8fef12d23e3a0c2c14f27d105260a4800301b2033c9ab414982923eac0c2904902a6036404d848b264a1b520c2d3ed1f5505267d5904902a600840138025029211bc05182051f510526b548fa480973eac24381490096008401380d92d8e4122025d04902a6012c06c809d28f2026c0c281d7040a22641f3923c830b10fcb5d96c4818b081404d404ba092000c01d80c5014210fc02588932d760364b6240c5807a00ec00181d7009621040c280cd1fc5012e0258151029e227406680c50c0e0fa4288931b025a3cec09b8f3c818b4c6c7a9404b82a6053c027804d009603120a4c1491fa91b5621f846b08de3f649de8fd0891741240eb8205030a3e820a4c04f2092054cb61904902a6052404e9479013610fc2378fd903ae08147e893bd1f4222641f3c80703090526303808d029200fc01e8f171fa23e8424580a103ae061441f884727864dac1f383e9079210d42c784a52ad5122e01f8fd11e2e181c824843f08d60f247ec88912a024f0ca6d84af07cd121e7d580712092122c7ea8fe7009e1b5401084868dab3f9c0a9809d28f2026c2378f9d1fb2)))) (q (q (ReplayFast.packedGroup 6 0x1654971413f906e208409f577f92321f42bbed69106b55dee32487aeaef3565406d5777adaa07a2bbac1ad060508961c7885b10de0892bb9c31307455dc6031812aaedf0e3c43b576d807e502abb5c59f02ed5da632487b0844f0e3c059822689ef15bc27b5767888e47d227bc0fb09ed5d962be8472aeb712fc071571f965631c4bad971f19ea071c12a94e7104e216c66b838f044d5c7eb8f8c70aec7167c0938176aec3188c3bf575f8d5e5ad2baec855104e0db40478e8903d2199c3e54e8986da3f44744575b85a63172165c8351072200c42e82caae6b20c4b9a508d811e4232bacc14b105d5d5e2ab85490a0d5d56413838f25b64bd2ba9cc7104aa3172ba8c8bd09e50b4e1698182ae9f135c7dec5931f795d3696880e2ae97226cad1d5a3028d59762b7965ca8cf51c40199466ae9323cc47557018ade0d8cb2ec0fb02b1585602d805f04890aae1a782ab04115756aea8cacab87570c1d742d385a65854b2e826503920c8cb8086912e8f33cc3ed8cf0acbb0b4c4478ce106f23d5c665856b2c2a0c7464d8c7113760c341d283ad02fa2cac07d809102ae20b441588171042051c0a180750222045c65e8ce90b3e05dc053965d19e25cc47ad565d8d225d1cb0c965d0a8a187c30e8532ae8f1a448be863f2cbb463c1bc87c72e025d1c39d81cd2cb95d1e1bc8f570f8e0adc9fa572786f20a94b93574581f658a2ba1c3e12b0200fc103570186f25c043e3561586f25854ba0c39504ca0ebab96c5c70b9a1af2b8dc379033e5c6ab78c00b003a041ab0acc7105a60de47ab8ccb2c2a09ac67884b904a2223c670856b1656024407d81572c3f20b440b971f01bd58561bc95e3875e50561cb817ca5cf51cc01a800f020d46462cf812502ed463e1bc874d0d2e1f1a8c2c61b0c9945f63488706913702440ab42d3a30a0b4c1ca889a9c3f0dc47a94145828a20da5e3c37125cd0b468be82d122d50b4ea0a82d319591d7631e87ae85a746141d2918507260b4caf1961f2c2a06ec0348393072e326c3ae8bc7022645d43e7917285a746141c982d319351efe270876f0e6e09fa169d185072e387cb96837f068e33d4638875d178e4bd40a68599106a20ec48c8113018245fc8c38219042a1f4416782d322de464440196f10f7e42148c780d90de6462a70fc3a72309386670f87631c315cfe20090caae7b09ec180573b822645b20a2c82102894616a0a8cad19ea4614b9cc3232dc95cde37b842aae6b24443e0572783ea0d6a243c487040d4616a0a8cad2e4e0de41d75083a106439c06a9184ae67420c83680cb21655cc612d8cf0ae5f0d3c1034823902e208ab96d72119e95cae02d8077000a02eab94d41f297942367bd92d101b5038625f80e0a11742343dd908aae4f5a14b92ccf52e4709acb90c7d519e15c7e0598cd6ade30de402e8077033e5bc2b8ec05d02615c6e0198206ae33092c12286212e2f017ca1e5715a25a42d40639186a8cf003404e52e99032055a16ec39d25d10b663469466845304440bb422584520ce41118225014e1f3c16e817684530b5c16c81110f9e05dc0538228ae271ddc0938304ae23044c16d570f8b324ebab86d61f266a06ec034852eae1701d465e56fb81ee5beab84c0b10b2e3ed2b78c03505795526aa496f0ae0f0c4c64d570584fa0afab81c857107158463569610ae030adc10456ff86f65baab7ec6911f395bee0468154adf320a40aa4ebf8fbe1f8c75f56f5895e5bd2753c4a51d4d5bde25c8e8eadeb55ac0588858ade751247a956f19d861fd476056ef895e037ab76c349041d5bae34787caadd31a4c10456e786c63d4ab72c7d319e55b8e1c1956aadc30fbc29756df902e222c1d156dd8a8a155423d56c383265b0ab6dc5432be55b663db81cd06b5598e1bc81a10e8e0afa97ac5992cc5216697a8838901b203442c421f8672087c16c56d7871a059ab62c15104fa4ba2727c0b92d89393672687e71c9d545e057838d2a2d5b5642b882cada701a40df569dad3a20d2b68c85b104d0b7608882dcaa8315c433a9540ad9f13b4a7056cd8cb20822b65c11702855b260468f7aad8f0d3c1a0835528d95b1605b801e84ff09fc38f4ae5857e0b0402081a895c72b8c57285d4ad8709f400f56c18e8e1ea2b5ad3ad071a5842b4ec81929cd5a6eac2800300724ce42185693848e59bc1255691886e10e40ea5687807e10caa36d30328da0d6ab3dc03d2a7159ce01e940aacdf0194a1e566b8c921c32b33c27f06b559961dc83bb0851598e0578166acaf04640b04e8997463d4c74454dda9ba0b12b2ac35b260607342ea555f86f2557ab29cccb1ea62caa3aec75d19ad593e218963b885200e4a5e5631807e0f82b10c0150261575612c8c70ab8f1c642ea55918bea5616219842900c24ce2ab8c05f03754bb60e4837900464bb4103556b8162165c0b3555f84125536152835aaa931fac3f78ebeaa83024ca91c4a52c05525633a9494aa430734aad55178b26059aa80c1cd0cc953ee01e9520a9e304642c98164a9cf15d4b1654e58baa52bc0db8302a9bb0d3c10754af8ee21dd42ea5495812607a2a44c0f704ea0b02a3cc27b2a2d519e1bc82670342515e0e48208a89b1ae435d85d4a7670e349d9543b87fe5402802c581200950de3049686849b14e4126542d86da593a14ec367053950862f49540a7bf) (q (ReplayFast.packedGroup 6 0x215c413836d0296589416b8876aebb03ac145975d011e0db46788ccb2ca615cc338882d115a5eeabaed79905a6321c047836d2f860ddc2c087c90f96199c047836d105a20ac40b885710d222fc0f483392e8e1c841ca874119e2335c67084af01f215bcb1480df053e33a4053830f2ec6326aba9c3770f91584634a873f0f8945e62c087cb0f921a0c34a917885170a2c0be5415871a5842a00c6190ba94bce35784969fdf0cfc1824dd18e821f1243cc003017d0a2e1458182851b0e6cbb141e585260a3443c81e491af0d9c46b428b98ba2cac075837725e65bac050828b18e20db4a00837705a609540e396252ea6374407d8fef1bbe5054416575385a60ddca008255038e5c8607c9624ae3f09dc4178feeac4b0db40aa90fd105a0424a0ac8570afe58940f4428b875a0db40a580eb06ee4bccb759401072e0b4c1d78251190e31c4b2981c7071e0a2a979d2f3165521ee434887aa5e703ac1bb82d306da023c6438c712ea633c40e380f902aa20b442b81e90cce19c43e58cca85170ddc413882d10ee215c14581e903ca199c14787cb2c3202842bf810921fd0b5e14781e4835b1aa43834161871221bc96d82d702c206b40538244a12b02c49d14f75af1a20aa0ecc1d910ed235e413882d10ee215c145c33905160792091c36f029620bca7340eb82fa5a14091830d19ea2cac2ba8c5d2c5a20ac434882d115a209c1698c8706d20e5c1d483ad01f241c464d941504ee5874b8f829f19c21c846438c9b04ee0ca459580f9029e3174047836902960e2c43b81c503b2335c3ea954119e2332c2be8f7506b6425487e80eb11ae0a1c1eb871d0a0942562be93932eba4b7c00190949eeb3c349c98f74a0e30c84b72412382fa33d4595857518ba58b4413885b02460944bc4972104d231c40e397968247060c979839b19ea2cac2ba8c5d2c5a20b442b8827011e0b4c643836902960ebc07c833f2ede5c84b728c5d1656539c41688ad19ae55046658123011e26fc4dd82d32e26425483886492756199c7ee8ebb2e171c843d4507199d2335c03e8cbd2e160fd41f29070a12b321c59580f9272644ac84a86492756131c237870d085a1aec99c509599d2335c65e970b07ea0f9484a576f98ba321c6389753038e0794be0828b2edd4cc6b919330af8b17dcbe257cf83924c04be6c2092f9700f447057c985061cd49f557c7a5b626e2be2c03703555f0e07c8154a6630e4c99852f383062cac67a92f306ba0dd41d58c5d29ce209c047814b19360b4c6438277071621dc18780f92e3e0764be0d129272646eab0ec0ff2c395efe2f6875aaf7b15d49bc566f8c3659babc2c7450f615ce61b4856f01fe0562b9ac035020953c61c494f0ae6316e43aa52f399ea4bccb4293432e415c960778286ae3f0dacb8f94e6aa570114a95571f81f25a26415886905354d0e1349342a5e74bcca0ac2d3190e31746388cf519362cac13b81c706de539c1c39758a5e7060ca0a9725075d4b5e990829e921f243c96b9378a297001c0078076a2631d142ea4ebb8aea0dc4b9a8f7a9d4f08341048e95807a550a70cd73118e11cc600b800901391cb601e803b057919ae70c87650eda3aea2d6c7310b5a1cb2169c1830cd60b4c19197469d13000c0834e7f80860af231cc0a52f150b4e335971f072a5ce41bd82d3075e3a243e487c70b0218e405084d11cfe33c489886a11e8e4c3c8a586d3229939fe73f8ea71d2944c632c84d119e239fc8a686ab19ad3a26b9c866b0e865d1a6aac0190016026a59fc599072205923a7c37b0e9e15fc3e649b987225a22335d71f072a5ce41bd8269075e0c8c18e830d2dd6223c169817d014218e43358c5d16563a24416882b102e20846798c9b0eca44c43c0859f19c2332c07d97850452050a335c2d30c7233cc59f8c9b18ba03640668b2b02963a244dc89bd19c2332c413882d105620c4039807501f615bc48988b1115a20840a18cd7022e548c339866b086a0e2c3b285951f421f4424984d90d664bca59fcb3f19c22cac07d95a31fa12cfe6aa8d41167e5d2e07d856f2e955eeea918cd6a67f0f5c081933eaf735e2c01b82bcaf6f0ff48fa57b5a83e01e2bcfd41f27815c1eb838cacae735a1467a971f2e7209a4b90573999ea5ce4bc452dd848e09240e792dcae7333d4b9c979eaf670f3499f4123824657fa3c1c6250f055ec632187b0af5f06440c782469e2f092c78b8246ac8f02f4b23578b857a5e2c0d457ad80b64fa2bd5c5f70d3d5e7ebcf8182af531db43e857a784f61d1c39b94e4a88f1edca2357a58afa0f3428257a38b861a7a08ec123023a007abd0d73300d20912bcfd71f2f3b0dcc9a1579b871255aab33c7b52ccd5e6662e825f19e15cceb99824aaebb502c04d800d039e58fcb99c2452a931884a1e4e5186f65802726d5491c9a39429bbc57d26ed18e6a008b3f01223502261c639098544aea388033001a026a841d7332106031c067912aae3f0b4cb8f888f18e25d4c1bd8c5d038e2cacbae885b2f2f089c66b5401811e5002114c0a704515e5638986550ea556ee3b395baaf27138c2af5791835a0c02bc7c8372f1b20840a1571387365c4abc5c2bd0bf60b02430c38f01661ad42ca84a5086a2182bc4c7d919595e1ebc192f4af0b024c06f84a519ad5846057961125e95e0e41d833aaf030afc2fb8ae4a5c7) (ReplayFast.packedGroup 6 0x42c406b90ba85570de415558298fba333ac13c1072f153ee62de8fb8b04b1a2434783e09603024458054ff87ba00242ea427d84fa53fac11c5670ad22cc2c10c5c10b9e1a92aa3c5f72a8d27d62dc89f485774db415d580f856a603ac0fc5670ad215945ca42bb8a0e0aec282564dac9a1a92b2ac3792ca9607640c92feb0374a8c959840921a160662fa83d8ac6317d4b1842c5868e0cf4162581780c254baaa6c83302c92c26049808f16110abe157954cb02b17e43a954dd86f200fc02194dcb0270d3c1a082c4b023018c032973cb017024459b57fdaffa602ac07d36d056e142ac06c0cd01a24342c05cc6704aa3142928c21b042e4942935c22124d560262e285b90ea5601e89681e32461601625b8cb4b007159c2b285631d19600692a90b5027a4702bffd203216a04dc8e057fd84ba09646255621a31a42f40639134a2630034b1047358e6a44c2bfdc5d10b7e1d626e8c57f1ba15fe62bf93a90f915fde08a978f1f515f7639392d685eb17cc220869c85c30d6c170824484630bd41185319a74604540a24deb8bd64c623aac5fb0ea93386bee8ce11bd55f7639297dca80b50148c657f5afde5dc2bf5c2f72fd54be602d92f8afe700cc9f74879800a21e2bf8c005000602f2bf7c015001e02eaae3d2f12b8e157abf6c6970e7e1f1abf5c0ef2fd31c6c143575d8b2a02ccbae57e78afe4ca2587c369161d56ce11d830a961f15bcad948d78296053458741e58be61d6a0aec14b11ae07940ae416182260582bf2c0912e9a3d4a638c38b18e14bd61c792f4afc709d439092d6974703e45d157e1a6a6125abefc59f28515f763918ddeafb708c418157d9ab4e58343e3413f87161664089813f02c95f5e3bb812cafab0ddcb0fc3932c3d5f4e13b92d6afa30ddc69e57c186be0a7a486c90d2e915eee3af87a6af5313842af57998ede138429457978ede1dccafe579189c603d41a9855ea793188c9e4578d8966038abc4c0fd2c515c46b878765106e21ccb885775838e0d9c401571184ee0c3cb88575d8d6a125aba4c36b0f815d1e2e2942eabd31d9408995e8901b20340f4572390ce0a7ab79c30f053d5b963bb87aa844720d441c880310ba09d4bba8222ad134ee43ad5683ade655aab36c37d2cd9591e00b80112c8d594e1be835aac3b17dc34e52d786d24b5cb9c53a7a892545a9bdc017002202ea990c33904ea5e441114f57802a003c05f42db861e0b6a759c7272c5133863938eb299af4c849bc4c9b86d203e4b449378965704dc85844eb80760412150c3692e724c84b0e40eb8e3a138c143407380e6326c0be8f57195a335cb418f57195a1ecc1ce80eb06fa07240a7835b04ea0b4c6438b2b06d2052c2ca937b0d36332cb298573012210d42528827105a20ac46688ad10d2548c2288667274e0824670819501fe13ac150537b84ce4dea7abc2d3190e2cac1b480eb039209947ab8cf30d36594c132831901f25b9234dc37d0d363a9c97d56e58f660e741be81c9029e0d6c13a8369105a20ac4568869053e0a6c390819525f608241038ccb0cce02342b997baad0b1a4475387c69eaf03ac13287b3073a0df40e4814f06b609d41698c8716560da40a583af1eae34f407c830d1996594c6708cd70ae6024421a84a5104e20b44158595119a22b4434845109d60a7a64dc17d2d0a33d403996e501d62cac2ba82d3190e0da407c9379105a20ac456886906ea09941ce81c90faa0ebc678830d0642326c66b827705360a7c0ca87bb0412081c349808d2a46332ab90c28306051396272871e918f1ebc46387b09d1f3a3c0488ba8ad2f4dc43195415802a001c04e5331802a02727adc25b1eb541c6b4b85069c33096ca0a4c718b225ea210fc21f0fa101ce039817c974703f45d1483f86fa3d5a40dc2a1032a0822151d7490cf101ce039818284f31ddc3d7411b841a07343634073a0e233d4039811b193508961cb8329075d046e1698c8704ee31c41c78b2b06d2052c1cb80eb06ea3d5c665965301f20c3c0488827105a20ac43b881710d20a7c39087c90f8e150c3488cf11c3212e4112821d01bd01ce8388cf5072e03ac1ba815f05924cc4b0f972105a6321c59580f9061a0da4075837503ae3d5c66596530ae620ac4108869117e5d1c34896190f8e15fc3908ce1053e0a8c27b962904f2050c0a3889d00e620fc40d811aae4303ac1ba839726620ebab0fc321075d4cc6638907119ea03ac1358cf104a20b4c6438b2b06d20dd47ab8ccb2ca6024425c961e9a7b15fc69e507198e203ac1ba907119364cc41698c8704ee2cac2ba838f06d2052c07580f926f20c3c413882d105621dc4568869038a0a7c14d87bb032a1f54104820719e21a4c04697bb19954cc6b9180eaa0e341c499880ea892f10d42528496a5af03fc96b4c5d89fa0422075c0eb18b9584634787c4a6f71f8c6784d55895e124226ec3b9077a35549bd42d789ba1e1a145c5812c2103ae0c18b2b02fa03ac14582d32eba0b5c643837726860db404796eb2f8620ac434882d115a0c34665857301f25c84bdd57638ae6548ab90c66703be1f1c39082a285af03ac1bb975d2dd6028414582d3190e0ddc134808f06da0b4cbe182d7066e5c8216bc37726860c34134808f06da0b4c415886905ae0ce407c9762aedf199cb0c5763853e43f439081092c4b15fc3e442d7905a))) (q (ReplayFast.packedGroup 6 0xf742fc912522b2527c59cc79711dd123626480a109961274364848d0bbe3ca430480510c6a43cc47481df10822ce2794c5df224e448c0ef86072a6e2ce2246c4c909961b24246912721e6447c028936d0bba4502246c6c90bb23ca489190eb00a301442464f29a1de17643648053224a123610b80488913132ca6184c901423c848a286f30d9243c49cd95252236447430380a1093a177c31a88e911ce224c42093c31672077c79490f300a6537c1f48489091a56c401883cb2ad247d2ad8c05f290e450259ccd2d167234bc0cb8199113a10d42b98369005a56c4228511ba736451c88d81df18a5549602f91430802549489f552f83be44729cdc05f2a5d451637d906d225f132c03e50f180be0904a584f218992028437d912d21e2132405086f70de6132c24e86a90d923c848a2939b01420334303804f22aa44942ec94370092239c12a93c31a5e44bc472539b89921bdc0509152a28b10248a94f218992028437b84cb228a450c30f94c107e60034001939b22a6103c2cd913f1e463c841ed83dd09f617e4c3a5145a1e2132405086f70de6132c36480cd228a451cac790f2a28b01c48a2958f308945160669123228a43ac02685d90092084c12a8259018205e468e50f189920284265934b2286132437d80a1225a132c26486fb0de61bdc05086c921e21024303804f00e2127435480cd311e176431a88e72786537c799912f04ba0954c2284cb048203040bc8d76b11f4fcc879512f8b1e34b459c84350ae6125c0a588b3103222ac43e889b08a2135ca7050f1a25e4fcc06690f0b11b13240509074b1170c8c9a158898bba1004a0758878c1218daa09c2b5282501263048048ac0316641c793ad0d6a20ecbbf555d81f63dd4b2e554f8d261c2a9eec37b0af65802957c113275e0c3cbc74e95856e3a52942c777025548a60fd901e9e8707ecb3d48e58c264f7233dc44d005623d447245ad8c8e01f425dcf430bde17ac32185bb0c2e12ec94e86cd0d7a4a7a25dc6170f4616ec32386430bd63d0cc4392850b5a12ec37190d108064a8ca4785b5827648722d6d0d908064aaca47813b244d12ee30b87a30b76190c2f58f43310e4a1425d85f10bae1e7c3c485b511fe4374855829500621b940cd85ad216916d630b87a30b76191c32185eb1e86621c94284bb0be2175c3cf87890806009c9149239255e622437282952aba497c2d6c843108a23cc47c85ad0e560f0c2da954f0cf548a6a4786bd0d9a04ec9145285a50a1b3435e9286aa9f075caa75889a5561eec957419d80620672c43c4bb0c8e328cc438f430bd6191c3cf8cc30f8a15ec3fc8cbcb10f1f547a1c6470c8617ac2f784bb1e86621c3ec8cae9e873e746e89657051632fc5968c8919c6317c66680ff012a0f0c8ec8f43227d621e3218cf8b10b100c91b58838b36576ac40c57711721412c3fd853120d61f62be8504b0471ddca3f44bb8bd6190c323879f304612ea744c00f1d11608e03e88ff0faa570e03a8cbea74b0dd4ae148ffa1b21eec86e44bb8f3e17acc3c85ef0c8617c432387a30f1233e466184bb19a201f403a90ab21b242f486e88ff218d4ae62bb95c499eb19c463148ff8ce20a541e1889d11fe16b225dc6470f3e17acc3c8cc30c8633e42f793a519ea12ec95c8ce70afa142c28280f70aaa136c23d8cef011a161c598982330f7055c974c8b50b454ae6c3c8b3119ea158c6618cf909763374269858908ee4ae494a85a3011a13b497488dca74b191c3cf85eb30f2190c67c85ef0ebe15e4a198cdd093a4e946738cdd198605e45e6807d166202c403a856f211243647d380c10dca318c13290b4a74b141426a84db19de05e45e680b1274950ce2bc94330b5161e61bb87c6b0ef158c2c394412c5161d62bb92deb0e72f1ca248164b0e34de4a248fa8b0df1a3c6e8586d86ee5baac35c61907e561a605a95ceaebf02d4baf586780ca4e3abf6c7630a3945f6135917c913715cc44d4ebf8fca3afa695c3631a55595e1be97ecac8b0e24b2b53bf8bda4efa272c3692c890a1614284e4b0cb0d54011866706860832425c05910953e3ebd78f8ea7ef0e2c9fb53e780d64f9a6b8c38b1ae149ae3bb8528a4a3431c20590d6a48b0afca7582bca2ff49148bf91a30432461a922d25124d64912c31c015020d61861b6815ab0bf0cf41824d2b86da34aac1ec6230f0d49762f7983ca1674964859840324b961762fc83e0b0b70e0c7d4585980d2501ab6bc0af2dad615e84180cd01920344839585581b2035c8335853801a000c04d58518c4e1752c27c0d701a20364833584d807e0f72c24d84924c15c56b8a9845b08a422406990eeac6311bcb18584ba69214a20e9c1d30cc96036c06984901b24222a6ed4dd07b56126c06919ab08f60dcc1cd0c73072435ac22c0c9019a41d29dac04d276903b60768106b0770634c1d4085810a0d6ac21c72d281534ae1b88d2a84fb137c13e5841881e4a5296ac56925a960fe4d48259133d60f601f83deb06f60dc94d8403255160ee0c88208b073100486658378812103c9484b498bee1a9259bcb49166e09645994b4984ba09545a4539da6da0f649ce85f9058514c62f985310d4960d62f685f1057d60ce06b9074b06317bc1ef582f8eca1db47255247a4224a2c16a9246b05b15a42b285631715537602294dcb0571d945b7506fa0de) (q (ReplayFast.packedGroup 6 0xf8c7a486c920ee015c823878d085d015e7a486c90c1e0fa41519047201e1774a078f9300ae227c47694d2a81f403c7a486c907d2411c83b82a30aa20f8c3af85570a52183ca6d8cbb11ce1db4361944319220bb47e05397a09653ec9cb50779e921b2430783e907c60a8c807904720ee177431888e72786015c7c9940f208e41dc3af87af1981503ea99842e995b32b4965c7d7196540ee6518cb309961f5c656478d806e403c2ee860f054615242ab807f0a0a413c3c6863111d2239c44993c32062015c7c2957d1f253d261f48f49208d3f1e7e1875f069a0d4c7fc8303059e32727a4c7cf209a1e4430782a30f6e030c35e82130c4240ec4738f491f6e177431886dd0dd63f1c88d8fb09e931e4415192cb281e17742ec8f48a0771b0c82d8fc09e870104ab149b387d2411a23dc7910f16415a1f4d03b1e8617c41f182a30f6e1ed42a8834d0a920d4c2ab818d08f626cc3af852928361d4c282900f209e0fa47c295651fea1e3c67689c90eda175464f861b06050fa6307804f09da40d444893c307d21d8c672541b8be21edc3da818d0c9219042ea800b11c23f7ca0d8323068a0d34a8d49b388f640ec2f887b70f6a06344d986490c8253442ea551b875e506aa68c345069a41443d183af1fbe506e4e28261135126ce2ab85f108f60f8c3db83570f6a0d142a8834d031a414430b877f0efa4f442ea864d2ca21bdc1788247075e60fc7ef447b8be21c0c23d93c50c9a185c82687cf20a11d4e3da87b32af65d5c3a9447b88f61c0c88d903b0be21edc3da87b3031a19042ea89c51366506ca6887d5155d53463d9866d1399524e22680c72032546c7a8541b8f6e506a9cbc44d1f8926ce35589b2a07740ec9cb870308f6133a9cbc5f128720a8c1ab834d29264e5c12394a7997e1ab463454938be20a8c3db87b50f660634a45c9ab198617543e9863d198140ee2f8943920993d0e774842700f9242632085d485470ff4151890920764db4878447ba1e6156c2a4911b1e8611ea81dc3fd12120a8c81d957721e143ce2ad854908ea5aa4239503b92120a8c878948b20765594abd890905460ff47ff8617292611a487987ab0ca5524ea539024a91740ec2f883fd2916194c328861521e65aa4b3d81fb292655b438554a79dd2101c81b549392120a8c87850f38ab61524879901f08ea1bf423d548b92120a8c88c952b21e144662a485571f9143ce1ab855b068a152434984790e06083281dd03b12120a8c8799026a077242477482a3081240927f8c62d26d93efe10d8d9485470ff4151948a9eb30864639462d8ab61524b58922908f10a8ea43949307fa104431682a3201e1e442a883bb031a15243db855b06b217f49e490508f2b1e243ca878d1fe2408480d42a387c60634807901f0bfa3ffc9b681d7272a180430f843f054641347ff8601294e01349b6843f203e075c47488e711e21b0c7ac86570d9619e27acc3e31f7e40ecb588f589f7f5adc82542a39f7e3f2c32b86cb054644627a4d01522363f4a316d49307760f8c1fe87b70ab60d642a88549031a175c2ec862d272a4f247df900f069a0d4ca9595771e920adc3a483031fea41441678c9ea93f23a43195493a90e103c1fe948bb02e3ba2a43d047228306342f89140a3eb1edc30f91f528c71bec35e545f9e6a518c7b4541b8d7a4172a00c02729e94e563db87b507766142102c7b70f665eac34e8205087e3b2c01596baa6d71ed4984c6250ef948ee3da9760a063100481a50218f6a1ecc91d4f599fb6527c306903f2042563c7ac4f498bb2176c82f90412d6e40c23aac83102ad0f2e2ee87b50f660adc2fd875b0eaa13a43c483cb263a621a304cf4911ce4f0c2fe83b90c120134a5282c91e82084c3db855b06b215442a4818d122a3e2ca0d81171fda3ccc9e48fd6a4770adc3aa51f58f6e0d5c1a6861f2b1e0914363515da7164daa8acca8b228f1f545485145a9a223928a0c7b70f6a0eeca00513b887e1e1601e81fb0f09446e380911aa24f1edc2ad83590aa2152480e900722470eec9e4484b8812212c06380631eb9448609e8f84a23f11341e44fbf9f7e3edc7dd96b71f8d446e3db87b303fa5eaa88cc5d90d9618ca879d04708123ba2878cee9204a100c80750038f3a1e4480150eb8f6e187c36350778f2a3fd27ffc7b70f6a06341dc85fd0ba93c863db8f211f663fc4304949b29b63ffc36490129e430eec3db855b0f6a0d642a88549031a3c849e485d50c02187c83b9019203a1e549ca50778bba526c31b879520c53ca682e949b20293c862fb85fb1e4218247e38fcd0dc2522a790d49329fa417a59cc6070c123eea477c5dd0bb6406a44ed577098a5602362c61326121b1444e44c3aece111c261448989921bdc0508f21091244bc83b448d80b20122244cf21311a132405086f309961b24a618489091a016ca4388ef1e52451c89391410c0e177431a8b3911cd3ca62ec80a111de4494304863511ce450c59cc05b28be001403c48ef80b6521c794484d83be0662246c4890996530c26480a11e42451437b86f30d9212348778f2900720f742fc884d0bae45748a391270f2e181c477949e909b530c794803907ba17e49b685d9109a446491d949f16724482794d143080244fa426c5d92986077c87591230c12527c4268841113a3ca489d50eb8c0e100489f8f298072) (ReplayFast.packedGroup 6 0xf2c4b4906082930a8c7f486030291068e1dd87b70ab60d642a88549031a068c7f48fe50bee4f243e78fec8347413447488930bba0a8c36b81a3197e107482585f700ae081421f80270791068e1dd87b5031a068c31195fd2095068e36b88eb10c6075c1ab834d0f66068c12387cf1f9e086463b87d904c5068e1dd83570f6a0d142a8834d0aae0634766862728fe01b49ca95fd03464ce41068f8f024214b23b0c7b70f662d22334c7b70f661bc434e460f8f6e0d5c1a686bd0186188412246078f1211ec3c990211ff10f163c48fc30f2e1e747e690211f6506ce53e8aaf0c921f4c55440578f6e1eccb0e40539d02396454a863f0ba901063db87b30bee07f4352402f80ae43cc151802f20160f147be957b0366404430388ef00823c54b5490150dbe18d447393c300a650947a8405380a6120ca6f4041805e0f147be957b2036010402b900b21e61ecc3078fd32d4e405422589b28c1f00bc02b80d7201506ce017805721e60a8c3db87b3031a17c40d99015136e1a721e2c057005e402c87987b70f660f1480a96a90bee1a9478a81fd01ae3f4a1e2c0f700ae00bc80590f305461edc3da87b3031a199c0d990110c0e176436f863511ce183c4d58cc3196a32fc33a844b18a63c540fd87090cd23d249ea901d078a3eda334c2a30a921ecc2ab85fb03421434476901a8c1f06cc02b83e308510f169e186c328861db447241b3805e015c87982a30f6e1ed43d9818d0be20f144db81b3203a185c2ea89cd135e19b44e243c5a0161edc3da89ab0baa185480c8481196d06ce2f88057005e402c15187b70f6a06344db83c503661b3c80c86152e5a17521e2c18d054600bc2f889b70f1246143b28763228a3eda0d9c1b3138a242467b41b38c9218fc4e485d4805f015c87983b305461edc3da87b3031a0f1401781b30bc21dac2f8860f088e32d466889af135a0f242ea88910c02190430a86170c7e333c66686cf0cd2418c3b087fc8ed706cc1e2802f01ee015c87982a30a921ecc2ab876b0bf6143479d86071dde41042768ce7198e19b4a704eefa9ea4c747774f3ba072415c22384ed198d1dae0d985e1078a00bc02b90f307660a8c3db87b50f6606347cb8f3b2072111c66889af135a0f2466686690baa224436786010d8641543fe93d50c3a3f0c82c876b28853cee7cb81b300ae43cc79d84470dbe333279dc607036617841e2802f00ae43cc1d982a30f6e1ed43d9818d1fb653ec79d8f1d0d96113428c903f19a226bc4d68891112619a42ea88e90ffa1874c44876120853f6e7cb81b300ae0f8c1518fdb0dc210a465f4ffb875e32b27cbc6c90366199c1e2802f00ae43cc1f182a30e1e53ec79d9039088e10a465a4f3b8bc2181c31a88e9112653d428c8f1c8367015c0d99036936f1edc3da87b32916192431f85d5139a1f4c4e441b380ae43cc151818d136e17ec0d987891e761edc3da87b32096411c34e863d0c92596a79dc55b0aa215242ab93df1d8f412cb548fc4936f0f1407b975700ae0f8c15189b70c5610a465c84ed209d26de1e280f72eae015c87982a31e763b1c2768cb9136e412c3db87b50f660634b5485f71e4e175431f869c9e77112466380fb16450f162a485571f0a55ec28283c49ddf181c36f94da9d8f417cb548f3493671eec66843c5878a183a3a9c1fb0265183e02b90368a3300ac88f43c59f0a010402b90f30f6e0d141a687b30a32111c22483c50be2559482596a92d4e1a747888f0d0de23cc41d784812d1d0f1622484472af60a8c307875319720f1403e89b31e223cd47938ecb0f36013ca1d988893675aa47fd8eef027650d47cb47538082015c1f1842d2296041a307d57b00ae0f8c15187b31e860ad42fb905f11da183c216463789ae5514b14451980ae43cc3d98cd1135e0a8c65a83e30f6e1ed40c684290be2175432087d3199d0fa63249664836717ec3a941b1856e5d5c3ad405787d20a8c02b81b30c6e26cc8078ff50f36414476385db0c0e1c841f187b50aa2155ca7e88e911ce224c36193c3206214647c28ee903623f043d893d083630164a8481b111ca3e4c16485111e7540ee67d87d70faa33cc2658cf6995b505c6564f338f663fec3cb94808c6f18dc4d9489f999e1f4c66846378c6e17748074637836618dc4748893113d1466303802728a604ec79993bd0792135c2c784350ad614627a4d3c30d861edc3da89ab0baa189430e8fb720324f8435a905a913f0a8c1a2834d0f66403c7fa904f0bf655ec7c2802f07921e347ef83af0dd60e8481d8cae8f1b156c2a885490aae446c9cb46378c0e0a8c31a87db0c6d0bbe3da862505de1dfa0d9c05707d20f8c15187b50aa2155c823900f20a2181c83b904f0f1a227c0d98f851e8616e43be93f10efd06ce1f187b50aae15449e88fc100b240d444886c327864f8447285110ffe1e0482682c90d6a06ca44fc78d20ee413c2ab85490a0a403c82385dd05461e2444f8f85206a224c47486310dba1bac825911b1fbd227e82382a30f663d0c2fb904b0dba1eec73b860f085d1e3683b904f201e411c151878d113e3d247c250778f4240827a4c2a30a921ecc2ab957b056a141482788ed998632e43948c7c913f1b24b67478d8d92403c82385dd054615242ab842f00fe1414827860f1f0a40d444988e90f2e18c2307c037056a452c085405787d2))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac3c041b380421274316958100ae48a4a95855b0aa215242ab93870b5208140d9844b1f890816801860720b106ce74b84ad1d05068e333849d00423ffc2fe83b905461edc2ad83590aa215240c6807103461b240d98ff1245218b431f95810862015c9ca93c901aa3c9c7848f39276a3c420d9c49d00423ffc0d991410c3e1c220d9c0211ffe0a8c2a885570366185430b861b0c7e18f429482051cca39843b180d91fd908161ab834d048e31a406c86b51fd106ce24e870e8347068c06c8fde83631b9c3678fe10c2a3fa20d1c071093a00847ff8ff103461b3c0d684310c3e01020d6c6152099068e010849d0c5a560402b8ff103463ffc2fe83b90aa215240c681ad0c8216a401741ad80e21edc2ad83590aa21524218939527923f1c82c41a3893a15442a485a90dbe33c42568cd880af00842fe80450a92155cb4540418dbe1b3c82a402f8f6600bc76287dd1d8100be9cf87e9095500861e5802f2282068c0388021093a10cc9a5402f805e0f2c8a081a300420a8c02080570dbe17640d68fd31f6e01340249381042643ac80c41ad804200bc15181a30796450402080570dbe500444988e9286e3f0202bc0d91fc1010602083cb2282068c010849d21e6033c06a8f610f0a3c9a020c02f0346008424e90f305461edc36f85d900823edca1b804911ce084c36181b108963c54a7d87850b723d449ab86c72031010615181a3005e008436f9401112623a4a1b83cb22820f142d5402fa09606c41e591410776068c010849d21e60a8c3da818d2d5217dc02080570ec257f49ca861f005e11247938f311e1a3c242ee8898805f06341e585f7272a008424e90f3008245040d1802f054640440d691271fa63edc3ca804d26d106c60d1807107964504010849d0866008424e90f3054632d20d1c021093a43cc01782a30f6e1ed40c681a30be245048038ee3036208148158447036640bc029951d0c1d06ce3db87b50c2a175455187b3036508160179141200e17c4010849d21e60a8c3db87b50f660634b5480570cd23c6481784490366175430b87cf206506c601781a3228206c47eb8021093a43cc36486e700ae40aa0d8c1a3005e4504771959303ae401c2f88021093a43cc15187b7031a0104a7d902b1e3217842238519112a23cc0d886c90d9e08120d8c7b70f6a51ac81786150df22a8c2ea41a3805e068c7719027006e06c478c8077005e0bbc815805f167219ea0d8c1b10c2119ee01086df005e4f4c8034611804200bc8039027006e3f5ca9f8fbb0dda1b5a307c4851ea911ee387860e85df00bc8038021093a43cc15196a90082015c78c8fd70d92531c44988e901923d5417793f3293640ba177cb3927a506c6010849d21e61d4a0d6c3bb0f6e1ed40c69015203217dc30f85d4834b156c2a885490aae3b1a0d1cee9029300dca6740218796521c81b8021079605247744021805e40940d29037004217640d1904d0f6e187c36386bd04261b240d682a31f82012602680488347069481b81a3209a1edc30f94628347069481b87b7068a0d343d9904d0c3e1af40d184cb1ff506960d28fdf206e06940d8876b0cf6180c01086cb1dd20bbc449847b0042176401782a3031a3fd431a88e70d861e3480d85fb272a449c3088fb68f1b0a8c01396bb209e17ec3c6447ba06e00840d281b11fea1c8431587b30f361eec3d88cfa85df180c36585d9054654d20d8c76b0cf6180c01086cb0bb20a8c17788e911ce224c3618fdf036206b423d8edf1dee146481a8ecb0ffa3b4a23dc1b1112600842ec82a308f64d5c7db8fcd0a3240d47848f710ffb07eca09447b80421aa444988910362176415187fd11ca11ec7a048e59f6e3d1428c806728b23c22448c5d905460d5c1a68213049e3d047db8519004e3c2489d96ba8ffb17647e687fd04263d020d8c7b50f6617ecabd81b08ffb406c7b4851900ce516479a447b8f661eec35a8cdc85df00842ec82a30c621e248108021054611ec3cb9065286e0bbc7e6447b8f124084315847a8ed719ec010802f200e3f5c77180270c061b2c2ec82a329b623a444985192d763c6421f81fb014119ee0178149204901ee01b86a905460d5c2a8834d273652d403d8fbb1eaa093c02e82211b0205dc0588be2834b40dc1e58149034a403a0d6c5510aae4c9a0d2d037079600840d68ee90546176433d83bb04a2199c1a98557031a009ca4d88e911265aec21f81a5007a3a54066876b1ed2019c040942528be4c7a3b5c2a3004e5aec21f90351f0a50947ae41a585460d5c1a2820d207a3cd481a8f01056a06920d6c7b3206e008436582510c56199c1a2834d035a33e43ec83af195d06b612881ac879700bc8124021805e008481596a91e32446c7eb83cb1dc600dc06486d791fa3d521e5d6a91e32446c0698fd6840b59648174021a282008482996a922363c9c7f080d302923bb2010c3bb0f6e1ed40c680210c3e17542fb904a83474d2c8fa40218042446c8254149883a605a010c20503460f2c7f28149263a00821e5c3cb20ba5aa4aa38f3101a63bca1e5c2a3293623a4449904b00430a8cb04876100425af2102c02f05460d5c1a6818d202a40647e985f7272a449c7db82470f2a08649b48c69009a107476f41a387760a8c3db855b06b215442a4818d03460524794949b2d5217dc7989395279200ac7e58f2120c6) (ReplayFast.packedGroup 6 0x1b560138753228e009c3b086d50f0b0eec009800b077216aa3a9c0270ec21b541dd83b915161d4c215476b8162467236ac5cd0b7e1b543c2869c8dab17342e386bd0026002c3b5862b029e4c6c8248785099e4fb4213878d1546263c4aa80910daa3bea3c6c00b27da004c98d86cd1e5e3d940638ef08ed71dac3c2c4c522b11dae26784270ed62adc3ea8ac08ed717342e386bd0ed62bdc3c287d914e11e165518013001600640bc80bd131e02744aa80b101223bf23b5c01300160ee400c86ab1de6417437287d51fd22abca49809d1e611d861dc83bb0e1210bc3a9c013001601da384c02713551bb62cd85288c1f053c30746e78eb61ec236ac0b1156d0f161e2925e8d87166c2954679872a4f2a33bc57b0cd3166c2d4460f8b3a157a0b8c013003205c22f1c5132221009e01383fd0c1d1786200925a834b07748aa402787fa171c2df83bb077219a433c85e1306e193ca1c89e50d921c0c33b86d50d8600944df802708064a7494f85e303be06940cc884310c61f9413140278e060eec00580192556077c4cd820b004e027236ac67907720eec2f0983707fa16fc2e3864f0e0619dc4f294390ca2597c33490f10026002c0d581a92a5a3e741bc86e70806493436a92ac8dcf0ee4924929f0dab08644e689bf133e1fc4c4589a88d8717841dd83b9310a48e233bc5e107760ee492d840324bd195e4e687d7137d17862f083fd0b8e16fc37345e18dda1ee436186c90cf216fc00583b9218e1b5437e87030dee3e7486c90b521b606ac2f08657215600c40ef867711ee201c42646ed8cd21b5c3768ae915da1b0c33c86d50dfa1bdc47f90db0f3e1f3c86f46ed8cd21b5c3e98aec8dcf194436a46df8fae2bf236bc7d713991b561dd83b930711b3e2e685c70b7e17443658ae30faa2bb2365c7e10fae2bda361c66907fa134c33c46b7959a1f84563466987720eec87886690c5619e233dcab70fc6298a315c3bd077e18aa33cc3bb077219e486390cd07fe434233cc3bb077219e4203840d252119e61dd83b9252a100c951466987760ee4b2f8ee68c5b15e4b1e462b8b4e16942af4611881e5cfa307c013001601e2306c2672a7518260c1860786e6622a2fec0b11371176e1dd801300160ee426585ab80ee10aa28cc0912b6d12ae07b8bc6891f20ac45f84f0891b2aa42508aba804f0eec1dc86c903ae10fc01385e3091a51ac94f92ad08061b52246c02503ae5a6447b402787760ee492192372472195c01385e1080623d433c447b939610963ec89a6879700ccb4343c5a4de144c90142e785ce52da1acc6590cba092a151c5b90b861a820d8c0fd01f22c9a0d6cc8301f62c6a0d2c213043608648cb98672491068e32897372789052601c88e280f7141caf28508805f15ecba94021805e008481b40579d6e1f64721404f8ee614a2020c7d719f50086010952b009e0adcabd82a31fea01ec3a4814900ae131423384c920960104823879d0dba39d20a4c04f004254ac03d8749056e3fd47ff82a30292015e027957b004254ac15b8ff500ae4db20a4c7b3079a05243c9879d20a2185c82341499ce21f5c73c407b804254ac02782b71fea55ecabb80578846448477440538f2e014a027c021203e013c2fe8f430a92155c284889d2b0211a42338357068a55cc10640538dba525a027c021009e55dc21090470042013cabb84211fea05243d887b32075013e7fa802100a610542108423068a54ac1a982c102023ffc02b804f2452411c0a4807b1dd105263cd904e80f7189409d904f204a3f047918f930bb6212a027c02100a61084823802100a6108c7ff80570c4a187420a8601054601ec02794fd209d013e47386c3009e3eec817892b1fad013e47393c30d860084151804f1fd23ec42478608809f239c02786c3209a18347e0407b9dee3b8c76c8ef31dae1e6c02c936880af008402984212a561ecc9c39047200640ea029c02105465acc029904700ae0a8c827879b0f62330202bd04720021ec4799405380420d1480f96b306ae17f4481820d1ffe0a8c3818ff506a60d3430b861b060606b464894a70626099465140518fae33e2017c021005e412c0d296b101ae3f7a020d1190ca500be24e80211ffe17f40c68667034600bc0d880411dda1b7c02980511dc5014e76c8357069a4e5430f8ed70e123bcc1238f5880a3008480f866706ae0d14017820d05460ee42fe8fff034606c40208eed0dbe176402880810c020f8c02b8ed700a6123430e82131df22364a278ed480af068c02080211ffe17f41dc87b70f6a4f543128ef30f9e3be2028ced91dda12743db83570f6a0d3476780511dae189c9ea8ee30e123bcc12580571f7d01060208667005e06c424e951d08f501167a28f3f05aa3daa020c667005e06c424e80410e120114a8e805719b101160a4902f005e06c424e86670e12010466c802100f6106402284850dad01eec0b807a8363008401781a31ffe1804151862b2282185430d81b100a60bbe212807c80af120c2408f6680a73b8c76c8ef31dae195c24082190d6e4f82017c1a3093a00847ff85fd05461edc3da818d1fe248a4316802f084a450430a8ee31d963bcc22586cf0902014a017c49d0aa215242d480212a561274316958100ae00bc0d9c7490f6100be010849d0c5a06cc371802e8367127401086671ffe06cc30e8704840b)) (q (ReplayFast.packedGroup 6 0x23ae005944c91cb002ca5748d38016590a3b0c00b2c7119fe005867e8e13002cb1b46df80164f9236bc00b27a91b3e00593a8821f002c08745d58016175200fc00b003d120e36791a309064ab2367c481090a4662365c31f27091ade01d940a8d3f00e41ed4657a9ae0c140dd42058aa2155c91d82048b7f00842df8fa31e1a078c7f2462d8c365c5a2e8cd0101622f3a2e6c2991e0116fe01085cd0b7e3eb22e6c1df03ba3cb22e3c02106ae0d141039461091916fe0f08f048acf159c35a86ab1b39159e6c986ad1d45055e07d815689bb0d3c1a082bc8977194c30b84bb0c9d112e2258319062e32c2225cc7b0636322a0d6c1b10359111e00583e70da10efe003941c804f1f743f28e328027004c0139149088e44fa013c44b089a4a52009d2b522aa112494e400b804e060c1df800b0026009c4df86cb11ca5f4441f88eb0d6e11d640c88dd0b16168a1dfc00b004e0efc4df43bb87260eea1f4c31d27090ef61ca82652625002e1de8027137e004c13583750b7e002c1f4832303561b5c348986d27e90fa6009826b06ea009caf143bd804e26fc4f2801304d6009c005869130da61e4498837527ea0adcaf14013924a009c4df8013093a13741de986d11d60fa42d188dd103258b4b308903013e242444789ee87d3162c4df43bd804e26fc4728027137e0fa42b48013093a0ef43f089ab146d0fa63f08954877b13747ce869f1ca10a5607c829487770c74aab43b987223ea200cc14d07225e1a009c027137e0ee41f483bb0b9a171c23b83bd08ea16042b380130016006437f8f0a8b9b17342b34019803259ac4f245cd8776004c1dc94710855159e2b3862c8b8f0ef41dc84750d3e11da2b3c027137e0fa4c3686d687d31c241dc83bb08520fa401386cf0ace0fa42e385cd0b7e1a8400c98790f3e4adc3e792ba8b8f16fc2e3864c87d3009c1f489bf0fba27222b3c02711de26fa26ec0270cad12361ab89c4849b0d141ab81d58042081a0b8c0b50b2e5f849d640198032009c4df401d89ae03ec12688cc8033552c2d0817d0fae1f74246858b0ec21374b96800b0032053c1cb809d0ace1ecc0ea899b140205c4978857f2de200744ad92cd13aa2b4a00ec14f0f66266c1bb84dd11d60e5c246858b2e5a00742e897d531160a1c2d1835b11ba234c0e289a510320e2c484892506d209dc0a5833a82e30064005809d0a8605c4b0c86670dbe0fa453146df9552256c4fd942d1575075626e801900160274b96826b0d224c8cb0c854303a9159e47585a10dbe25844818567147e09ac1ba83232bc5075624687612e5a1ecc978857f03aa1bc44b441d586ee1ecc3b084dd0b425cb4005987903aa09ac9fa95e30e1e0adc3d2893083ab1d842d0972d0b9a00640ea835b1336578c38782a90f4a5fea4cdc48d0ec25cb4009800b0df229c403b899a891b1d8426e972d0fba29f41f4848c94fb12dc25e8a7c94e35cb41dd801300160ee437c8f0a8f370dcc3cd4a638016004c03c97149447024404f4a018b9a171c3634761ae5a1bdc3b045678ace2abc4b08a01141b162c4e6d2e925fd1376b9687d709ba27324d5c58b120525a600983bb00160ee403b8969085a26aa4f2c7dd0dbd1a7e2e685bf0d3e1a824efc5890b45275607d9102938b008410449b781ee02340ab46b7937e1adc3f08aa312aa03ec44d49b380420d5c1a28265041126be1bb83ae8cf3099433c469f8b021a7a4d6c13d235926a62b48902933f0dcc479499b92d226aa1dfc4c1077d263e13d978a92d30eec1dc8969252e10044bdc409218925a61dd83b9251e18449524943acba03ecad1493db03a2372498c37d11321a44bf397fa92570df499448b58b4622d4b2e49099446275497f89308acf159c2b28aae9207168c45a84e4906720cc2d148f79fde587a286c57d0a1923d61c6987091e70c8c1d748ef896e12b454a48ed81f2050a475c5690aca250a473d2db2dad23964e487f3138923662b78eb2913b0414286489986fa1a443e3489586fa574a26ec83f09b9224eb9c95e109e52246c2d81152f1d094e129884d838e02d4b5a484b8946580a421c6912c310a5687f90fd21f20a540ef87c0900f1a44a2b47fd822646a23cdc31d2a051dae1b9876a8f2b160472847858afe141a3b5c27b063a0b0236ac27b063a18ae1c983008bb7192438745ab892e22c441343bf895a2ada04fc0fb30f5009e01385db0b55009e31585ab0ec2009c00583bd077e006436a87030b4a1bf4264878514fa157c3d9834506ae0084548820913be027c33a80931e591b56013862b003a004c00c85a90b36167454380bd12f62a04058812d0cf704548b8462b804e2a0401385a70af229f449e800b00320274048860f894a45222d5c5ab0daa183c3b0862d084e19ec315460f8af61ecc1de83bf0c1d18ae2d5862d098a2a8c55b86d50f66004c0058019017a263c058862b27da3bec04889548cf71b542d5862d098a15ec2e685c70b7e004c1de83bf0d7a1dac3ca855306864c6c3c293290d423b9c33d9373018e3cba33dc6ab0d5a2834132867a8f2b1ecc315476b8f66002c9f6862a8c5b1d842e385bf0c9d16ae3b5862d0ec2171c1dd801300160ee42d595ac8f0b004c00593ed0da11dae2e685c70daa1af42bd80270b5216740b8878515162a0453e897b0d56128c3b5478da02e05ea3a9c2652645) (q (ReplayFast.packedGroup 6 0x24da315c18f032618aa49bc5c9031e174c3c387fd061e491a3feca570faa2942245c01b00220a84096801712da28b408a80bd144a02c48b842a18aee166c26d848b0b520a84283448b8b36004400d95db250a27ba150c5c900224dba0edc1db134d0a5e3b682da843b1c8414f41db82e6076a10ac5770b51076e3ec89ca82e72684004801b020a05cc0af81db042a087407c87b30322064c10f82971dfe05ec1bb835b07260e940b78a46852f023c04889eb107e2a5a10ec36902be1ecc0c8819301fe59744138f8302f64b6c1bb835b07260e941ca816f25ea28120edc57b0e8214240ed88b8842b05cc0af801b001204144d0821d128e03f410a429386b60e9c103421dafa205ea10ac7b30322064c7c1817b06ee0d6c1c983a502de24ca0b9c01b001204144d0857b02e6247c2ce85a902f2076c10f8937128e03f4882821d2bce08544938093127d08763f1895083b70a5c10e41738036002408289a1043e05cc0ed896302f20a4c0488c908527268400d8009020a122a0edc173031a087c41f829303b615ec3d9819103260a840bd830f06ee584c4b842a1801200442ce81790b52131403c831701f2296403a90688527023c18b896502f227620b9c21f06d215ec004829302e603e487f808f01221ff441f896505421674442c4c50b511ff64be89e102f2579c52e87e3153d0a4e14987fd043b15ec2e080090e82142410e850b0a9a0f7443dc4cb0b511ff6149821f06d21ecc0c88193031a1ff4047809112fa278454b814f06fa5ce41ad8207103205e41bf8251110e0e8c52e47fd843e122e07c91048527087c1b4857b0012004441f8215052616742d48179098a01e414b82a101f2122c834807525fa2962245c0f9290a43f2150c08f13ba27ac03a8942852f37443a084670a150a4e4b2898b01f2023c12f942321f9087e0048017013620fc398421d8b9e170469e8dd106fa1a8210ac57b1fb2132434795f283bb044459f41db9dfe0a4c781417f805e05ea0b9c57b1ba21d0428587b10a12122c45c416f9b022684727801b001236040828cf102de05cc49b817f26061ecc4ae87d70faa25344a8817926864dec48f892d015e3d320bfc277031e004400d818d06fe0e5c1ca812b123e24b40a681132e1e46a48fc91f3106a0a5c1d38803042a47fa0b9c16f1c9e006c0048d81020a0e041af82770012063400b87e30fb21f944a8895d129a5bacaf38d3d0af6028c49389470f9203f43908f77236643fc14f81db10f505be07c801b001236040828e4f032233c40c98f7906b60dfc0c791b7031a46cc1b4814b04ee17242e9817303ba05fc1508bc70fae209c41592db10ee21a4b87829f0e4205bc4c1898930ea1e1c3d5416f831e05bc8db41dd9c9e006c0048d81020a03e40c691b3031e46dc0c88cf103263de41ad817306fe0da40a582771a7a077439087c90ac215ec9bc882725b6244c43788772e1e087c0b7c397073a05bc503821d22c5087e1bf818f236e004400d812b12ea26248d483950b160b5410f896a83bb0da407c8277053e4b5c4328a6525b60e5cb87898282ff004400d8a77072e04ac3fe899482e70dfc1b480f904ee06440c687d90fca1f8c0b9882710ca22149bc81552f820e8c2b0808d0e4209440ee87c9040e27f20b9c7d9073e0dfc1b480f9029609dc96d88772e1e05cc415881910d2221cbe083a30e42085455587c90af605fc1ce8a12955726541ce8a1682e70da407c93792e7205542b0857303b605cc69e9329152e27ac3498ac882e726545758aab15e605cc7ec4e4f861e36044d04cf18012004400d814f1b020414678812b1c9e39844b681131f21398600d8011029e33c40958ff3031e063473082931f120b347cf4e619ede0b347b64e4f803633c40048d81020a24cc50e80f91f0536760898f8c99e30d2c0a7818f0022006c0c98cf09b03002400d8193031a0afc15e8749020d201e13388069a0327dc4e9872513f933c618097d70605324618b8a5c96930cf41804b399332023c49142db84ee0b6a593c5470cc9128e25195d695fb1864a4e4af7a106615cc2a908701a643b2576caed2142483c09e91aa95db2bb484b813b239d2bb609c813721752496125892504890ef6a3f83bc95d3092cbd7896895c70034001809c8ecf0464188876707124b92569c27b2bfd2b362bb83cd266615542834ac78ada21f22d5c5ab1ea52b062c784a907ca126255dc4e3023e14b255bc58d2dad2abe04797772c5d0136b14804d1f512aa62848f630a092a8e2bd859b0b5237443a098752b8a576c02196b8952b5e3c0b24a9186f61f22545d8692759224e2b780ff1125080e08a974e809b22fc41b4025804a0134b4f94a483eb07d4101835a950f1f543f18cb2950332bc53ec7d919f1002e040803b001511de80f954708ed29c61be966d2cae4ca434285d48c6b18749948659021d00b6016863529c223a407e951e94c7019c1fa4a3f8cb2187c2ea4a37a77213e43ad4a0181b64b440ad49fb8c921e9a4f7c59b295527962c6954d0b45002e00592e093ab002ca7f49c9801659524e2c00b2d8526fe00597f88e6b002c39a411d801604724d5c00b2f2d269600591789337002cbd349698016393a4b0c00b28d9256e00596c692ab002c7c7493180163f721f3c00b07cd24960058f2a85bf002c16f4909801657f2477c00b29c9) (ReplayFast.packedGroup 6 0x1f6c53640118012087c0ed85c90b82004400b8179059619344e38963136202f405894048013087c3d98009032200440c9837f069605e41bb9017031a4d0c9bd8701074e01dc764835a86ff087c165834b8522269a165c3ad03190a7650a92f513210a5604797c28523076c3ef89c6851f0e6418541dba7ba01120c6c191031a0ddc103801883b3053c3d9848a831f585c2d44169841e1c041034135a74e539a08cc4d711250436363870481771604b0840a3811e055200dc4ad13bd006600c81db072a267412a89988033076c1cb83930032006c19e8193031a0c8c15f82bd01761d0c051839506fe26644b1899d1396071c0a6859906de044c9d791ff015e0b2a05dc0112689006e2e981db072617243bf80a3072a0e5c1bf818f0022006c09580bb12c616644ce89c70eca044c8fe8217043205a205dc963138e1d9408992088147076c1c989a2803300644ba8045134200660ed839712c6028c0ed8395003204644e740198036076c1c98011072e04ac1ca8017017600644cc80af04aa5cea00cc10d03b60e540088017072e02ec1c98009003606344eb8a57143a071c12a97d106ce02bc00c917702160a3c8b0410d8036076c1c98011072e04ac1ca801701760dfc2e485d30efe04344eb8a55143a09540578319074a460a086c18f015e04d412a810d13a504d68bd918905aa45b208cc393072a2814501814d072e004400d812b0226046441a8b3e82330e4c1ca8a05061e09dc1b3837f10ce200c14e83a523fd0436b8889f68147076c1ca8393072e0dfc051810d13fa28ec4ca8a57052a285a086c7d7023201140ed839507260e5c1bf89f31312293c50982951461028e08c80450e42076c1ca8393072e0dfc19e97d10f92160405189f3149e284c518894d11ae2b1454e8277038e0d9c41795b481471c8408c8009002e076c19e87c90b02028cbe8839507260e5c1bf813500360024086858b03b225b450193b3144107661b381d912fa260c4b8896b123e56d413b81c72eb107661b3814d03b2251c5078a47152e071cb8f41d9829a0d9c0c681d9140a290449981c72b6a025407f8827052243e20ecc14d06ce063413b8295125a2824b9c80ff012a209c87c81d921f904d60ed8395072e274c4b289cf13d6249cbaa973882331c8408c802f026a27dc3ee89f2826b04640ed8393072a0e5c1bf81351472264452a8a15052b053413b9775106a4bd209ac721005e0cf43ee872114621c9cb128ac482331c840ed839507260e5c1bf8d0112a20a54c10811915f228ec4ca8a57142e09dc0a6977510e21f743b3873106962b7a08cc29507260e541cb87d30b7e05342e789510ba617243bf872106fe063c008801b1472285413b9775106a1f5c398834b026a2b6c08c876d2c8a47f410b9208869715f41a6834b09b657142cd8460852b0a543fe87d50fb62be214ac39707260e541bf829508da17343eb87308b9f29543928a1c8b9b173c2e484c90d8e1c2a2dfc9910e4a25b2236caf908da13243ee8730852b0a5444089510e42173c2e485c10ba62754ae285bf1476265452b8a1715be0d9c0a68599038e4fdc35a8abc8b7f174c2e4877f0b7e19d496285cd14aa1db456d429592a215dc14a488192a21c8444084c71139220644084cb052b1cc43eb82949103174c2e4877f08da16fc33a92c50b9a29543b68adb0fae19a439845cd8e4a1d9450e45bf92462882236caf91476265452b8a1706ce05342cc82770eca071c440891b08da1f4214ac7dd15f1076e49b88f3052a26d4004801703b6026c2df866712ba17343e98a388b9b06344ec808f1d76173478249d98fa6255a4aec7b31476257404780f91e0124de14a87b3126e26d614a88f3008a1ecc4e589a18fae26ea4c5c345075d23ce14a87b3139625d414a834511e525d63e989c6926f27f43e989f6852b00240c880110326005c14a837706b6008c36886670f96028a491c72515490a5649b83a913320dcc1ae8009002e248c4e58575013658b459c88311222248c2ba89a10012006c0c68105052924de0c88193126e0d6a4a8c95115f228ec3938ad4913b002400d857d079a11cc2aa889c92a325445148723147125463928729159d24de0048011002e026c36847fd94662bbc3928af28e632b9c518872515d5122e1cb83772605121e8f687cf23d10a861ba80090322063400b826b090e60ea0edc009003604120b9c0b12ddd05be0af817a808b268402285c10ba605cc3ad801b0012041449189cb136a03e439491ea808b006c00481db020a05e40b9848b12c6006c0088179054204b40b780448c5715d41c8987082df0eb41d583a70c5605bc6788933260603e47c240458022005c0bc80bd0e620a842bb87fd2c3e24dc022855312a216a2022c0450aa24c0a49bc37f074a05bc4998a57149615d4c3840458022005c05e801b054204b402247fd8012004403c801706ea026cb8a40458012004403c85c9031e174cb0f893726063f643c387fd022601124a8c55920e23eaa49bc5cf0b92170400480110ba6005c04e89d50da25d5c9814731803600440bc82a1025a173c2e4818f0012174c00b80bd267201dc49b83a507520eb419096470f0e1b1c49f87fd02261cc4262809d0da24c0c022c0451f16033476a473188562bdc1e68730927f132cb3549378022006c0bc812d0c5617242e987872ef6)))) (q (q (ReplayFast.packedGroup 6 0x27ce1db83b3076a27cc5078aad1542165435589410922052c2ba958c941f05e41d883b3076a265c4c68a058ae219b43558595089e500c24849f3957e1f5455a49d983ba14660bc892089eb0ec41da96e70ae614620b3c3b3076a165c9aa816683bb13d42cc83b3076a077424e84c5143a2a4a0eec1dd0af613d42d4859b13b2278454d49d983ba15ec2d4859b02be278455989f10b320e441d983b5016255ac41c88371016202424984af13b22b624f8d86d02f524d6404851689eb07742bd84f5099616a42cd89350162278455949d7941e3ea249ac599137220e441b880b101224d44ec8ab2926b0ecc1da84a5092513d621f859907660ed45028935142e13d249ac0b109eb13d455a48d1a856114227ac59903ba15ec0a683b1076e0ed43f187db14c22ae40178e512fa21c845138ab101fa15ac27a47fd876e0ed42b980912acd077650a81dd093a13142cc89f283bb077450a814d076e0ed42cc87fd022a23445618ac7106a26e40588ab291a307743fe8113022a29342cc8a15029a15dc2d48ab313ae28444a585530aa20edc1da857506e223344139379126628bc54d92eb25fe27c23fec5990722285451085610aea15c42d4854f0ffa23443e987d5128225644a983cd276226ac03094708ffb28542cc8391144215b42b8857507620ecc3fe921712920f344a047fd942a16641c88a210ac216a42a7854d0ae215d446889410fa60f34bd993b112b20f1c3fe48d1942a16641c88a210ada15d44a441dd8b3616a42b08545110228540ee8599029a23443e98ad091a30edc1da88cd104e3f8c468895883bb166c50a814d076e0ed42cc88cd0a82209c41e93af126a1ddc0ee852c926b24d47f18a48944305341db83b50a8220f40b24a15942a2b842cd8a210b5222042bc8ad7155a257c512c0fb0ac20ec41da8091113620b44568451094a2afa510c3b3076a127455f8597143b02c450bc493116e20f44dc4a15822a164c1db83b3076a0e447d48839106e202c404851f0f9e2afc058849a9427164cc2d8a0f906e20244ec4a0994ce2b3452f4a07aad62982502ca05094a12bc5504a05952612e455a48858af22212501c3632d0527f60a683b7076a150441e883102ce032c0ad49f393e627de2ba8571128127ce0a683b7076a15044678831101627cc5498e1f128927ce1d983b50162124a4f5c0fb09e127862c989d913bf232c41e83b893bb165c2c98ab291a30ec41db83b50e4656fc46849d9876e0ecc08a851693af0ed42cb80b507664eb441c880b0d6a126a4eac59f2bb5274e1b993da939f273c05980af1869273e6ca80b117d9009616a8024939707cc15749c791d605da4e0c1c9067e0a04104891b007a007a4dfc0912dae02bc12d88588a03116c2809382937707241338ea6936b0ed41db887c93631a0c15049ab8c92131c21949a7861e0c4c6de49a58af61f324d1cb7b0faa2dfa4d0cce11bd23ac43948ec2933b00ec99881069337119cc0c49998d261d4a430c1c704aa21824cac6910e15264619197d1021126261a3930493071f843ea8e7292fb1aac65b497592ea03e407e8b8492eb2d5c07d8dc292e32a1c540494d8be6196c150400980122532496c0091259002e004800a92db002451f4635801218d24b5c00914e125a600495c692cb00244df473580121cd2498c00922450476004811c921300244d545bf801216fa475c00912d12396004893091bf002448445c180121702469c00911d5213600488e48ec30024469470980121d8233fc0090cfd1b3e00487088bab002446f442580121b3a087c009021d0a8600485d4803f002400f405580aa511214ed3bb0f91011635a884c8033166c99c40098012272c212804500320a8414e495786f61d6223dc59b1fb10116022895704d211ea4abc009053b272c3ea89c0808b0a744b283ad0756255c039804513821f6c4e34957853a00244ab496584e20a7614e826b08f5255e3eb87e115e50a7600489cb134209b41d683ab02f201143e989f7053a5a744ab487b8aee21ea022cd81008911ee004847a92c70e740c9495d89b650a4c11852a92b7008c1ad4951a8fe612a4a6c3771349251e2c087cc85f31c3432c870e85e7067c4e2417585f20bcc1ad408580c65fd405f81750109192e30a864a926f1dc414183049267153c2a693b12df65eca496c57f0e823744344867d0f921e9c19f863d27d61752493c5ad2f09248e2ce817a923f136cb25491b84ce4c02479c4c52ec904c60038003026123be3f38cae91b3474409b90bc91af0e641a78283124922762c897ec8b7f0c7c2df4191895a06420fac02103e9055e2b7815681ff03fc46c42dd829e0b72308c40b0c2122062bb866890e31bc46f548078b3e2aea401c3752e810fa61c983e88ffb00ec3ab419d8bd20672398c59902c50d2e1a4834a891b0d1424645d38d0e54822e7c41d29851736158810882bb0db40ae42e187320b822e4c335264117061cc88ee8b7f0e644cd457db0325372245c3152b7511b618a96ca88c30084b93436f86de52521bfc38f25c50abe01082ae86970d5c4ad42cb8fc2338a148c7e119ed087e25e84c1197d076e766830683b3137c28341938f66594a008c37d100d002600480108323095405992d4801300240ec817c831b16349d9401786d23d4a008c00913761f944d340098522076c0088a730012) (q (ReplayFast.packedGroup 6 0x12cc249402582ce07740128a5b0422297c259802502ce084452f893902ce124c2ca8a608b5f12cc2cc84938ae6124a108c167004a166c1088fd914dd0846012816714c2285445987d50fb6206453c8a75107e276c49c88a31fa2299a012c0250b360774108849d0b5215842bd81790b5e12cc4bc8a8f0b320e441b889fc8b5f12cc49d4211804a05e4108449387620edc1da814b01222342108c493087e21d41d883b7076a08440a5809108a222a445788cd106216647bd89968927405c3338a110ffa084628c8391149100962cd81dd076e0ed40bc802514f625044bf814b0422151426d85a91532166424e856f09250846012817912fe08440898a430222166c296852b0c461ddc3bc8aa70fb61f4c5508aad0e12405a108c02502f225fc0ee8a7b0b3616641c88b3f144220e42b088a70b52127451340258b3615e42d48fd903ba009426d8973042214b4035956126b653042d7845b07ae286c2af904d208e1b4c4e145af8762233a108c4db12e616cc1d88623058e4d6c00780030422403c283900d0a0a04142af87510e2610dc150421189b625cc234845b07aa3f14814855f0f6e24c2012c59b0af216a40ee83b3004a16cc108852100fa4332108c02503ba0ec41d985af25224334108852e8b5f07742cd85790b5200942d984e3093a05e49a58523136a532c9eb90df214642bc84c82d50b5e0eec0d649b5876228e22d9c3b112e616cca6585cf2b52233e95087cf253d16ce77490c71dce55d2012c59b0af216a40ee802512e616cc1fd88ce8b6707742cd8579136a25cc9a58179076214b41f4806b268a16ca4dac3b1021216ca4b9c3b10766409481195752521233e1d8852d0a56188c9ad800f0006041c2d9c9b51f0a47647c19574804b166c2bc85a9093a05e40ee83b107660094948934b0a461484924921925420b542d783bb021226d48ec45af948a233c4b9402589c6166c2bc85a903ba16cc2d783b308d2119cabb93d7136a44148da91e723b6078c9a585230a4246e48d6802523d926d603a893b01f62a0a467c391146121d64fb895f0ae62ab20b3c7df02cd126e2cd9428891f1ccc46942db948212a455f416785b6059c24d859d091e3f64553448f8b3a059c7ec88751536059c4a0848f0fb22a6455688a38aee136c9ee8aa30e822aa243ac1670b3a3f640ee8a7b12820e7c2478a990aee248c549849d10ea0cf469e87d91559126e16d816703ba0edc1d983b5114629ec4bc8a7f1fb20e0c2cc956b0162166c41c8837150a202c404811509361f3c28f48a382ce077403a88cf095228fc4bf84c91145233e0b38a9313023f642cd8a131565228e1d883b314510b6e3f182da90eb163c11442db95e2077454482db09522ad2249c8cf114e289a16dc38502ce2a842bc81dd15122ad42ca8a31131a053c2ce85a912a6285c16d8a53073608a448f8ad884530edc1d983b5144e228c45888c3092608a428b42db870a0edc1d9887515b2045c28b876d05b521d60b38aa10af2136c52387b3262a374216dc14b118a232c4da88750aea0b6c57a93dd146928a686892a329964a524b3c3f307ea16e400183dc89eb0f7495c445380d64d6a0b3c45309ea28cc4b3843f03ba1f7c4978a8d13262ae424f8166925f15dc2d4854d0e823744c40959b0a1113d64b3857729f1114e5198967093a28b4af3888f0fbe0e141d884f512b224a44978dd1062e024c3338fd52c0e114a0b3c38502ce28a4524ca311289291e3ec8af494231664508416792f229fc1c280b1094a059a520c99714622afa51fc383146128ee31182c6945b07743f18a2d151128ce0ee87d9151e28a44af4967887e07741d883b7076a28cc2b58967145212cc03a8a27114a22ac45e845109de13c4049872101fa24a4497857d147301f48634a3383ba2a0c5148948946302c40b34a2f8ebe1452516c953145312cc27a4a2787620ecc03a8412942f285c4a94a2587b260642fc87c4943b55142784a17891e2b2a4b3c48f127524861b1831710524de20eec1dd099624844b3849d098a2a8427a895292431f8c4b341dd83ba28744908a17143a283c4af4a1d942e259c1cf81dd143a265c2bd8922943b16744b7859d142e16a42bc8577155a289456b4923924616a2446c7271125123e1d883b70ade03ec2479700901f223440796050745285e3ec896694132064b6449f384f65c4a4ecd5e12cb9259e4f981dd12ce28244ec8179132d27664ec817903ba285c4c285770b520dc42ba814b076e0ed42c288cd104e24cc70f897e942f07742ba814b076e0ed47f18827119a28462ca89809413259c53c8a61127216541d883b7076a052c2ba88cd1152282452f84a5142128262ba83b7076a052c4668827087e0dc42ba8f7b02b2023407b80fb141128562ca83b3076a1aac6aa4a11812211424b3c9f312ce07744bb8a0f8b3a25be2bd85a892cf07741d8901702f2199c4c0896f2bce61b44b3897f0126129422988af10624bfc490496f82f207744c0898d095e25ba502c8c3117525be0bc81dd131a15ec1d983b50b2a1aac24888b310321f6c4c98e512fa225bc4c29739124127ce0ee849d098a132c4f98a05202e199c0bc897f130216544ec87fd82961ff2502c3b3076a297c5308a6f0b2a1aac24888b3140a15cc49c4a05936a052c49c49f387620ecc1da89f314f2297c5308a0514dd) (ReplayFast.packedGroup 6 0x2ca44bf89490af20dc40bc898d098a16a449c87d51d4617f441a88191fc624cc757498d82f20e542ba89390faa3a8c73683910b3217f4058807509523ed441a82511032267c9bc8de692ff25fc24940e180ea03824bfc1790182030c2b38939128a468a43fc87f12fe124c594887f1c3e209c0bc8985130f4b6c2fe87d31d4926163e98c4292ff1f4c74948cb8fa6367a43fc49312fe2ca42ba887f0c0e232c0bc8dcf18524de441392db0bfa39f2465c97f09262ca443f8e1f104e05e496d88cb0bfa33524c0d70f0bfa3842465ce1f105a22b44658bd72a8230ca465c60717fa387c41688ad012209a42ba8375100607240ee830d181209dc64d8195041230cc333952290ff15d443f8d8d02f230a405789b9106a20649bc8fe3178e232c6e78e8701ee0dd445983230e92576243fce1f104e4b6c0bc887f130107761ba81dc9303387c41388b117d65d74619497f8faa33aa4bcc597016216aa4bbc0f901f637724b9c56d0e525d224b2c60704d20dd434981c913325f34387495f838e09540f4460d8996176a1b7c255038e0dba16cc39d029e1a4c1bc81c904ce0b643069667091a026446996c515d1256603a978c92a703ecc39494f80ea5d6a4a5d2d31ef525263ea87d31d79251605780b11b2525064dc893bab2a037242cc859137124e63ea8c40925310a4311958491a30f344d548cf850223aa16dc26505b5232ea738e1f1a7d232635d9584918b1f7467648bb898212dc74848b384d6267a453c11313c9229634993aa90ff4bd42fe8d928927124c67447fd82263872357cc430eca3022322cc6f04aa316a277cbd704aa2faa249c7d719dd113e1dd985907d1104e46f89c0816b165c05a43b7ae161f0205ac6af016a4eb49a984a2876b162c2508435275a02d435a95ce8767001c27343b1865a0c1a16dc3232f390776135961e82cf17e41ec402582ce0b6c2b483b5076e0094249858b0296233445d844f106207741d9841330da2a9c1d892ff13f2210c44c857f0e4213bc56844938fba0b6a209c02509260b6a1d9c02505b60ecc3ee8afa87671f5c16d433b86ee259214ac6450e1d077616d87e5004a077416d42298e921daa012c3b305b6104c11482950fae1f8457a844f1062059c0a583b5076e0b6c2b4858b10fe139451e837306461d243038a19071e00944ff836d038e0564a44833a804b113c41882db02ce139451e8373004a09acaf1441382ce0b6c2b4814b076e0ed42c588cd1176104a1d9c3b31062113e0b382db0ad2052c1db83b50b1615021d9c2952fa2059c16d83b30fc22b2cc368a9925fe27b4b7e80171455104e07d84128767059cb9c82db0ad2052c1d883b7076a162c3f088cd11520ecc51a8f9d1ca2199c2c08aa1096e113a1d9c29530da059c16d8569076a0edc2c5814b119a22ecb2088dd0762168c277872111320eccb1689e2876712dc16d42958ffa059c16d856902960edc1da858b0fae0ecc4668a79104e229414a8a66914b059c2bf986f112a297c97f89da852b059c16d814b01f60a5243ac2832ce11ff63f282da8b671dcc3b782a08b5f09dc18897dc8b131a5c3e645638b3e1d840bb4519839a072cad243b38fca0eca28ad41f0a5d129e8629195019a4962249c7dd0fc22bc2209c3b1076e158c27843b38fc229ba16dc0251379059e012894f02ce00944a789450b120ec41db83b50fba1f5c3f0895912be254cbe8837730da2524c16894109420b6c277872111321f1c49480a10cce024c78f956685b70094a20894e852b0ec41db83b50ac62872114c7d715ad07763ee8a7482cf1f9449c4025804a059c0ee851913c2252a0eec1dd0ade052c11483b1076e0ed446688bb13d508a601289dd02ce05e40128591130d059e0ee802502ce29a41d883b71272052c2b780fb09e222ec1db83b50b222332108c2650f3507760ee81671272077428c83910452077410889d684530774012894a842300942c8894a83bb084414a80250452077456189e102f22612114c02515ba27840bc899283bb5f440ee8179045215d4547899707220b6a114c14b004a07741d883b707660ed4114898712f2164403a887d130222942548412845300941db83b50b3221f441a83912ad63ea45594211852a00940b381dd14b629d45338a690b2208a41088a5e845300940b38a690b22077452d83b3076a08a44bb8391092629e4c378a6f14c21aac2538491116e20f47d44493872200940b38a690b22052c1db83b50aea21f441a8a06845300940b38a690b22077452d814b076e0ed42ce8fd914de08a453c857510fa229446742298b3a15dc012816714d2077452d8d3d0b520cf4530849d04510a560a58167076e0ecc24985af0b221d8c3fe8a670b66297c2ba851514f2231440c82950fb629ba14ac1672dd6579c447835d13b60a5450f47fd8b5e124c0ee817910ea1f4c3b18591076e0ecc28a88c91196229c41e88b3132e61b43fe8979119f12fc51348b38b220edc1d9876313be145243ac763076e25fc1c881151f791ff61dc898c8b5f124c0128167153629a42d78179130d16be012816714d207745428599072201d42d78ae130da1f6c56c45af82960ec41db83b3076a15d41b8887d13fa22942094493829615cc2d78493029615cc0bc85b3804a059c53485af876e0ecc1da85910ec65282249c02503ba2a142d789868423))) (q (ReplayFast.packedGroup 6 0x299613b80f92de529863eb8e34916b1f5c6df47f98fca4b2a3fbc56911691fc653087f70ff21fc47624a5f8fca297a530ca610fe61fb472b4a619ca61fa472a4a5f8fae1f8472a4a5d8fba1f847294a5b823e0a1a52cc4db078d290e52c8a431825296605880b317c1295e21480390861295634985d30e0e18f41504a538e1a1c2c31e88de94a31d1cbd84a4fa83e02924ffc6230c2e10c22bec3d90bf215f23a8c75113fd293626d852900d650a2525c26104b231ca524c3ed009d291e3ee8eb4948b586c4e34a43815e35e2520d5770415258e0e48962947f17142dc87730eb61e9a51ece3301222df201ec03d27dd28e60a897928b130df439f8588946b10c421585ef07c128ce0e6820c945b02bc0588d909457454486a80c7233d2826ba38a090d8d269e51689a7145637ea4c9c993187928b64d38a2c946336640588bf0945b0c6c18b8dae94570c646d34a29945236f472b87291c8928a6a088dbf0e4636da513c315191d27ce18f89f294431514a9e49a7862a269a34cc27b06151a1e34c86870541287eb6c8a129437130425684b71d01083e46f820e943301f4023497b8dbe064a308d2970c2225ec9474a17870a0e3c6b84a15a70600d42174a138c82191c15049c7873a271a508c4e10a59283e119850e94130a1cb6c4a07ac92174a4ffc3d530f912f625e980493fb4d2cac7931293f3005427195a493ef36244f6d2db0bf927ae1248d7893cb0724133820693c712b425b8e2c93b7237c4d949938e521c8c5ff490380ce007a462c8c503f301bc0fc89490b4205f444c96fd04d61a4441f899306ee0e5c1d787a50e1e1274594858b1206321242cc3692d0507e60fc89849047208c0a341f980de2524be8883f1272168442c899303f21f84757858b013d07e674781f901221f84748477d8b96170c3be42e785ce0edc4698246938721343d749bd8fc233aa4dac7e11d5d26163ee87e11d7922ee8a492610192466a42cc85911763ae24acc8d30e1525260bd806f030625244ac84c9141d25660bd806f030625244ac95e7130925660c1859d129232ac037857b0b5201bcaf3857b093a132c4da89c312b226f24e1c871014201bc1bd93290e0244b24dad5e7099612749ee89db12b321c44ac96e70ae620b440b80e3070a01d44908dc492b326d45ae8b87062e0e14b6f8958937b1f7c749494fa29a1f3c8a844eda29e44f42769102851f06dc14749499386253c4de818300de0e1441f89491aba0d845d5808f13c64f746f389e1862e03e4b7c49df811e5bd24e1c7e3129f39244e18e49137a01bc41f894916f201bc0c1883f1a4a023c9ee8db906ce15ec07c8155105a205c4a78e29098a248a4dec9bd13c2277c4f1c7df1d7927864de806f030615ec9ee89df1d223a8c6f38bab01225b9c2b9882d115a548c333932906fa25241c2892093bf1f8c4de49dd86fa34f24edc38527ba373c5c68363124203e418b856f07463a1c4438741103257b4438815493af02c42cb85fd0d565f824dece491c62060c0378b791c7226f44e1c7db1c9526f62b980910af64f746dc8017105a22b4a9186670ce24ca41be8d2493770df434889bb1131004697d801106fa1a3c48d803d05b2550a4dac36306be2d724cbc0b306d216aa38cc71901e2139a4c9c5690aca2e324c6c6970d0a0a824c3d82f1bed261662d825d1955252e31287869293252c4a44981a6220a1a4bfd5c91c351e0e62d825f19d51d9664c876519d90bee17d871b0f05252e12e825f1c91252669282611ab9251657193e892731f845d549119abe1d9468d48cbb0562eb22f8c9451e2507e62f88baa83db07b40fc835a914b3a4c3b28e0c90ff5d5470f487190e2024c0488b3c90e334fc0478b8c90b31304b7b45f18fc22ea22dbc0f906d2028a037c06f19dd13bea019522896b12940588858892702444a543b78f6a4e221d9c3b307bd01be3ec806e804b00942db4001804a0002120c7651c2101be2498cab165221fc49c8179099201bc12084b5076e05e426484b504d2181c32493ab127e13bc345882711a64b6ca4c832113022f1225ac26906ea1a4c0e4899912ca1c3c104808d01323dec4708985104e1e6c96d8980848324e4249806f10fe13240bc8b2904fa09041dbc985096a539c4c388268483124c43f893900de09a4264827d072a05e459483710aea181c277882710624b6c4888bc513020c84b0f833f06820edc321807d0be21c2c35c88d3109a24dcb9083bf048201a457b8661a98a04b22f8c87111ca092c8ae8304876f1c3c33388e5076d13be2ba937929ce344213ec26906ea1a4c0e489650e161c3c10486bb0be21942037c87f092624e40bc8b2900de13bc330827d09df13240bc8371037a3f642778945137220d440c94e71fc624cc6a944ef97d630cc5eb84ef038e539cb68822680df124c594887f127205e4037827d0cc3261425a94e7104e4b6c97a88ca896b1f4c6af427d899205e41ba826b0d261c2c3878615130a1b1c4a2866113720834504883480df05e42ba806f04fa25144dc883510324de4a738fe3178e34446a980f70e923f642a6948c80df13240bc857900dd09f65f58c3318422f5c27780b300ea42320dec26b114901be060837504d61a4c0ee870b0e1e04bc30a86c707e606f403e8661096a01bc57b82090132025cbe5957704fa007a49cc49310fe) (q (ReplayFast.packedGroup 6 0x118403e41f7aa960e5c2cf8177024a0a340dd8375039a021411283af14d203142d081f7099a118623080418fba0102230c7b3113245f48c7873b055218fc4e441f783ae1c343858af70d2211840fb966711be18fc30c84bd28c248f42538a89216601d484390ad0d8a432a2c1c7790ef628ca299c6810a5d10b65338d9701622fba0e6d54b04d6046e0428290818b0214aa58375018a21e43f693ef039a1854072811a839b552c06280c110f21fb406185a106ea2a949f794b30b3e160c299879b085a1bcc10693f5039a06ac2dc86c6885b030c549861d085914ce2d0954b06ea021406280c10fda21e49f78aa50b06030ca59859f1eae29bc21686f3041a1b7c033852e885b030c3878a930d1a187c2998ab10859160e266958f0a5e18745498582958f0a0c18543eb8c260faa556cc8b09ca2cba062c0c50c2a51443f68a692a960dd436381cd04120834be585cf2a960e5ca8945cf891a0dd4aaf83ae818b168455687ed010a552c2d080c314de03142e79467158e1bcc10595330a5d2b1e1ba95e300fa05f41d2859f2c7605da269d7290a5d03162d0817d0fda5d1c06180c50de61a34348896d15ee10c425e946109a50316aa583970b3e05dc0928015010a16843f683752bc60ca453480c3091a1c3caaf84cd039a1b7c363819f0c3e031410545cf8b9e2af630f8a9294df4c2c30e942e94db0734b6640ad812244f2054c393076d000605680a90001288ec168e99175e288c75a42918fba0a423f6d54b04d6030a3f4c7ed0fe61fa467c47ed99ee1fb467d4413836a104c223835a8d8306dc360403d84ca07241ba803c94d3008c7d58a558cce5a52209c283036e104a524c727187d28fe0598bc094670b945364a238b16288a4c0c569013d1e1626d87848d7f0fb430b852e8b071afc2c14807a316032489947c7810e58aa32ac5bd0ca91dfe8c59253019a42ea360c77b060d1a06270877e80f3136c2c6856300f11846a3294eb0f99163601c80350a0d160e51986c08ac7017403095da8387070c29543bda83e2b8c55e40eb88d2082a042d54b0b420214075817c837b05dc35d939081d70dd40e482652c3e0b6c1ca814f01d6167c2b1858310920ef429681bd121200f63a9803d0411160e2cf83950cf225440bb43bd90920ef4295456386ea072416d8395029e03ac2cf826513022124296852b0ee65a4c98789d114d2082400381aa89a718445444085aa960dd42d084d32bc6158cb2b84d32a960dd41918583010a210c34888990a8a150c75387330f4a14a40e682a10c3e1c1a042d54b06ea158c2c184d32c3e20fc2d08a1b09a202143d287c90a8a150c51085292ac2107c4249848810b552c1ba85630b060c8cb2b87b309a6587c3d387330b1a03047ab8879029e0e5cac380852db2064c29782a107e21b7a2c6c5632a960dd42c187a70e66030c41f85a109a2286c269961f2e1a0c8cb2b817d2a960dd40a78397100e561cb6c82a10c520fb403e98488b071dbc3e3456389a6552c1ba85a12bc62ae4aa584d30b420c8c52a858302fa136c32483752c3e053c2cf8397002a29245638ace802b00540038f570ac5160e55c84d314aa552c0de864906460dd4b0f85a1147e16342c1814f0b3e0e5c340848d0e0e2b3c363865f14711a06340868d1212237c53787a70f6a1c5c2af835b039610f2567ca090e0d2956aa5832315720dd4269961f0b422954321863d0f4605f41ba814f0b3e0e5c5378acb930614b252ac32306ea2b2c2e285b9147e136c56884cd159e2952568c70d159f187c027859f02f92b2e54984cd0d261c1c36385bb039a0834104809903552b26be6820c958f1a0448487350f4d2b1650f87b0958743448a480d324c12afe1ad80eb2fd214b255ed33102551a1e3da868709191f1e3b987a10f8d287e2148a1f0861134e269951295771dcc2d6864e94e715645374a1f80726172269d54b04d60dd41cb8a7309a62af40618abb0c82287c3b795190f8f26343e34a1f8c8225ac2a2964b029e1eac40387430e66561c50f4abdaa9609ac55cc7e100a1134eaa58a730b3e09ac03e84d32cae030c55d84bb0c9e1eac30c87430a5e14a40938ab89577595c3d794990ee616cc4c6896b039a2c9a269d54b04d6134a4c1d5610a51134e10f85a109a601f42d0898321a12ae61cb814f06ea151407581f12c312606132828d13012ade1b58b60956b09940e483752bbe1d4a559c47d040d2ac626d83e0914316e44504aad851a05f2555c55901d50ef6ac783bc954f16f42e2864e954b05ac0be4aa3aab214ba550d6dd0a511eb6ac397e90f592a7e0a89350953b567c1054a9b95c6241a54cc05b296116363248a3f0b1a2a4a54bc7d71add2a4e38682f90d8d163624e858c951f02cc618458db0061634419c7d718ed16362c585a311b622c42c68bc12eba2efa2c6c58d10662ada373d4990dcd2a3607e8bb695131f5c6614a85a382495409c920294f70dd453d4981872a0dd422c867913024c4498794470dad26061ca81c92e6611640078980930701d44c14a83a3ba434409b921c9307260cae14a818fc22f2253fc5b30f5d29ee0e482651006081c53b8f4294f35854a384a77841a17dc1034a75a7725efa539c3ad2a9529c61db868681d7155c075835a94df13840758a6dadb20a82534c5b32fd25b62533c0b3015e30da4cbc6b5132d) (ReplayFast.packedGroup 6 0x273404f85a109a200f4be880a1141a024c8a44a0f851a049cbea8321141d28362c587e115dd273604f8ab88c27027c01e87d70fba1f843098ae11d52288c419857f2ede50b2258c5270f4d027e04f954a83631aa435c8af0813f12c401e9513002a09a4050839d0aca162c3ee8a0d15ce0ddc1d789cd0c0e2644bec809f0b46024c46e88ab164a06b457a93b6813f025404f8cd3190606c4a168af5a1fa077c87c49cd965e15944e64a0d8fae2cc42b28a0c95e31f4439a97ba896300f4a8980150b161f5c3ee8af115ce12c458b4af38aca35641da8b4295e300f45a28d650c0e26a468a4aef96824d844c08d568477053c146812713a608ec36a4ae78f66167c0a7857f15ce586433e89f895d717d42fc987895d31f8462f4ae18fba1f846b04add97b219d46234ad7a8e65ee2568c1b706512ace0498b3495631aec55944138042104a52ec7d716fd12862d08ebf14b906360c6888f0fca1f746948b7d1c7a1284722418d8fca1f745be8dbd031a38f2250c4a1013d184e3ee8612894722c42514aa582260e244d9499783922794c328a7700420b9a419c7dd0fc22eba309c7e11d8900b68a19105223a44948a9913f0c2610040164015802a31ac4cb8833096e162caa597d1007a159400a85a3152b2a9446e881915624bfc58c4a1b8fae1f846d14833802a20ca4cbc0150fba31d247bc7dd0fc236820b4c7dd02d1005600a954b15ae00543d4c5650ad21f745c943b5896e024407d898102ae14f429d882d105622b445f83b488ab19c4ae043b588aa0ed4279454182260c5454a43b58cce2b720edd2ff012a5dda0c6c4a1135100563f08015007a06346a18b9103223a020c6d54b002a15043d483b503b6229c1c78c7f038e0d9c6498277031a2c8a453c03d18a9076eaa587a9002a54545df812703b520be37f87ae8f5300f400a87dd1a8a2e4c0c88e828a830054294c7d719a106360a5882f2c5905f61c9877702f90056aa58015157200f42c587e104de06341cb82912fa2267c25b8b2d19c6027c4d48d12831b005401e954b15720e3c3f0818d143609bcbea8c9d114e2f220c6c7dd0fc235840c68c4489230c843d743b58e861efc7ce8323076a14a200ac015007a2c5c062c8611649005625b954b018a0054a89859f2fa2162c248954b007a5f4425844918296162c97f809f104e20c448988b10922334a258c091130231621dac7090dfe1dcc3d440c5818a12dc01e87d70a82162c2d188dd10324bfc568417d864223da062c0c5002a162c3eb954b09b6592c01e854109620c8c3a487b10c9205f41da4541973e21845a244b1871e052c25881c725fe0db443088271c2a56e46ed44b19aa2265c68a43b58fae00f405085a1099a162c2d1914911b622c4048975d173d05f625884a11ccd031600a954b0fae00f40628b15187206445ee40c5871e05341da8d51173e071c97f836d104e4b6c43b970f167e09d470a811107261ddc1908304802b1f740628541096e162c3eb954b0b4205f41cb801515c22b9c5748981173a21845a14ae99d3e21846ac4ae786ee1ecc2cf8397029e136c447857f26521f242af867d087a021c044828d2b112b8675688611ac915060498091168512462c584350942150426a849095bf057c0be4ad995b23a1256bcad7303d2b76390987895b74de46854ad58eee2b5256cd7d11cf52b5ebe8982c95ab0c84bbd4ad1962e1f5c04881571ab52b3e0498b0083b71ddc19081db28f52ade1b88ab6958f01a409546638cc610f255dc66d0ce22f72294c3770e863e74b7e899f06460d1cbc041c3838614a2559c63f0e1923b618c88ec95632ccc557c1571a052a9604880931665198e331835a95132e6c35a8b4e94f31aac5f3461180861842537c1512f210bb6176970c94db2aec3294a6586d229920fcc03d03f1274e1c989d291e70f34479429787160a5a3f8c7f11c9926eeb7e89ba918b00f446248758ee221d2533c419299528de132979c8bbb17e451b402d8bba00b20d1c61503452956246955e852f045c14b4a3386da2aba4e0c5690b450d961b28363172926ce07c98728d9f0dec36787c8813f159404f48e18fae35f2248c38f0d6a1f4424887ed8ebe57e236fc7dd1af51b161b687f6813f025404f46818fc236ea310c0fb1b6d10ee3df87470541074e21d81d282b734ac0ad44138392104a2c1c02314aa619226ec70f0e1618f44708a6d0d8d00d601b8034897b40b49604035806a1374b8d42ed9d9a52a4176852e894f00e41f042258ac6163403b411b87da190408d41bd8ef25c8208dc7730c5102169b68fe7041100f6aa585a1010a031408d803d097a05f434989b31332025c1ca826503920dd40a782d901720d6c4e08224807b544caa580c50236200c042859f037a129c01e41bd872a11640de8678897b200c1ca84590cf218849c8976b02f911860e49615039229e455940c5818a021441f804083ef461c06790b4839b3aa435a8da0818b1684062817c82d31f5c6d240c5839a29a4aa580c5010a0dd41cb83af023607dc0b584bd08c205a225ec11b039a031404285a1099a1c2c253c691008105a61ba8397075e0894253801510f24fbc0b4870711c24fd20b4c68d2bba160c0b4834f0dbe019418544a78e1a1c2cc3385eb0c7e160c56388de83ef046caa58375039a0e5c1d78a69018a0214146822503ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a0c8c8b514ba1f846eb8b610322344a5a1c7e10fae37ba45ac7e514ba22d459e8a5d16652cf6c36802696671f5c64648b5804e2ccc41f88b49667341c6da819116a9289e2608fa6818b0314b2e4295898e0a524c3ca271961229e453898694bf297c2c08b32966b1d8c5b84a5d966a29741b9802715f61604b758e5110652bee3eb8b3094bb009c52e837b0b025bac5998afa94bb1f9459a8a5c95f72bec0134b398ab65df259acb35004e064459c87d70322168455c8041195a0e5c6314b3986f620fc3ca96eb15c12cd601387dd0fc22cd41bd8581107e1f2cb758e511ac2199c3b8c2550ee12cd63eb8cdc872f0e5c4594b339ca2297a593c37b15f52c06019940a95f75bac2504771838e28ca359c7712f911ac67288581004d009635886b300490a7e18c829e95f30cfca794af3a4a24342577c04307b92ab6b4d985c952b01ac09644418be611043524a61a50e47a409e90da948f03a49eb4a238c3a0a8250ec38930e1283609887568c27000c082457f8afe184a0fcc59103f128261c8876304051b5e32f86d693c7071c3b1837e8acb15949ad43b5867e2d220edc36d03b5050e07c8143076a110a4edc2a327c5193618e827b306a19348c2861707d1128e2ca84a284af0db412b481d89b62aa21dac3b5103927360078003304d26d60e8931690bf217ca06423d86b608f418549a9a8ea0c2a07fcb0f2bc203fa446c52f144225b4994418b89ae22320c4c189031621da4cbc53f2ea1265679787cf1e6d0b862c79622815309ac2c181c9072a0dd44cb80a9128a3c5c17086bb13b524f61b89682927315dc284492d95f253c246dc6430d1a1c3a44cc7291125212ebf894b490231cec38445a38b460fca3fcd81927321c3a3d4c70926511d0e22c8f170e850dbe97a970306dd1d3e2b98671012a4bfcad5884a853b00bc80b85f306ee15ec3d9839504ca0724401858303260a740bc82a9124a25143a1d7f11569184e1be87cd0e9e3a9a155c2ab1d4d168e53185658c3e4d2c124452988661864215444393c64de21dac53710210e3e08b8115180905760288b5901fa2e2a028c0f901f63732013c02700a2184a013c7e5004d027eb7e8994804f01440138569303e60b45b997d10f51009e22185872a26014404f815d14c2009c5b996fd111e265468f8e2f1bea3f4408b876d018b0314413415d80a205744e683b5072e22cc30387d71b1e351c0c88e8482bb0144c14409f888616840c18051305214a459180510b42057404f882710de31fc14b8c92813f5f44084837726f2027c6e68dab04d6226407d876d2bc61e848f6415dafa204241bb805103ba0c84bea80a126860944635838f18fe03e462a808f038e0572268c08f1a3112de0e7801e8887014400a8cc8813f134404f43b58fae2e521d1c31706be0e8a028c7e500a1007600e81570892110c50e405180a2552a062c8c325dd014600a80c500a21d0c3fc87e12fa20ed459685870aca12dc2d1893d15dd0ed62b28939076a26d23fcc565130a2b8441985870ff11d0e06280512a261f844628587072e159446d8789125a0c8c3a18f9d133e07f416180f7096e168c46e881911362cb2496c587165a12dc2b283b5135224b200ec827003a20aa46dc8c50b0e159425b85a311b6237440c88bd10664de45068a09111e291a504c7dd1bd901463f080c500a1278e07c8f7483f3045c3b692ee831b1dd43d7401d917e0072062c1f9031a544c062954a803b052c00e40c593c627340628a08939b0e5c3a183231f3a267c37f87b0818b5f4406289cd096e162c2b285a311b621bc58e829716350316be897d504d2273425b85650b162c5c2d180c51529273625b89cc82bb057487f49cd8b1615942d189a911ba20644e692ff1a1d2826be880150aca2ca41da8cde93c7005403785870fae2cc43eb84b70aca168c46e881925fe318a4cac37b0e863e7418f827b2f0106360fc80410b1606343ee858b008226544478af3165e15943fcc7f925fd26563ee858b0aca12dc2d188dd10322ab23fcc81911ba12dc2d1475587264cf226ec341075d07e63aa85650ff222644ee96fd0e4213742c581f913c6168c46e8565132a2d544e68db6932b22f440c84e51445137644c87212dfa27741be85650b4209ac0ee84dd03f2578c24e85870f4a168c8be88db11ba1aa44898819117a31c44ca8b53139a36b24cac4e52f122db244ac7292f111fe600a95130eaa1fe41cb806f11661f5c25b8b310b0e26a46464755918a010444a857f11321c844ca85870aca1f745be8e45029603ec31b98772c52110c3aa88c0932b01043ee88950afe159467283b5165d13760ee826b13765bf444a854b06fa1a444ca870f2d0a137430a8349000e282257cc83b123231c257ac11d138d2bc612f8d2895cf0c74a6c4adb865e3d4a4bbc97716ba03f45d04a0d8296135c0ab80fb1419288ebc48b7683ab0de40e481d505b92836b3b84f0939b22f440c856509ae03ec0ab9641088b1114278492d9bc25f446f648a7b05e1d8c6fd46c59ba224b4344867d109900f63d78305060618f4b6940158fca005401e8ca4802b005401e86138fc2333200ac015007a12b46624015802a184c303803d0b161f5c66897d1114e27345ac86c51b99273659183670fee331a309c7dd007a333a268d3791fa2373204fcadb167500f625b954b0c26) (ReplayFast.packedGroup 6 0xe4c18e877b060606dc13749538b2604544a94015802a2e8a4d0c0151341130e00a84c296130054b834afb802a57523fdc0150ff52bd600a8e0295e700547204af1802a377a575c0151a812ba600a8c8695c300545c74acf802a2d7a564c01519952ae600a8cbc952f005467945c78b8e116c2ee40a386da028a540d58507de10a2538c7ef1961047608e8a7122b9047605b811c94e3049c0bd4a498fc6389a518ca31170212a45c44a31896612945c147718d021dc22b4c6670d1a008c2b441438632050a50ac52b299a14b200ec0fb0ade135c2c9814d0039283e469834b04952706101804d0f1e5fda4dec83b0b325dfa4ddc0fd23b917ae2f594be932730643ea8c1492d71ed43db82a090530d8c4149700927724ec58b8093164524ee047809118a923be2bd896a91bb0cf4a9444ef89de5d7246ac3f32b9618643d7472391aa2fec3918c0091ab1c9452444bd897a1c8446a902d258519ae3358af11ca5233e2349582901f2bcc40792b3081a4a6a407c41130811fde858925301aa44a23fac0cf23051fae3bf80d101b242123f2c7e519ce1c9464147e58e461c9c64647e18de22b223eec99318911f2ec238ca28f931e5c96147718ee21f643ea8e528ee33b143f18e568e871f4c3ef8cb28d031a043f588ee8d0333e43fa8cb28cd7098412e8d6085a70054169458b829a0dac13b97832c890dfe00a866a80e7005403942f3838e0dfa0eac1c906f2075417982068b032ebc3558b9c89430e7408e81b7260e233c18540f58942047407a89c6876f56cc1db456983920e641db88d304ce07241cc83b7157206dc20988df0411009e0138b028983098412e8d5689430a0457a42cb839209941ba875330ca29c20b4c1c904ca1d0a013c0b31615006e51880b3015e30e200ac7e50036005426084a1004d005600a87e5004e006c260858b0b020b2c3e48169137615a4c3786810ee21fdc6db47c9aa2a130400d87e517e915a6260801b0ad11dc6260801b0fca36d2340c4c100361f945aa45818fca1f722b4c7e51a0d0bee17d89888983005400d8681167a0b2e00a8b3300371f8400d4291862e203a00dc56900361f94657401b803615a41488027107e2ba2148c01b06ee009c2c087c90e421f2c33382912fa254542b48a9705962a04b178771023220ac40c8a15137a224c43488dd141e14ec53289c109823272148c56905210b2e16585698ad2552a3ebd80b1a3d15a659e801a89cb02c449d979a80372bec272881911ba15a43eb801b19b9232e12a8bb28fe71fcc4654a8f951e2fa24c2c25b04be312a2ffc0b102c7037caca816283970174096409d8412082c2ff81cb007e11a404e40418082261255cc26726252ace9279249081e42ba54bc7e116592a2e18797d294f30cfcc2f46218c42297e07c80fd16ed226626b889894670d04b494a158fc231ca340c7e119111286250868091c323845198bec8943297c250464d86e61932155c34f055526fe2cb8a8a85f74dac17d4963897226fa497d86f125d22562b7974483db00840f6456d8ada2252280c37726850a1e0a7896281e703cc14342e787320b9a232c4650a01042e50a810a85f70d3c17d49f982a227e2519c8e114f1286ec368aeb07b126165598b68834b0694c0381e12a5d069692081a524d1095eada96d504ad26068818299229d2566311949c918b0d2c3324833807e5b6a3f9c76d16691ac62ae8b388caf097462b45a1959e2c245ea44d18df2093a0c0c9f50e09010604884d0802b009c35880150512195c2d080410c0e0602020c0410d632ae435882908fe30db4bbb98608f2b51fcb8b86250a5d18261df978a802b009c00a82890cae168430480150f2a2ae23f4d35929391d3620392a88e3b437c8518513219907dec0681f730911b3e2a295ee8c73511c2df458784ba317a25bc249048a18541a54015804e0054020d6ff00810a562638ab10cfe0a544ac44ad896e5cca23ac1d10495087e90e85132545005610f80150b0e0a2432b847504ca2b8441985692c5e206446e89c100361304b5644758b421fc45938026843f552c3f48027002a223c3d983730512195c1ce83af029e16043e5883f0f92199c154835b038a12b42c3883315c228cc047825f1302338a0c3d2a10a26486200ad54b030e286caa58187002a61b40204187804e26143f4954b06e623142c08475030e029c3e496190e9a1cec34182a102d618e410f807d21a220cc57080750e3a32fa31cc6bf07da08ee2188a5711f9061e2c087b306e6223c3e496190e9a1a0c3678187043e01f48688075197e1fcc66041878512195c1ce976b024a08ec1b983ed2c9e2d0c0c39185075a093c1a78ad7152e18e2519c83314662b82256c4c1095a5ab223ac8c5093a20cc570856908ea58ba5a1c187287e0922299c5330a552a5e1e7852894bb136c99f45bd8b7a16e43c349ad935a428a513c02103da5e2a50dcb3d00dd23deaad82a091c31ad43568c3484f30c7c13c46dfa6125cf232bc1692a25064632b86d482d3064436f81690fc235b236fc1690322009c47b8795143505a60c886df02d2009cc368a9682d3009cc36816930da0e5c3eb8b511a0a15a4b17881911ba006c6cc47f786da12b43fb46df83221f946b380270dbe1e5447048b58b8a5cc238ec569144d0a1e38e82868fbb1f746de419194ba22d40c88b43107e)) (q (ReplayFast.packedGroup 6 0x5a0c7334a079c563474712874f1c45143e08881130a1e11d243fd57724891b3e4f786c7949a530223ac4751be62bd43638e0916ce05e46018fa50d9e345c1b6887f1c0a61b45ae8dfc90ff2d9c3678d17011e11d46f98af502f23e94601825f2dea37fa367c4751be62bd43638e0902f2300c2cc8b672bce20fc7028dfd053a258c6b946c78d8e2d9a0b8c6b502e11b1e23a8df315ea2d7c6b986c71a2e539c41392db02f24bd460146c796be35cc57a84751be62d6460192f510fe1f5441a8dfd1c0a20642bc84c90d2609ac7bd870b00ca023430a8fab0d9e5b6c50386c696bf2d7c3ea8e0496bf1f4c70384751be62bd43038da92f7a209c96d8179180617f46ff4b5982f22bd223ac47515ea1f7c70393dd1b522d9c5af8d172bce2d625afc25d011e0e143f84b5dad0637fa5acc7e31c0911d63ec8e08887b10f432f847495cf25d45e38dc8945301dc03e80610851268647185f90baa13e421b83dc832309ec1c9819092e70dcc57344ab895608a243ed739261a25ca222c573117a03ec26b844510f91ef6033950a84c71ef41318a288f7b1f646f842639bb237c43de8de313422d8c0bc965d04c627b64f6882696af0b548b74a5391b6234c5294b55a30605ac8ff4aeb811e1fc2044c08906b52b864d88ae115d526b626a8fa090ef335c53241618712053443b81c502c11b5e133934088a310d425284508117073cb1f808b048a4c3c98886d68e9b606c3a689ad21992d26ae48e2096771d8c48847e58fca2cec67d4b45a6b24d6a5a1c6db24592d0666a897d822a045c603438f92fa0e3c7064b3d8faa1f6c6244ae9916a520a4dac245136a09224b0c96b12c12a5e5748319152d2cee3dc87e519ca1ca46454b3996722cec67a8cd0967719bc3368c549673333462f867519f126a61cc89a895c3024c0478ae0966b132c32484290f5e5264c1e4b338c92132c30f861d143f287c4fd4b298f661dc227acaf109e9297e3e98e348faf26c43eb808f16e518863108a5f16a92bc695c804330e91f7664480f90fb92b4e8ed8ad323c9178693385e124bd2b7636d86eb23dd2b4e20091d89577486c93d813b219905764d8815c94b7049c52d4a9193de5facaed4a19ac1a2862538c0fb15e126c60488093162d1a5634a89b0833703f40cd4a41825e380413f4a058d0229c467d49e18fb23aaa4edc54f0b5126b620290d68e9b10443a6498798e61ad466c485790ae33324a3c947130d0ec634c83b0934b0cf4b76499581e204b24bec38f022630a24aacca50626324a4a3c31b0626327a486c7ab09761ec2448c7d9188d218e2fc89a490bf1aac6cb48578d5a1aac6c440b5816a3892427d5771cfe213a28cc3550a31213eaf883db11c6251a3aac1752c1d143e2bd96190b360c843bb97d50a1e25bc3aa947a908f0c64bfb480d940a4bba3f8c36313c11f7664480fd17491d563d7841b2d551b86440802f0e72136c2cd857b2c321ecc2af845d129a1dec4f783ed099d18e62bd8a908c131d24c3a45d79b0a096471545838c5e32ea120c76304811436c0c8a40828b16641c8814502c913de18b80fd112113ce1c9832106e609ec22786092aad13962728d630fa63582272c7d50fb63592239c39506e609ec31c82be83d30db4b0581e888ab08ac0ba444781c64b440aa435389725f9219bc33710190d0e2dc97a28673223c64442bd871a02bc42f9516856b0ad48d79213027a429a15ac2b523aa04dc86042b5827604e484d427f935a4842131c7230fb9082659d866f1729068e55d8bd50cde30ba0d0cadd185506165a084551721038608a811718150196264870e809303841a18395075e0384011866706aa05441a1839504260e7c0c281d70b06619410480992a623a54223895500c60194033804904220b6c0d082b503463dbc7b98f7f20b6213c43182630d921b849e28f8683470ad474a808d0046199c0d1846904fe1c3c01186670a960d0c3e682bd026e3e6c0298f94857b199c2a583430f9a3bac0298ef484ff154c2ac93c511a614ac3c0827e8347068c01186670aba152c239849d0ab214340a7967d098a0af407d8b2100ea3b7215eccd3192e2f0c65c807509c90126c3280990046199c1aa8343041205442ac82132f9e54ac0d581050a1a175c0d680231ede3dcc7c38ed10dc23b84024418582a6053c05e80e130a63eaa070c26504d2521498d823304ca03841ca8239030a0af41a1835100c6273456985bd0f021d2457242bda70a053c0a89771057a0d0c1a89842857b265415e808f029e2bfc58e8f1b16510af60a78bb3189e3c6c62d4185ad46154c2ac81850a550386134826504660d440a9814f072a0384a4292f70601038613482652cfa521411c8269029e0544bb88251057a01f419c814f02a25dc41a980a712fa1aac5e08c9501c25654b8742bd84d2099411c8151029e4c6cbf8884900b6041419c83530da60af21a9c14f191232745e4830f1b390ce67cc8ef102763ff215ed67f098a1b348248ee70d463fdc4ed97d1053f06b47c141e786a6008415e419b861e09dc394890c83130dd413596e881cf17bc2fa870e80630cfcb974001872205341b6856f01f63f44413882d10564b6c0c4885710d222fc2fe89b9167e13dc27980e70002094406689430eaa384a000c08f06da1fc40f383390bd200c40008847053e066a593c27b0f36) (q (ReplayFast.packedGroup 6 0x2d46bb450fae7220ac45f882725b60da42b7802f0e4221dcbc4847509435f541288321202e00542508c23183630845f183530eee1ab40388a6128a21eba250d2f5167e143c6c14491a7ba00546448dc117ee35a42cc8962871f4f7463e8b210ade15ecb9c882710564b6c45f83012bda16241be88ef2cda0a743908c1110ee5e244dc8b3f08ea38a405381110eea06dc446930686032c8400a8301202e00bc151873f0e665afc050864f0542441c32c910b0da632fa180c015140d095e59093dd02f225d408483011b62389c711856b002e024441588bf04ae35dc1c7848f814244121c7c17927ba36c4af688ef050e1c8413a88772f124b5c23a8e29061a049c3604257802a05e49ee8db1002e20ac45f882d102e02442b58e2b04ae3d6c68e80a72bda1c8443b978908ea0a347144301802a1f8c7348015164233342b593dd19120c5c0bc838512424bf42eb82d5abda5f8c143424b9b825ce472d41b9a7ba00540dc421da7ba00540dc8ca3164257d400a83850fc6317c0e9d2fd15d506e664487e31b61069e69a8d37002a34e20c7c749121903d610e802e813f0f641ef88331fb101462a288b8805b166c0c7401580e6014401681a7002a0eb449f4015802a01cc2bd802d034e00bc80b87330e12579cc3680a10f421e9433e866713225f441bb817927ba01443d98a1b00fa286407a859b13f20e94ac3809f075a06e44ad409f8c52027c1f8812a83730bb49c681b9095903d603e812f01ea027ca3f9846834f00b400a815d80e64f74192411d93fe5a6a04fc09f014201d455990df20ea428c16a8040813f028408489752d7e4412016c09f034e092c0ae802d002a01cc2bd80510dfa18f43819329067a28ca016c09f034e092c0ae86c9002a01cc9ee81090992579c05084cb0af60144a4c87b10f5e1cfc1ec830126520cfc03e95a7008e16940bd802d0b66074c3b08a44805b01f408495cb1296611c01687cb08ea0c4c08e4301813e069c03984cb09921ec439f83d90f5e092c0ae93dd0212579c33e87010b66168c03e81ad30021f2c1d0811c8497027c0d3801500e6132c26495e727ba405c0bc802f14361a2433e86fd0e6601f415087af0ee6572cc2380f4834f1d046e886fd0f610576039809f0996579c9ee810902ba01f4125415d834e01ccaf380510f5e52643b9870904da1c1a016c1090142057401641a7813e01cc265807d013e005403993dd02121324af384cb00a2092c3d794990b7a572c4a583d9308e2b4c13f8915034d092e38197fd300103d608480a1025e38044ba96bf21ed027e00a80730cee4f742bd85a90b3a04bc4f880f5166a24bc03e8109013d03d600a80730cee15ec2d4859d025e153407a809f1e7a010ca8797692b3a609207ad00914ce01f43d887411589027e576827f071e12945a0403d822a044c64c4015802a1a2433e809f007a213450587ae81df3b34183830300d603bc096409f807a005433e86910d1e3d1cbea817a807b00f42bd80150b3a027c37e85a8813f0054347803d013e1b1408481790d22014412597fd04da1c3449f899b00fa06b405091c321fa46f407a90908497092c01e80150d1e1a44050809f0d8a0424344867d109a0144180870d127e266c50c87a70602053c00a86890cfa213402887b30e661f0c38482e7039e1282180c015007a16742bd87010b51092e00a86890cfa270a08ec0a121fe424c8e991cb01eb103cb5f403d802a060c19086890cfa213441797d4802b0054af381dd03050056028801530da123c38284c90305005601e801515ea1cfc426849101ea4ca42bd818281eb005437a8af50e7e0a844268051007a1c14050824b1ba2027c19f833d06820ddc084818301ea40f413681b7049e2be426583d900fa011c08e40f58b8209b200ac0f50af62b840508dd1013e042400a910481eb58640c180512652586401e87050496374404f84cb01e9069e08480a114c2611c4ba96bf21f6438c305910081eb16ec1ec83410cca153c2aa81d3034e09b405083010b9a01f40bd804701e90c061368341067a0cfc3d78547046651a41804547849e4d242f0403d8dea092c02886430e0618f4150803d04da060c1a5857b13b6199201ec6430c7a1bd4150824b00a25864c3c8269074e0c842a3879f007a0d3c33246f58e6621d42a287c484975f541258182891f18f4321805101765bac399834111ed092e02887070c7a190c2bd950f26521ccc3d2879f067e0cf41a082a1060a00f412581d328d1005600a8a71159d094e556958480a30144039417f877e4f02028cb5d0dea1a3c3c680510af619dcaf393dd0d522ccc49794d516be1d340bf848f0f8618d43d78253132225d45ac42538af616a42ce874d10c231a465b8c5304a6328a0bfc57b0b5216740bf4b5f80fa2cce5ae868f00a215ec2d4859d02fe1d043998b330e112d762bd901700a2248a430cc1d17c6306c4308bd28f1b01442bd85a90b3a1bc43c64b59ad7e028403e906921fa03648814b37a34e46ac068915e95a711d408b894880a31bcc03984c92bce132c24496bf0af64ca419e8dd116b21cfc1ec9017091e3e7437b86fb00a25354ac794c10b3601ac2f0c17702f501462f0810915a626c40288b3696b31bcc57ad8792a1e060a247c73f091d06c613384cb0c9224fc55888db0e1e06c4ac2969b0d260f82526ce5f184a) (ReplayFast.packedGroup 6 0x23c69c41f980022c84bde93791cce14e404a837503f211d40ee961f1cee09943558d87095e26fa0fccb21000203e49bc8535255e025207ac0f5012a07e41c88599157215ec7288cc1005e1cec80b80011642084407d8fd102ae28242a08475059261b441f8695164e34ca164cab90af6394466096bf2bce1f6c65f4211957215ec7288cc100022c841648e5b25fe34c4af3821085932ae42bd8e51198261b4108c7db1cd107e607a809500022c840fc8f7b011a08447f18e1f29ce396c69887d51cd222cc135869311b9084666087d303f339ac0008b212cba0ccc7e88d3901f6226c72f821108ea0cbc55c85992e1e20dc40481f91cde150466082db08f6361c70c8e76842308446c3879b04a209ac73b975f1ccd03d607a888f198503d607a8001164212ac2a240f59642000407a80f7178e223c04a847507122ae42cc970f107220ec40589190592166c26d8881093a226c72f8fd91cce39dc05886ab09321fb43e842c99642000407a80f7178e223c23a809506e639bc496876d05920c8c73396010d56361c9a18e7681eb2ae444780f5059333043e98cc2843b166c98586ce816b3eac1d691351db6031ca024095957200045908095184a5ef45fb8bc701ee3f8c60f80f5016a330207ac5770e920c8c11492df00fa290205ac0950fa6309204ac001164202545fb888f183e03ec7e88bd3107e226c60d409580022c841b4937901f215cc0aa8c1b107e023c5e940019572087455c80b50af602547288cc1104e4b6c59f87db022203d455c857b1ca23304017873b111e1c8480b866706ee2c8416486d507761894384898d1cd2000469a4095812a31f205accc3016a1512247d80904ad02d655c882725b6123c05a421d82f22ef205ac0b500de13ac1b98323043a11d43bb827b0f5e0fa41dd98350c3604a49c786070c9d13ae55c809502f22fda10ecab9104e22c40bc821d08f6181c60d8be32eba307210ec4eb104d02d641392db00de02d407ad70f08e902d619087770f5e1eac2f680b50f360fa41dd861b2da609a432740b58eee2ae441392db167e044424d821c812b209c96d80b501ea0254236c3b900dd025655c817901ea025423640f581ea02d441588bf104e4b6c55c8b21005e05e4be887210a1e308444a8c1e8a1f0ee465d431195722c8473788ed022a0c42275d2db09d502d655c80b508ea02544158869104e4b6c590817914ca1c8401784ebae1e11b661187d5184902d655c859b012a0a2407a83210eee1eac3d785ed016a15e42d4850f093a15542ac84db09c25a2480b80092faa20fcb3c86830c36094413785c11312029c41688171642037c0478c52816b0c843bb87af0f5617b41c9828913d21ddc3d787ab0bda06f405a8159899e220205ac159016a1d6a07accc1157205e404a80f50fb6308a07ac09513da1f6c7314095957203d404a846d09d6166c26d850f0a8b1f4c660450f86421ddc56587ae89d702543dc806f1572209c96d848f82f20ee45de446d88da02543dc806f012a20ac45f882725b62ae42b683b90a1d11b61448109157225d407a848f03ba11ec236448f851204244ba80950f723304353872523d5025604a848f198508762cd83210eee14b40f58a210ab20872247c28902122ae44ba95e730da11b6b5f848e812b2ae423695e7002a61b40bc8c53196a02545de446d95722c841b4882725b605e46128ab916420e441dc8e6f0b363f6452640f5904e4b6c55c847509d603d400a81792e1e3092188c179184903d6275847504ee2c841b48289105621a455c8cc1062216bc236897501ea39aa236ccc109d611d455c8289105621a4410882710de2c842bb854501f229942368721005e39bc2cd92b909b661d457884f50bde2aa429581050b76095c91d89f88a8b61b42648179110230943b38e6e89d713ac3dc84751572209c96d81790a8a3964bcd8c1a8a8b21bc23d829700dd13ae5908475105621a453287bb09d5143e0bc8c1e89d72ae441688ad104e4b6c0bc970f16423074250c0912ec51246a0a84ea887f45748cd438fa33e45749114301994605663ec815883a711ec4a4415982b2330a0d3c69300c9056655c815906022c8455c87b90fc60e143c48015107e4f740d381d31b8d05660ac83018fbe330212bc2570f161f2212bd2c10f224b1a10ec7ab14ea1eba0dcc0950b320e446608ab90372095c44787db0602087459088591a5d087621f829d2bce3614b6b883510320872180cd092bce322212bc1b9012a330412b83010fa610fc1c8815f1a72361c1ba93431cce2c8418680a92d0617f423a83312bd10c062cc96d71072202cbae87d31ccd095e66082570fa639da12bc7db1981087600b8b2083732ae404a8cc10fbe1f6caa88d1d2bce38aa04acab91982057c59087d306da10fc1c88a4d03ae10fc0508b21012a06e441a815f167e04441dc970f08ea32ec2bb859b09b6126c3bd877902f6405c017894d1f8906e640c92ff1641056600a839f043a06e43f1825702b20c0461184f71cd90c061cf859b043a005459087e304ae05640a58c23199a5c042cc88271062398c96d8fa1167e5c3c26a81112bee11d20acc015149239a205ac25716424f744ba8109016a389c6e18c1f1cb600bc1b485730e42056443b8391104e11d4c3892db2faa12841328300816b2c8400a838f0922143c7158e231822)))) (q (q (ReplayFast.packedGroup 6 0x2d5a168c2d1230118a629197fe8c4f4ca44ab87c48ba72524b0c806e8b7f1dbc508451d8b7e14749128513258516fe954851d8dd60f12239c1c906ea08d61ca835a83db05442bc855f0b3a4e2a0d4c05b2fe6131448340e98cc6157a034c06926fe06a4074842f0536131479e40e981d20fec03587af064205e409541a98f620c8419181a880d301a432386491fd61e7c11a877705ee21340f68179077d07b61c980e9020a0dcc3cd82bf15ca07f440181ed01861574a804235835205e40978a4f0aee22042108a5880d301a419083230f4a06a60848a0d0aee2072034c1790352189c05280690a3a200c32483950352189c08493dd0d46267c3d5859b2af6000cbf8941f0ba616fc23982350ab2152c2ae89048c4f220420d89ee8ba71904323896b2e424e141818a13021231741a889890cbe538a0d4c3bf035101a644281790b3601a228ec64901ee05e408893670186147c8d188e110ae261c28e889b104e4b6c59f451f8a3e28fc5da451f815e02c4636451d95fe2c8c4eb8b24835303a4097844f020901a60978321077e1314442915d00a206a43d580690e921d5cbd941a9910a154c2a794bd098a0e4c323864907f60bdc17f884d085606a406185d304de587c1a0866508de2bda0d4c9b50756511a034c641001204bc19086470c921eac034880301861472034c3bf014a04bc1c981a912e61d6cb1397212db601a4330451d86420e4c32088030ba65b4cb908a1280eb01d400042f38a6e147a13fc76d05e50876560800083474c4410e41a183460682036c27f0a390066313806d003118963f5877f0fea42c2305c0d1210112ae25587f68bc312b4c0044ab895641ba256c5e101b2034c8a4427f895a09fa2f0d8331585175e848909701a241fa2dac7df18c116be62a859f84ba32922c4ccaf194a2eec4eb8ca68ad331d412d8cf68a8f00e41ee454581f6391229dc6ad10bd147646c827e8a3716d486844d191c204542b34433901e10cc00044c78fc6305a261ccb11776282465444ad827204ec84c447599120c6418b8e5288e332bc18d8cf687bb519443183dc88c700849b6957708b64dda218c4310dd62d0a218d2070da648121f2d337293a09121bfc3e500010c460e4868d0ad202dc49242d9873a4d645a285a3058e4642142c649143d08e60d28c508023004408fc59d00e5004608f801108de1a4c1888001098e0e74c29851b2c662c040bb411f8022118c23883110002053c2cf811f0c7e0fb42a2411f8d16147433f40118022047c1888001098e0e74039859d047205dc3de8afd0e0908e61ce851b00d62124a8586d6823f0ccc2cf8fd9030500461428269023e00441888001098e1b243c08947065625241ce912b0a36060c2ce81770d6e5db4b39823905b20ad457684310a260dfc8f984c3241510c685c920d026e47321bfc5130902485216cd2c524fa4a0491a928d24f212042614285823e00441888001098e0e74142859d02f20cac4a3912b0a3605dc05386b705b21e0423a88a704ba2cec63042d996aa2cac8dd4285823e00441888001098e0b4c54b83290f020dfc9409257225610c2008c78100e6099c0e481250132004416c8311000216744e3887b052a1a9c1424125873a2124bd0411f8a8a0c44000853b098e047c1e7842a823f000431f839d0a8e2124092811f0ec250f425681cf09a1151e2cf89c709c614aa2a2c311000214ec263829a8a77167c1ce8033297a54c40bb451d92d65ea228dd1310262026a287d37901f2568a275d13901ae4a02255c0d901a644ca23ad2810863036486143c38b3a3f621dbc74319621f6467d431186220cce0bc807286230ff403e8947065601d485e430199b61f7c65342cb900e034406b90e885931d1c39b8a0e853710c43a6800081cf039c1ef424bb08e0002108c717076d07e61e180008373147429d851a810f021c4814195824e0a344ea8a3b2fbd05862cd84db110240143c2400180020c020acd149133a477207ad32b0211025634984c92865000655c81791572058407a809503725f4400095e7107e05640fc40019642000404a8ab902c2405c3338195049606e4be88cc101ea0844684986d002e34b2125c36d011e58b44af853511ce2152108c7db1a6906e60b080f500022c844ba889b014606e4125419582c203d40008b21032a25d40518211037320fc69897391a1106560b080f5012a2c84be88195042203e40dc8dc08423000455c8b211136028c6bf829d1a5907e66608b21072206e46e08e5d03eb03e4423419582c25f4466080f5012a0004590986d107e06541c881f501f21f6c6e341f59642028c68488471a65065655c883f0af60004590859b09b62204802850701ee028c629416181ea02540008ab9164207e4660821106d25ef49bc973901f20c642b98e6b02aa397c04680a31a720dd41648d87072a09940e487531f56081c0ca81f504ea0a6c432886b02c2209423a83110596166c9ac8a908593000459082112f7a4de42b98e5f2e7239ac29a853903f2330418c80f9012a2ae41c680af2dae5fdc41c8e6f1016166c4408fd9093a39dc9798e66842303d46e4854503f303d40008ab9164207e45738dc91ef602341088d091c3e370416482152db61f543498c88859303d459080011c3e370455c84c90faa371a108c08f164107e60008b2106d25ef407c815503f2) (q (ReplayFast.packedGroup 6 0x5acc264953b081d1a4e3ec8b308cd31f6466e4661a32e466420091a08c6f198413086368cc3329c0588bba8c6f33640588bc88c5743241ff90ce8c0f4a64953840321a917264088638807f00fc23493ee806f00dc130838702322cb201bcca902322c7a019cc7b04c2097464495e7189900c601980370061161e0e781c90135021e2bb84db2bb6021c2af440f9496103a2adc98518e6095462f44f38ec62d22242c48504be098462844858b0e32ba23cccaf0d56329a1cbc7630eda327a1c6c01507131f64673438799520984671434780a21b0a166c17901810af6023801e84371f546074219890a120439893a11139085e15e82190436085c8fd4219a2d608648b942bda3ee481c110916c84ff484493d8513251509ae64480f71f9109a697c97188447132c33b41358b1e18da091ca29086503be0368f3d08650116111807301de11ec02240ef84d201140398179026a61b4037811501de04bc09140ef81de0114c36806f026a0454039817904d2048e060917081df0e4c022986d00de04d49d188351032048c03984c902f215e41358269077e09dc1d6890b297a3b2413f84790dfe0a6c1fd80ee84ff156cb4889d316363134a738c8c84ef0efcc298660838f045c0e3897c826b04d4111c07302f209a428f41c781662f7a0a6c82301b504d60228073099215e4c3681c7024601cc0bc8bb704d209ac022986d00e605e406081350a220dcc191814d30a6088c0c881bb17720b34a18811722e6089e5da86b51781088e09783bf280e263a0a6c26904d60114c36807302f2030409a82230a2209440a6812f044e023c87281171771089e5818b0b04fe2c12111c26b00e605e45d9414d86e6011403984c902f215e41358269072609ec27986b111ca11e209ac251044e088a091c3ad00e605e413480c104ee0114c3682bd00de0534091826b04d20d1c63a8c61026a2cba1a3c26900e605e428f831923190af602282bb88f601ca13bc07302f2048c0a682278fa62f2a111cbf117ba31244f18c38829b0114039817930da2f34022826b00e613240bc857930da09a400d814d038f19a4037414d829a4e8a091c04530da01cc0bc812308f601bc5e682bb04d60114c368073024611ec0379517029b20d440c8b3101f2028c6314123844e0d1c11181c700e605e40a68bb9070e09dc091807302f22bfa113c3470446071c022807308f60534c36806f015e04d41c48b1c84470114039847b029a088c022986d00de164c1348c65154a2c62111c07302f209a45da414d80e605e4134814d176a0534022986d00e611ec15d806e829b01cc1908393068e0dac022986d08f601bc264826904a2071c113814d071a02bc7d482bd106a20e411186a92eea217447287050b9219243cf890b00fa01d4845422780e60d1c0bc825115fe071c2ba808f30c2209c42d822717810d1e022986d00e611ec037817904d609a458b8347176615d447a43478c562f3a16bc3ad00d90116039817904d601144d880a104d20944060851f00e60b5c833912f21da12945928c570ae60db450042d78a3e03044d880a105ae43b4265807485af26c416b84a5164a2f0462b85732eaa6182160d0e3027a43a2022ccc5058209ac1288c55159201140bc8bbe858309a45a5826900e605e45f282c113ee209a160c26b04d233fc04782c11ef6363a16bcc6b094a31b2160d86d04d20b047e892ff0146362c4478d6a858361b4135826919fe005c67e888f155d0aee1dc8835103209ac1348c771632539c625420d8f621ebc3a6870c833f0b4c30381dd064609ac4cf83472cc60d241cb83750ef201f40cf93a511ba08342bb87490f621eac31e82c109ea0b5c15d42c1899211eca18870a841b21fc04a877e833f01f434982c1033e1d24abd877f040d067e03e82c10d26566c3d886fd310201f4169887f012a1dfc10682070582067cabd81070f625fbc37e8af685830b0403687370eba04ba3bfc3bd133a01b23aec9090eba237a3bcc93f2ed2183432c874d2ef51dbe26293b08ecf10fc90e476180fa0a6a392d5050e4a24e23a6c71314451c9630e85d48e332edc63f8b1b0c6232022c1cced0b0633aa37cc64510e2439a37ac5ff17951bc63ec8bb08c63024405884a501ba204c40a92db103218be56d956a80f715dc03d44998b361264aed45ff8bfe2f220c3c1872521103e657825b18cd0ff61fe863087930ff41e44001881e0002259c4b3000112a62548000893f127c00044bf897e0002206c40d0001102e2058000881310240004407880e0002202c4050001100e20180008803100400043ff87fe0002208c411000117fe317800086a3165c2ff42fb86a20bea148c35f0521104e133841287cb4d641f24191863a064228cc26714a50d5e1ab85188daf1be406146cf8d9228122c5c37b109d0af612a82bc87130e242c5450dab061432155c33f055517ae37885ea8a4b149438c41e7868a079a31cc63905a51b169ee82d2847b0e6411e44138732104a360c96b13911ade4b589688d231f4c71e468d8fbe1f6474d468b8fbe1f647564665862e0c4c63c4663a9d261ac21946478bde2bba309c00f0c2514f61df87568a0f2524be8806e893315dc2cd849b09b661d4311850726b6000c4d04495893214f424a451b8a3649fa168d42909b6260a167d8352d810b3616882cf22ea0b348c942cf859e) (ReplayFast.packedGroup 6 0x295c13f862d2a224c4a10fc649119224fa040c0110016016ca38847d22965c740bd82510b3a05dc19e8349073a081cbfe405b8016452c008971d129200dc001805b00c2020419581ed0b7a1e8c49493f9124507b609280d1032f087c95d4125a34a45c428991988103002c02d914b00225c744a4803704a202041588197081e072416986370cf61f2a040c0111292251c0404011801600dc128859b024a07b411182392ffa52cc0cb89471dca0b2ca38805d0ac6018429780110a665e5435f93fe847300dc0f6812504a207944a3801124fd07b633b8970824b166c0058251064a0494242840f03925c6c03b94bd00c201442954125824a0cac19287bf006e002c8a5825108f624fc306888102f65a940f6890911b625b414241ed8d8a0944bfe954713ea0e7416982c93025049619583250f7e1b14005803704a252cc02d88fd2a6251cc00297f1007218240ea848508f624fc46985af0e8e26c409284a50cad04962768388801700dc128980d024a002c19581ed090a103c2cd82151092072419283790656166c01687a3110a10ccba183d327de29da0f6c59b0c9218344248881005a0be42d484330b660f4c48041d993fe1e8ca4e829a824b094401b980d00160cac0928649127e1ef414d4125801602fe19580998c4a0c92005d80d0016212428d40818f020e5c8c980d1250100d64a3832b12921e041cb84ea8023251c19583650017060c24e980d024a020401a80370016004404c8067017a05ac1c6409988560f449f7401191a20f3421580670102004405f400b893a603401b80350aee04940408251090a08e41e68099085614a421980670d0e007c0ec84df001661f40f696332a3207aa1c6d45d00d900d601a812584a21274256403583061274c068037006a0944092830f128e0ac43e2840f071a026404089c5078610acb18848d05bb0b740bd43c3810202644e2858707864d641ce93e887871a1c16e80bc871b02e40bd436581a20d94a98918c86cb035c89a41978c9224fcbb487af11b60be43a6403581a2035c24e8251032e2c24187894704720ac401a807711fa2b8c87742b1806e0944bfe81e5090908e624e8251301a12b4a1282b0832f034406b8125231a54c489a412581b242f201bc25100fa049401b8075047260340cb8365095642ecac190b708160ffc85f955321710d961b284b307850d9619583250d8a00dc03a8125194a0e341b2894316450f0e03e8239006e0cac0cb8251099a0cac19286c500ea07e486287f912e10e361958197071a0e1a0cbc07d0472603401b812504a2065c19584ab0102517419582b1909201b20cbc07d00ea04940cb83252179065e03e8075024a42f43a4828909d200dcc078239006e01d403e90d1097e12cc2cf8196847301f401b85c706560f0c11c832505621d24362850d129201d46528c8f1966142c08b88ff28ca04c485142b1b01e1d242bb82510c12136c52c84f50c8e0ac4ace809d090a16bc38389b109111436c07874909d20a2403a826104ba065e3c490dd2156179c0cb8845108223e4474872f0b621c4431990df0f46435a11cc5c706560c94362803700ea01f4332823904ba14343c2857d30320f64631874711fd14363ec8cd08473199401b807500fa094411c850d0f0a329211cc07504a216bc3c288cf26da606411c46658b8e0cac266c4cd070d171e03a812500fa42f2266c01507130e2465443c3899a00de0c1807d04a20f0c242840f039200dc32985c702f60b6414d45c7806e0f0c5948653081e12142bc807d04a2171c332809908be11ac155817b0392053c2ce828705ba1dfc2af86a709be23aa332c485081e0724128817b05b21d7435887308b8f00dc19583c31652194c242840f039215e4092807d04a205ec2ce82d90efe02dc05c85c703aa1d74a9587308b8f0e740a792fb0132117c47592890abe5b1426f87e4806f05ec35c83c3090a20fc20781c90af201f4128814f0b3a0e7416c877f016e02e401b809903aa0c9448685c70cca1d723bfc39d2f4205da01bc3c3081e1ae4128848503920b642ce814f107e15e4092807d016e02e4475803703aa0c94424890d1002171c4a4875d097609fa3aec75d0efe1e3201bc3c3081e23ac35c8251090a072416c839d0b3a053c3c48579024a01f4234845f08d61234b628a390abe0c94424894909be09fc48684bb0e42550c9199283006e49eca1092768d730f0c242840f039201f4128980d02f60e7416c829b0ccb56bcb3793128023004405e43c3878605ea092c665128e0c3c3628b09024a11ec4b8412587422c243328c8f00ea01f41288949022e428c097859d1fb2121420781c9024919961d08947061e2c24186807d12aa19943a4850b26da0b0c32387b08a17323c03a92b90a16252408b8b1f21460244898945d20e9199603a895507420c3c186807d273a1e14654430f8cca323c1878c7a83cb005449f86492ed22ac430686b9118e526421d873503c91f2e5dd82611791195e32b8ca68f9333dc1308cb08c4b1b144b842d384a20e7409281772e32167416986248c17182c850462596120c9431247c5935611bc30647c38fb2318a2c4c4c5099616241308ccd193a2cb45e48cd90702280a3c6c75d218e1004866478583f2431a3bfc0d3000244fa3aed15301a6435a398c251090a133c233820a8d63094480f936d2a56))) (q (ReplayFast.packedGroup 6 0x3dea11cc4e30d8508a63f18e3482a7054c0a8801e839b1a3452f8e3282f314ec0e64141a6520a4434a84ce82071acc190839302f20dcc3a4827b0f3608a411c8103089e1ec415f8775124e5a9ca9c8141109a200c2ae86d72a0112b648787c0894701141918a510ef112261ba8803075e011406143a39d1251f2106c2f904190d0600a87df17390c5e03b807d15be132418b80a10946029c0229714862f2b7c26484a3068212240538077062e2b8c54d83a2891302c4057815f169a36246ba970f012220d440c92ff1ef61744af3801a8683128c0af851f008a2b7c25180a700ee132403a815f015201f449d84c90142122483d95bd04921f3c1a081b520fa07049a144a380ee01d424e84a3128102a605488028947128c56f84c9011a0c5c49d44a382be030403b8075091f01f4844448dabce00549be4445811e02447418d3b002a067c74297bd1b950f2609b911087470dd40228077039256f42b280850dee092a18bc37502be4d0c48d86f303610a462bd87a883c307848354147839227f41224141acc61b02026c04d02321a4a026c073002a0e7c2ce801101fa0a4446096290ad60c5c1c287e3074633344448885104201d40a3402b8ade03ec26b8591029604541c883b930e2080c0268835106e1da440c88bd104220240ab84f10282145c22285e50056100c1e488050e55070e1c8895281d33b340e14089811203a2242c26d073a2a7c116817688f72b8ca0a812c882315e4a5c43eba53a4af420092aa87cb12fc2598ccc86230c4468343d38fa6006a02cc05907d50f0e94a90d108064a8a0f1c1e320d903fe07f925e872f2e544148e8c871b104419a42d585aa3a143388d5085a312ec1684335a3ca04dc9124143822a164c0fa80f9063223b40a18335103e1e2cb91438987f64cdc18143878fc62c1a1bdc7e311210de63ed84c686cb278471d4345a696572ca6a9597260d0c4664486711b650c3e95e92ab0812436216cc59b28fe254436142d58cde19b469d42d3999a3aac33a8d4c811302242af42cb8b8a16e41518626859313cc4bf4209872e1d920c2c185162e19c410442b1974e03e4157cde501f62d92155c54516f90a1692d9261081a42d213ac7770d95096636a948f07d108e618f87492dc9087e9b1848f26b507561bf81b883a701dcb3541b184ca0e540e4837508b23c5c02497f12602081c15795dc8353116c27d418386ea587a07fd0b50806496a05fd26724b6100492f40b7867a51ba040c6832a1d01de265807280b7165405895cf0bf900de27c9814806b166c935403382f600460c18011006a002c12880810066072458f80fb017e32cc7f1882b10d222fc07f803706f231ec05b887d0ada016c3338949196218340938076806f07241cd814f06b600dc4b840ff86e207241cd8275067e09ec1418c7b016e1ca4188881a817f2c7c0a787b30af60a1c1be92eb18f65ce441688ad017e0aac3e640bf8392053c3d992eb0d3602fa019c081030600442428c51163e03ec0478fd1105a20ac4568821006632cc2bd8015196206a463d844b01fe051c4a4822300e906a61bd96ff265202fe65286670942329a019c0110102314458f8fd1105622fc2428035001609443e98cb1017e31ec4f9831f12922254390976900fa01d40198ca6817f00447e8882b117e12140c1958b0ada074c2d7408184ba020424287df18c200543e1408184c200d40a7800b04a2020413d92eb050e00dc53e4081830600d41308011001602045968c89062e02dc16a8cf8816f1ee44b84081abce1a4caf380810fb23232040d701104e244c41883630296579c18b87d919ba0e142ca87df19f602040d880751285020623d964b135a334203bc2d928f500de1cd83450f6a00da019c37f0b464332008c0350016053c128807700e616740088ca919661ecc58f80810392579c14392eb0afe1a6c65780330d2e32941b488d71ea6029c4138ca708f2128a040c48518a2223c00a844b006621ec07c80752b46028a008c07704ba02040088c63002a16d2008c08100e6167403b803500160e6c12881c92bce339c66e80b7123e25241f2887b00fa01d400840b780ee01cc04095e70fbe33ea040c26100e601dc242838719f257d43ef87c880ef1ee465680770f7200d400582510b3a020448f8971129221ec03e85a300ea43341bf87d9194d02063ec8ca880ef1f64658805b8f721d0a01bc311091900d601a8afb2ffa103caf382590fb231da01acafb163e167420780351fb2329201acafb2ffa103caf38cb318ce387c41388b12eba329a008c37f2199002e00880370016060c265840f090a072412885a50efe1622008c0370016060c26580bf006e002c0c184cb081e12142628251002200d405c80b703aa54c49f7803b2aaa01b2008c011006b002c01b85890305004601b800b0306132c242840f04a21314534859d016e169c00887b3050e0df4994868501e65692008c0370016060c265830f081e0e7405c80b702d61314008826119b233e46668c89193a2cb42b88e1f10ee20b43dd88ad094100460c1800b006e132c2078485098a0944652801100da2c7ca2e8091226900460e484cb098a109c0d4847d04162284b4995fb195e1ec4367400b830600dc128800b229600444a4971d00b601dca388005007200d404094b32fe20e7410f8485039207543f48325061e) (q (ReplayFast.packedGroup 6 0x199c1bb87b3008a127412a850103b60b9a0aacf5302aa03e46e542e78672005424e83290b922ac42598cc483b7011453482e7038a331497f81db104e0344be342558af61e34421968d008a057c0608af700e209540578c6c84ab0db44dc84cb106a095440c8f531b1110e600a86688673104421c8b9b0872104424e83c70af60ce435c8ea2867310e4666857308220f1c22f8c35003a0e4474e9871067110e625c843888bf0f1c24e845e887310441e3849d0872309c22fc11f0c1110e620883c7093a2e240af857b0f721ae473e87db00563a0c56c817a8823129434d43c7878e12e421c83c7094a3aac61a8b9b06e23d4c41392db08da0f1c2528eab17360dc47a9882725b610e461a849d2e1e2cfc2088e1302221ddc016443986661a5c1e384a513c212e41e34411878e129425c8eab0fa63aa21e3cccd095e1f5474240558c0a18cc9e68054864f047c0bb42598fba09643f7862081c3038470d811318810abe08493d706e65c1212cc259055d0ac68ef86eb237d096614480fd056104065d88eb70056311a03cc433098a1ed412585ad00f216d426d85770b36040421c845d08be184c125935b0c46126c2da88b50b5205eca348195134e0c9cb1041018abe1ecc45a861326b501e62da873d09b615dc1e381010ea229742cd84c5099201e4329824b269610443da855f0f6e25ac594833312620fc412c934509351ed6773904500024032208c43708720a841f8801e85a3166c16843db945a2a3a16dc20706ea0e54024826503923c5c30a82db2f9e1f849a642db839209941ca82db146e039452a420781825fc455a802186ea09940e4820700421d4c333839525da28da0ced7b7264a067210dc115043502f605e97f107b502f6bf893e9017a57c420847a9a3de1bac8e24065808a0192140ca95025e0a049f3478db0da210c05046f5808a1c3234fc0c30ffe26a234ec583022a1bd2348c57915c51a2e03a90d88c571a2c3488e3e8c0f01f434f440d8c0e18ac206840725251a6634e8b6e865b0cb434c832a8d1b1a342b240ed89b603b2294c52924c1050e5ba8c131b6a050c71e4785a69a27aa3bcce8915051da63bc87650ed104de09b91e88eff298436d98008ef31de43b292708ef31d9436d92c88edf1b6c95f47698dd61b4c93a47658d9a1b9436e92728ebb1f8c69147498af6043a0a3d34b028d1cc61df806c8e574ab4395929e8d3b045c0898b0c83e31f4c60741938d421a740f881928e5f499c85a840924bd1a7e86f92c308124ac22bec57d24cd0f660d7856d12cd06be9cc83d90d3e0f6c2dc81af0535151e37083dd0a8e0ffa308c59b0c21151e2cd854705361a7c308c57700f1151e2b6939887bb01bc2bd837706660ffc1ee86110a8e0efc54146e186fe4a8a1ffc07d07870f0c37090c707fe43322e0c9890b811cae20190da8e4b1db464a47118c2e01f403a90de8e0f01f431e86ff0e0601142dc87070af615dc2bc809f039a12cc1e147078e061bde2c486f3823e1bb6022817a8dc30f0c203840d25211b5e15088d311891b3e3298a6d08022a8a114cccd0faa08a2361ce210fc637ea35fcd27011e2dea35cc59b0b111ace8a9879d22691ac605880af1b111a6e2578ccc8c5f128445488af25b620c431746978d2e33342578e2c8d2f12e42528e3a8b5b136c33a440b8b361bfc2b685af0ff110160218900880317b42d687aa87d71b941f5423984724a549488405253508e611c92a308024aca11cc3ff08164aa2039c23900e505060a080728207040c03944a3894601ca246c48d00e51046208807285b30b640394693a65a01ca346c72500e51a1ec418072868f0d1c0394095812a01ca111c22300e51a0e3bc80728cf71b0c0394081810201ca33bc76f00e501ee03d80728ceb54140394035806a01ca043c08700e50b36166807283cb079403941a3834601ca00cc01900e501a603480728933126403945478a8e01ca1eec3dd00e5199643680728caf24e40394647abd601ca0b0c16100e518de4428072834f069c039405180a201ca04fc09f00e518b6578807289eb13d4039402d805a01ca10ac21500e5189645180728c1b19dc039460b8dc201ca032c06500e518264b780728bcf23bc039429d853a01ca24dc49b00e5179647980728bb721ec03945d1959a01ca2e3c9ef00e516d695c80728b6361d4039402f805e01ca2d7cfd900e516a680b80728b4f57b403945a5abce01ca2cfd3f900e5167699980728b37166c03945778aee01ca264c4c900e5131626280728b1316a403945878b4e01ca2bfc5a500e515ee2bd80728af315e4039457da4b6000485a456d910201ca2b2c6ed00e5158e9b294768abb01cc2cd852c885f0184a85437b86f6264a125c42f04950fe69ae83f9049515160e495df260114ee3a497a48a67509c53f4529a16a101c92f451789b625444ae4513aae22ac4b8b450d80ee176a285c0d101ae45d4bd6911689f701d48394031806211ca10dc11704360382279cb3d188a1f4c62342fb8ffe0bea278c06726bd13b60388a8301b25ffa067c4ed019a033c8df44eda2ca03648b044eb99a2275c66e44e98c16427a26fc72724d9133690086e924090afe71b8af32bce390c1be857b107e4ca4717866716ee12844578831002e0afc6db44cbaef226e215fc6c5057d131e03a8fb4857f1f6c7224291ae9a) (ReplayFast.packedGroup 6 0x36e038856d04a201140bd839d2ed6029c03f80db102a20640ad8407166101fe18987d713620e141cb40658072010c032807f0b7a043437985ae823b256447e829a821b16bc08f864900ee0194494850d03a6083423780cb047e090c13481d88197032c086914901a243ba086c0c901ae466a065d261225a032c8c3407f80ee00e402180650b7a005403f84a3021a14340e98ab111a64ff44b5871b05b9043603f864900ee00e40218065125216f4028801504ce0434463941912d61e1cb4d8fb90b3e0f8438285890a1208dc1178553054d043635d818080ff192403b8039008601942de801500fe099c0989769118e4f3c0c0407f8c9201dc49480150a1a074c53482f915621a94469896b2d361c6c2cf847301561622032c64900ee27ec3d7807f0bf20434b4d859f0b12153c032985d245e1cd409882f880cb04344fd85f90c921ebc00a806f00ee047439b806508de04c40e981ed0f7a065c1e280d7041f456c2f1914283db2bdc20c819d83da0f12098c0450649019632480650649047633f86d6821b192400a80770b8a1aec28c86f50e0a27d4077c5af0157047c0bd407f8c92005403b843308525614030842f0b8a1c1428c947113ea16bc2a7859c808700e43248077008604c4097811f0b5e085403f89fb30ba048a03fc5bd033a24a2021c64900ee010c1fd964e808701dc02886490f5e27ec2b283ed00fe10ccb9480770d72152c021407f80ee01442b283ed13f619243d786b90a9615b415d985d283e010e199839d064a10ec15982a9288d00e6324807701de04344fd807f0bf200e414d811d008a010c0ce86b907da152c0bd816d064a1efc15486c104d9010e03b807f021a27ec2fc80ab005a010a055c0c110f202aa0cec131025e02ae2cf811f0b11010e00a806f0c9201dc077810d00fe00e414d811d008a285c128830d01560f3c1e5804307a20b9c5418725094a2c8c6638829194904763248077157a074a055c077021a27ec03f85f90b3e1bda01cc9fb0bf201dc0288015083200e42b2859f00de162408f812f018207b437683c480ff04344fd80ef0c921e2403b86c9086610a4030807f266a047430083ed0c3e1bd40e99471296609b419294ad0156075c144820f033a177c9e3937107f9067694d92b308920672107d13f22a64494888915b0bd2015208ec64900ee10a42198061021a27ec0778a9326720114b50802d02f609b4192816d0f7e1d1c15486c0821b192403b811d0ee62a4c022817b021a10cc2148a8128e20fec23e94b304da5dac48489a4821b04743b9864900ee083c2dd85f50219083e08e82bb00ee15b4ac086490ee62a4c022817b01de1e8425383e1053621e402183fb2ed60b14192411d8c9201dc2de8929041e047c2d78215094e04741f0420fa86201dc324820e81df192403b87af01de1ae42c49431023e083e37a817a81df19243d7976900ee15dc2bc8ac507f603bca3386490f5e01dc2bb8579158a0fec3118a93008a05ecbb4825308725dac1a4833d01de018423e9499041e09b21cbc7d9072d0c4e3eb8313008110e603b8649158a5da43d783fb296603ba1e4d105079241d2203c7d9163d0dbe61b84a5185902ce61380b317c90dae8a49143080e41d2056c4b303f202b21a0c59b14290cee1fd824a86630aec79e976885cf456c51580cb01aa423a0cdc4a9003905f62ba85731d090076173801d067205f4198833b0682304c08f8e3d0fa6066c71f43418666309c61b84b30122055c3e9882b187222fc01782230e422254619433b803a0b9c19d8e2d0666309a19dc17d0ae60b9c00e83390966024419d8c131c6e047c2ed433b866205f400e83390666011461b8bc30aee0cec61c888f0f1a2fe4896831901b2143a19dc7d3186d0cc60be801d0672127400a805106620ccc0228c27187212cc0488649094614340e982f917f2199c75d887d0e422f0c4fd97690aee15b4b268657064250c42488a7a8663329c173c33908720e7c00e87df186e047c315819b893a18220bec01d06722c2c0be8b9f06660d045ba417d86661f645ba41558b921a4a00ec15f02f60ce400e819b02aa12cc74282e71d0a1e240be8835103211147bd417d808a2cfc1dc970f022201bc0be8e0a82ab066c00e8339008a0e442cc849d052e01bc19881d302aa1aa441392db12262cfc3e881110ebe00b2198c49d0ada01141c8859906623a147568ea1012203ec0ab8541104e385496d879b13721a9c6ed80d109bd0cc63e98cda852f01141c88fa9106a20dc40c887302aa0a5c70f82e78fa63a0a14bce851d5a3d4c00b83311bb6122c3cd8e1482ab1e24251844502aa3dec0edc3691bb5066e00e8339093a28c45cf8b890ae2076c0cd8b99077220dc43987d3173a128c0ee8b5b052e2daa0cdcb9f008a15b45cb825509462b542868b5b16d6199c1b5819a84ab0b9c5cf41db97122e7c02280a12d1a2c5c1b78b4d1562076c2b6825505cf1f4c5ce4255972e2e7c02284a30a1a2d6c22081090e5203f488641db973e1f4c5ce81d30a1a1924ac893fc803b0e4419c849d0af6005442185a92d1a199c33e801d14622e245ce8223173204541dc8763141220d441b8fbd172e22ac404853f0a6e0cec44e84570c7e0f8c1e08428803b15ec19c8843002a0e440ed8d3b1a9e12cc1118d4b003a07d46a4888f1a19076e19c85a90d12))))) (q (q (q (ReplayFast.packedGroup 6 0x2bda0e6c1cd052200e41144297899a1bbc375921e852309e4114828980ea01f486882858952007213cccd1004e1f54666427586e60c8c1c9827b0eee09e413a82cf13d109b63c082c92151099e2f9874c84ab325458e862f1771094e12986d90dd249ca129d2630da64992121cb9d178e3ab2120c7e3196108e63788b7a846f1f543f18e3e845b147c57f8bbf012243d210fccfb19ee19bc63041ff845a0b32030c76300c106be16a82d2828711549c740ef80361f544e740bd882a159204fca890d561ab45a640618eda383a014c5730a1d0076013809f003a183401487d3173d00a601380bd003a15b43068028803b009c0308609023e05ec05e801d0af603ba030c0bd00c2027c0a185770bb6047c3e981ff173d050e03781af066608e205ec0bd00c2009c04f85790b5e0f3435c811f028661b403781af835e1f4c75041af8fa6282461c41438b5e047c01385790d72027c3c4862b2dfe5bac1ae87df028638e205ec061017a025601385790b5e025435c854f0b3a614c0acd4712c6502f601380bd00a205642bb856d0a0a19d40d781ff82f6027c00e87d303fe03bc61c41ff803a0184077829700dd03be01380ee835f018404f8789004e2c2c5cc801d022a1d8c90e92bb2a1a27fca414159804e02f404f878902b22c2c5cb8255141218345cc4159804e02f40bd801d005215ec077c8430f1a5a348a44029813e009c00e87d31d4200a407d8158817b009c04f8789023e0ccc304862a80c3009c0308333017a18341204061813e02f42cd85af004e15b40d785890c1a05ec02283ff00c20764142861926c608dc1638691309d01863c480612b52087a05ec027017a61ac1ff80ef03fe090604f82398f1218aa0ffc02701561822077c0bd30d6009c19980ef30da00bca77819b0c760efc0cb83dc81df027c1998045017a17bc03780ef03fe1e6c04f80bd0f1201f43288075116a43743c590de83ff027c120812f12fa48aa077c7890c2e23ea05ec027017a1bd4a6a8760817b02ac01385890b5e15dc0ec81af29d208e204fc02719b600e411781ef013e61aca6a83d90dea03ba04fccdb045e07bc01c802703fe190c03e8243035e4974c18809f0b5e000c37f811f017a2bda121ccdb007208bc0f781ff00fa009c10a811f02f60114294807521a2066c1eb81f701ae030416d940b06d508be01c80270ada0aec0d7819b045e08dc03e81d8846f009c9b183f72ac21de2117c039004e0ffa110d86b29d2572ca6a959715060e3402a41ff804e00e43b041ef8072009c33183fe83bb3a240ee41d78d8a04220ddc333025d067e199941f278204bc2cd85af00ea0304527877f139e42220ccc34909b9051eb57956d0d161b343954077804e133a000c0710496565c90c80012449009e03b807500ee01f401340859b1e02445a840299d0a02445cf4027810a0114264802700521f5c3ef87d9091a051c4d8808f172900a60138077010a1c04345870321ae176437d90db0c06011426486c903ae1694014936d218e11340e6946b0f1223c4a4f4029810a16940eb802700ee1c04345870321ae176437d90db0c06011436490ab005206643a19696804f021437d90db1dd21c041288027023e053c264907515c602840fd81ef0b4a099c0ff93fb2112067c0dd875529ed067e24e90af04422c641488c76810b009c042819f002242d20a3c9b11a8d02161998027899201dc013817b008a0c5c11b807500fa0e5411781c906ea051c042824a845f0284117423782f60c5c01384c90dfa01dc4f3823b00ea067c11b423b928a116405042378ea608be2d09074841b138436b41ed8f9e436a0eed3450681009e0cf817b062e0e7c03b8075004d071e1e9842c833f01dc03e40278182132403b8ee91dce422452180452e2a161c3c680a107a610b40cf81dd09220ef484c90a3004e071c24c85f083cb066c03a90d083b310cc1ec829a83a7133c868418184e620fc4b84055a696565c86d90ab215e435c85190df0bbe1b4c02a41778b8a114c2df40798ca601e2025c57d009603fa0adc17b064a05ac1464131822e07c2086c379182903f679287fd1885009e1ed80fb01fa009c0578b4680ff452c0e540658aea12b201cc039021a01dc028817b0736592c032976913f60bc403f4065826201dc01c810d02f6047c10a80648263192403b8039021a05ec08f85af042a0144b2585b904a5043602283210a1a5da42f9868281b70e444de83b880ff192403b811f02ee256411d406580ee01443248015023e0e6cb25858900ca5a6c52b85c50eea4cdc4fd86cb0eb501962cf812280870e04bb940398c92005403b8039008601942cd82bb0ada16fc28c80a100fe10cc06d806d15060f2418680d713620104bff838b008a0e5c3eb40db80ee1ae42a4856d0b3604249eb83310b9a1014251850d090a05ea03fc04300ee019415d80390b3616fc28c86b90142158400a80db0a1a074c46985f700fe48c491e80d7223901fe03b80150072010c03282bb0d72158401683470b3616fc28c80db03a61aa40f283e30ebe15b4086968d008216541c587d1122e2464405883b275e1684199807f0192035c24a410d80ee00b43d08347083201c415d859b0b7e146405083ef0ada19240868333074a267c09194732fe244b438c81ad13020344871410d80ee0aec2cd85bf0a3202840bd80112259) (ReplayFast.packedGroup 6 0x11c541401f82ee0c84191807d03da009c00f84cf06660eb402580bf03d2322467c8c9d165a2f241c581130b2a26ca025c3ad004e0c8c23384692a560704345820b2b86077c62f40478962148ca0f95d100f6059a00fc17706420c8c03e8625005e16a41bb8991075a0e94399899b0096199c011857b0f66009c03e859b099e050441f846b08ba0fc481e80471472157c00f8aab039e156a0bbc07d0b3607b40bb81e5048215e42c4821312e21d043d9883f0d8a09cc01996810afa1194314900480af015c3f181f884271e9c3b982128483133c0ec421392e21a5457a415b82b614ba0f6c07d0f46084c03a90df2b5e07b20f2c02705760792109c2850f4a009c117801d067a61ac37041f98faa391a05fc59b03f2084c3d38773017e0c8c03e81090afa06b437591e4817f1b24120884b2b52220c05f866106f60fac058826104b61e12120c6c90afa092c37586e50db601d434589d121c1084e364821326224c3c3ad8323150d084e2bc85890ed21d9422e85f300465a24191817a83f316d43d287a10c2215f40fc86eb0edd07062cd863700fa0c841918579074a162419986c908ce07041ea84db05a2145c3b480c303f216cc4da80492c9107e62cd86c7006d070636481c10f4660c420b851483831b243b49311261e030c3ad83df0f4e000cbf881c1136907c61a6898a818b164c08a80fb0ade270419780bb2aba1e3c0624137826e436a0f4c01d19b103c6097977101e21592076c0ed0cf50786be589cb2cf507161b182fa821b1f6c12040ad803a38ea01dc03b30c6026a02cc4bf09523aa2020c041021a1e4c3e98059038a0c5418c8ca1004e15b42bd822330da00bc3c6816703c236b45a980ad1b5507862d48689005e009c0aa873b03c2185c30c807d0819078601386f50c3a25b430341c5861a01141c9879b075e0ddc18c8c8c821b04343ed8315193904363ed810c80b30164020410d808201641998bc9165a0c64644879b04a209ec1b9830d0fa61e743c48cf90c9a1ecc2d4888f0cce338c07d856f021a31cc4018c5f139a023c7e88ad703d2209c0e292db13a62cfc09d8eea821b084c97a826f106a20fc40c889b1999010608681e100820c6c18a87db1bf1043602081e10d021e643c98789061a1f6c18d84751c92164444786391c861cec0f88a09021907c6724826304ae2dea0f0c04106321f6c6448ceb06660784671888f0fa633e20f0ca09179102ee4ec889480831e743cc804101761d0c02087890f021e743cc80bb008a0c643cd87d3191902ee05d85a9005e099c31d82ce81771e2405d81e10532009c95992c1003a1c4ca4195cd0c464afc24092a883c315ec01381e1058e066c95140bb8d1e02ec38980272b9a18ec38240418f2607c40fc85a5061a0114c368377062a0ebc05083930082456a0f8c2770e8601bc18a831906661f4c0228c8d0f3607c45048e1684af044412b42778e861e4c1868333008a0b0c1c983af067e0dd453c830304ee616416285d11276456a162c1e127ce4ac2161c31500de0ccc3c981bb03e2045491541f986361e240fc42998c7e055422541f98af6009c0fc8589023e130c65541f9911e112a02cc789128e1f6c3c484710f12112c3c480590ef605541db405984f6009c2b68511062a0c6c3c9879d061a1d0c65482232dfe05542c58ca5258607e430d861925624a64925849f00b1098e1cd86df28f1095e4068894843f45c48c6813922cd03d690d90a308064862029c7b31336289457a845b06d500de14d85870496171c2b2899b09c200dc3d7805315ea17e43134053806e1ebc125829b0b8e266c345856509c613841a4857f08c6605407a84bd0f5e009c9c1805281eb4f5c161403784960a6c2e3899b0d161594270855728ee0d242bf84630a5e009c07a8263148e00dc1918970806f605401b8257058a1dc41d685cf043d098e07a856509c6155ca3b8349053615fc12584630b8e161c2ee93830f4e095c125829b13361a2c013805380a6479491f92c10532098a029c6dd00a61f748f540f584960a6c2e3899b0d16233c2978587004e16a407a869302f605ac1bc86dd0fba01d484c4379a2a6435c06391a086d74ee42fc855f09f20eca1a7d0471dd210248124349a08a408c2048ee684cf1964133431380fa092a0f1c7db0fc636f407c8b7c821b0de462287df021900a666680291911078603e81e307c6009c15983130bde61341f1802706d6078403785a510e10cf64a4802f00dd0c4e1f180270535078e18981e186fe007202cd44310a201620efc1e103be078a0f0c1e124610cc62ac871e864b3ba4866837f1d523744755857f09f223fa16ec4c505b90c5e3ea8ea0806f0d5401b9812855f55dca7582ae86272524c36806e85f70dc472a42f9860e50241da82fa85cf138c16c42dd8af21ae216ac39506ea1182169c2c901c24822147c4c500f9091e1248399048e0d3c0e792f7051d0b3e01386f483d707ac27889b4859b16bc32742c78d72572a136c0e104d90ace21583c281671ac405942a7ab42082a148c1cd199a1f5466841cd839a00e444f4279affe2a0c06b83c884534e2cbf88106819f033c2eb419d8aca01bc0e5819c8193440c8b280c9237d073615381cd008a09e403e82910c324d8c16382288523011437a861f05210a9e0e68279003a066c2a34291a992563ca60822995c6)) (q (ReplayFast.packedGroup 6 0x6c01c8003045e07bc03e82af037601b202ac01b066600fc02280270f36042402a8039000608bc0f7807d0e62039a02ac01b008a1e6c02a803f0359015600d80450f3600fc023986d0d4e04243f2801b0666011401391c723c6034406c916925f24272023c047002a006c1ca804501422b8c0e48803066602a40d8954927d20912023c01b0666005400d803f008e015440180a900420ca202ac055013226c40e640998b4a24ea02ac01b0666026400a801b008a009c0598ab1007e011c02a914b25f20b5405c86a70a621e6c387944b07ee01440ce40b9807e005400d805525ce4be404c8045004e02cc5588a69008e0e5400e87b30af614042d483770cfa088c0aa8709021e01fc19487170e2a0c2c11e80890032083c4bb91010192120488540558132005400d8045004e02cc558805514d200fc0238395003a2bdc02097f109560ea4abc89e5017215ec2d4867d04460554384810f22ba084419440b9804e2bdc53486a70a620a44154870b094a08fc78e835a8133006c017801d004e183c148405580360ccc00d803f008e0074013805501321ee42bd878d091a1ae48a484a506de3a4c0158b9281670074013807d095213ea023c039045e011c0f74099852200745e58cfb165e0e4449e405599ca00fe04c803f165e026402a803f0fa62cc204cc01b004e15b400a8045003a00e428385a300cd00fe02a803e80cf12a437040558036009c1998045002a14042d4802f111e1ce4344867d084a0ca44698ab115a21c34a768246807f006c199805500e2019c01f807480cf011400e8027052207dc25289451585015600d80270ada01bc00a8045003a015401f85a3050a1b8202ac01b008a007400a80270522129404890d122920b54099401b82f6047c013860900360054013807d02f6047c1ce80b300ce0acc2f780990b8a186c3838055096d02662f780270ca20b3410a804680ab0054059817b073a019c03e8027056605ac05c8099129218f430b861b00aa0ec44a3827e813317bc013840b068214bc30b809880cf55849b18067064d02ce0bd802700fa047c2d781d881331554106407b858e0a6a02bc1ad1276443a02ac32b07360cb2023c0032732059c3d84015802a047c0138609008e012e01380390511011e1db8333002900de2bb84db0449005600a817a803700e41db4015802a011c11780c1003a009c00d82dd00fa12a40e3804a8037006c00a8047045e00740e387d318ea1ad401b8b9302e22c4a01bc59506e216ac148401b802a011c060801b006d012e03a9086808f009c02280c10af6088c3c6807d15ed005602280c1003a009c023857b0b4a0054c36878d15ee452c0e5804b091a10b463a90e721ca232c08a86448097030457b80710082012c37c93190b4243ba025c0c10166129445d4047808a03040138047007201f40fb40478182071c01b403f879a025201bc045003a009c8c381f7233601f406b84a521de0a44895809505de069a00fc11502623c92008c3352149002e0018039001600441918321075a007c30682dd0ada0f1c0848a82803f0ccc14d84330072007cbff8a830dde03842768279292213a200fc1090c26140c99d87a68023002c0bd84330782000c01c811f0c12162410a863700aa015c2b08291012203ec44d882d115a114411b83648017002c18f832100e2000c01c830d003e047c1cd8609042a18dc02a8259064e0a4404880a70022053200fca0b001701c40018039061a002c30686c50c12047c00f83ad2fa2264401b8977007e011c09f8c40808f0a5c15884af168100fe70d8e11095e0ac201bc3ad000600e401b8b4101c2045408b84af05622fcc07c8b04803f0574005c071000600e4186800b003e00dc01f800300720f1c90e403f8c6e047c0a2837a806f0144001803906460eb48a582972e6a00dca3395312f661f7459b4037a2965cd401b87dd0aee163447e80ca806f46ac8d380d721ed002e0018039068e00b41f782dd0ada220c1e3829100160c8c19983ad074a51cc97c89b501de06b48b2400b80e2000c01c805700aa03ec048889b105a205c00580e2803f01c40018039061a01bc10d811f0666085431b805500ae5d2c148400383da000c3b0807d003e000c0f6830d007e011c1a783490496161c2bf817b073a0c9c03b846708b6157c0258dd100a6149401b404b804e012c02ac9a30fc608e2025c24b08ce0c3c22d834f0692009c03a90d70dba07144a1805726ee01542834047807e000c0f6807d075a01dc12584692e2900fe00181ed00fa092c013803f00960c8ca95807b0e5e01dc2338047061e06943728c5e80f70eb4025c1ed000601f403b8027030200cc397401f803e2a6400f8027000607b402580c080ab0c3c1a4824b004e1e2486b86dd0649007e013800303da01f4125807708d25c541d6801e80970ccc00f404788ce03aa00fc271081e1cba001c047004e007c0f6807d0096000c03d8055013101ee138840f0af9015653183448007007c0f6832300fa1e241f994d507ea572c2dc800303560152025c07d003e07b43c4804b064654aca6a95cb00ab01d402a404b803e011c01383f3099e0fd42dc846700060f7c6e88970808f007c1fa80032b9607b402384330f121e9cabc94eb0441011ea74801f80fa166c0f6817706460c8400f84330b12085419983ad0af24dd4084870f07ca) (q (ReplayFast.packedGroup 6 0x2a414d40658012166c66a401f802a166c004833d0e4201bc08f8585003e3a8c6198b41173238441c881650fb620d475288670d8a29946ea401f80ca007a033c4af0d56478200fc59b001201bc00f86c50a0e04244bb811f025e005434c8bab095e15fc8d540658b360024037801f0d8a141c19e8721023e019461d8bfd15163022032c0090b3601bc00f86c50a0e25dc2a185d30cce0cf439083912ad618bc41a881910ce028c0328dcf14ca3832032c59b00de20fc62d401f802a166c2a180090ba6199c037811f008e0b243f986af0c5e0e4400f80d1107e2442004c0150afe002200cc6d30fb900262cd80ab023e006403280092fa2025403380cb064204bc10d921c819702acbe8811f0a86153493f80cb00d2487428d821b0b1a040c8a581048197166c08f91dd027204f490e807f21a102560048065003203f43ea80eb01565f4408f8c39173e376c08a839130e203e40be80cb00ea0252075c59b0156047c081812f16824872004c019023e002436280eb01fa059c3628789020204cc0aa41018d8a0c5a075c0190012019403380eb022a02c42cd811f0ecd03ae05583230d8a047c5e180db01f6477403492e70a35036e58887d51629002603280190f12002408080db077220d440c80eb026639ec00b8dd28203002403280db021200643c4810102321f748ee411993ae2c8a080c39102022164c388ccd0a721aac02d410199121f544eb802b1b99002603280db0032040400480668203036c1dc8835103203ac09881c32f7a374a075c109172e26ec5ad40db8212047c5e18a8d23b9002603280190b0a17f408a80b1072220d441c8819101600243af80db04061aac5d28c89023226cc75b40098b36047c0a68009025e1f3c07540098156166c08f839306421ebc3d585ed0c8200243ad843f126d019609f84af00ca2cb2065c59b0a9e1534bd98677079a14ec309815880cb04fc00c8067095e01942fe883510320ce42a681010a76032c1b48c88820304fc055801900ce12bc03285fd106a206405883390f12047c08c810103865ef47bd94e71912023462f80210182030c6cd86b52345046641f86c518be1f74051406586721e24055811f162201945e1815d020200bc3628721023232220aec56f015603ec26b814b0b0a0dc444c8bc70176322441387210646230c17087ab08fe28ba032c11f162202ac2a7854d2fa2179429d97a5188e199c6448ab70e42019209fc339003202ac08f80fd027e0574be8816682bb047c09f8b0b178605745fc86c502cf1f5461c415d8156047c3ea811918721c84017413f827e2c920aac7d5173d04fe05583b9106a206425f854d0faa04c4be880cb0a76076a098c3b9106a20643c4802b1d4220fc3628d490b6e374a07ec789023e30d45cd8115077220d440c80fd02663a7207ec11f186a0e4405585850a861534be88eab2f7a09acc394019823e006407e81311d5230d45cd8391141207d474e87d31912223c7554131867212fc3ed811f186e2e741dc8835103204c474f8133838600aa098cb9d0a9a04c4bd98dd901ee223c12140fd803203f2098c369002e032c74140fd81fa1f6c66d40fd8b36047c7548c350ec604fc08a8041008e4874178927e8033166c08f813302621d7c3c087ff003233dc020927f05e2487408a8bc880c306c4401401980ce047c2a7854d067200646228baf0bfa04541c880db040620d441b84811d6a206440497b30cee01844db4019867202ac1c9859b0aa615440aa80fd04f60c744e9879b03fe120c00c83892e79055608a821901b503f6644811f0a9e1534588818b0fa62f0c62397b301fa19da098c133023e04c45e4833900ce17f408a8835106e2064404815501b612040dc41558b360b243b180d7175e32241b4973901963ad2098c133023e04c409f8c45022a02c43e7814d8b36047c1c7413f8ec64aea098c1330262166c1c880db00b60b243b1853901ae2ebcc388c888267166c08f84af0d5604cc2fe80b101b620e43af880b092a0f8c21f81968267166c09887ff256d04c695d859b023e1d8c3b68c0d1626035c5ff80f9026604c41df875723b904c62cd9221032e04c48d541338b3604440cb92b723ba04c6309950a8227166c3be410f823e4be207ec83f2725019e2bf84a90b3601d403394e921a103ae10e84c52439039e2bf919c81b30ebc05540d781560e4c2cd811f0aa60eec227827b06e60c741df94d9144e0eba068c25f13bd032e262893281931dc45d7883f2c5a358205fc59b05f102e619c8a828167009c27f40a98b36047c03f40998006235204bc01512e102562cd811f23ba4344a86921c80c314d4179405580061ec2023c04701fa1f6c00a80e0808f04bc3c0922a807f005419c401f80c2229200dc12f0f02005416482d301c2006c2859222803704bc3c082c905a6038413680d9244500560138015003601141ca80470af20ccc00f8375034e26640e4880312ca553c13e82db012e09140c487e1052a1ae420982b7054a07843c08330803f011c2bc80270d72006c0238045002a007c03e8295007e01541ca809925ce0ccc1348027225611dc0cc832930261c5428992dd085e4be48a5878130da067200fc01b008a0ccc01f8027003e00ec1148af6803f006c0228055013206ec023986d00de0ccc0138a83003e0a1413c84ed012a5db42744099807e) (ReplayFast.packedGroup 6 0x1140288333109218dc1de8039052201ac0779089231a036409e90e280d7002400986370002011414880390376015c20d9799066621241de864108020e54401834b2f42018e12880b680af0024009863700720004022833306720ef430480db229101461999728808b002401680130c6e00e4199806d084e107ca338609068e007c03588032e56021201ac6a300ce2ce48aa402d8012004c31b80a900d20a4401c899d01b2007a009c001002600b400a803507463a241578333268a1b3c25d806f27b2061c38e8403157500d601680130802000401a80450666507c1ef805100ae0f9403a81d280af00240008045074e06ec19984010af21624424956100ae029440182cd00121dcc1a18aa080af5584000941f008a015cc29934f0135015e40184890e56051c4c340518026100401a8001008a0ccc0dd81f1300201442c3805700c6025406598531006030c0cf40cb800200d40098045066606ec200980103e201442c3805700c6611204ac3bd3089015e004812b1472158c2d98437099d01460048001066616242bc83bd0bc1011602e83332f6900d603e806c805b004c017879f01521b140168615035a121a016c009005e1ccc30483770af60502009c7af0f6200041998013025e572c18994eb029201b2009c00106661ebc3d8807d002601b40ee94eb0a42092a009d41f0a4e238c125400180021ddc3d78401002a004c13a807d0c9e185430c85c70e2204243e78a608027002400087770f5e00b4094801508021eac19983930c6e19044b58057042a162430680510a9600d402284170eb60bd40de9311052203a411d801280af002400087770f5e00b403484270c6e190420087ab0836171cbcc812912d615942ac80450eb6179c2d4945514c25f54b5787cf00ad01161b9879b02860fa2016c0150a5e00b420d86ce800300241998045012a15e431b85af0b120a3c486806d015253ac03780af022a428c07a986b000102be5e687d5179102560578015012902be199804501422b8c401819128e21244036409580120ccc02280951006007c072806d2e5601f404286090bce109c0c6408580de0a440658115012245c40578b4f0faa0212072c0a901b70a4406cc09101af2cb43ea8b3081970a4404880da803f44440659105003e44d409d9074819704e489a401f803e4b9a04ac333012a03dc054806f0d46019c8aa818503420ee441a881911360a42054d7d103ad02560048333008a01b4038806b0b5200bc30497d10d8a5f5439f82a328aa12741289527012a16841c897092d19025688287dd0117454c369915680d701bc351806722aa068408a911080cf26c4148404580120e4c8ae80a9007218dc23d806b00fe0254022880300ce09441d5808b017e16a4350865d28aa093a05fc291016f1a8c4d89155034212d40d7408b836a06dc115812d12d605440ba4067801201140358587015218dc23d803922ba0e4cb0f966903e2022c21e80b70abe06d44ca404580fe02a401c8067008a060c055c55b3001011600480a90072019c03f80c314c2159c47085930c6e215c04f809106720444128804504de058c32085e701dd01ae03f80090c120854054863700720efc51a80ab00d6228499c40a980120efc1c9828102fe0254054821507be0aca054c0270152133a055c0090c1211ec1df809507c2004c14840a9804e0e4c19983bf00ce0a040bf915d012a02a453080ab013e01d4052908921325f4407d83da81570024199806702fe0efc1c9828122ba02540548a6101560b3455385c3036e1702055d15d07261ebc02282ff136902a6004890d2b5e1ebc0c68349049625ac4d040a581de01d48444045801202541df83930f621ebc0c6896b008a0a041a489a10495011600487af05fe02540c6896b109a0bdc3d883ab008a1aa41c9863707120a6c1258587259e45740448355049e147c4c386d31ebd02561c984010f621ebc2fc82f70712092a033c3bf0a7a040c052406581de468a00fc009042a01f48a5842703665cd2004c59b0156150c00485d3002a007c03280950152141c1908977021215fc05f8067269a59d40c640bf8b36002400a8cea815315fc04a859b00120cf4037854f015202fc065883f0212140c9c98664815315fc054801f002a166c2a180090ba60cf4055811f26220b7c07289d1053601fc97c8307075a1a7a065c0a9002a166c004806f0a9a02fc41f87830196035cbd985830ca64b0a06bc0a9012a02ac00f8393002a166c2a180090ba60cf42f9806f06ee154c2a889770eb247c48e487170ace0eb4bed40cb817e02542cd80090a9a1f3c06597b312ee47a205fc57f01520254055801f072600542cd8009023e0ce405f8169047621c44a740cb802a166c00480750b0601f432990e0817f00542cd8009023e030406185670be2039a054c59b00120cf4a418623012a150c2e985f30e261d64984863b002a1ffc055801f0726047c2a6857f0536163405492dd023a048c03e85670be20f3419c80e68153044c2cd8009067a02542a185d30be61c4c3ac863b0afe520c311829b01524c2400a87ff0156007c08f83ad021e02fc2b385f1234502a604a80ab003e0e4c00a859b001201bc1bb85430ba60cf408f85530aa21534bf582f10a7a05fc06c97b3112d025600f859b00120cf403780ab0d8a035c39d857f290618ec98486230daa)))) (q (q (ReplayFast.packedGroup 6 0x27600a85fe812b005459c408580021e02025c04b18bd01ce2bd863480d715ecb36401d803a30d2034c0151791019e00a8b2c80cb00546574063802a338a028c01d1d39011600e8d4c807b00745cd4039803a3aa201ac57b125500b600a8272804f20fc14e401f802a546200cc0150ca5004e2f981928023009c0d1400b8baa02f2003c5b10b6a0f4420a875701d90006199800900020c841918003007218dc19c80072fa2004c28382910016035c2b980910022006400f862f06a21b9467c401f9c2a28746ed40198b26387c41392db275e425464a401197922f3404885730cda387c007c82d115a548c5e0400b822e04545dc400780120004191810900260c8409780030c6e00e400c83ad2ffe001c03782910016038408b86e504a9002e0048001064604240018637075a5ffc01c800b0db61bac3728011244e06b42f591b0801704243ee91ac800f00240058001064604240098321025e000c31b80190b0e0e941d483ad00721ecc2d4802f0e66199c3d28023003e001c007938b30ba0fe4125861f28fe09240168431042e31ca016c4d1026d007e004958709ce022200cc00900260004001863706460c848a580190f6615ec2d4802f06ee1ccc1d68667074a561c2738023011100660048019003e000400186370522004c03792f928ce0c8409780392a22086c077806521ca024404f40198012000400f8883002601bc0058003084e4be431b946706460424190812f007219e4a88821b00ce445487b801922a5007e004801300de002c0008003083a4be431b9467064204bc01c8125041e03bc033826505a9002e0048001000618dc01c833900260c8c19082150c120ccc084806f025e02e400587a307ee065a009c009005a007c000832300260424001863706420ccc01a82d928fe0b9c2ab855901e611cc0508ac70a5e44143d0802f00cd00d6004800107520eb41998035003e0e5400980030c6e00e41918321007a5e64028852f0aca03c4a0f97250ab20924a23930f14260112028c009007a00041d483ad066600d4016801f072a0c8c0098109000618dc01c87a10f4626d4017824b128a56041538067220900f6004800107520eb4199802d003e0e5419180130212000c31b803906420fbc1f68051007a1e844da802f2fe22514148854500af26c4882405190920ef49a382490da2511c35e403d8012000400183ef07520eb41998035003e0e541918013021218dc01c8321017207ac510852d0836105453785570ab203cc55587a708e6073c81e80a1057900d600f83950002000c01c832106660eb4b9492f904d21e540e889b50492404c297402d80020c8c00981ac803f0ccc28f8009018200040018039018618dc190801f077a468c04f803d10ad007e0048001000600e406183230026042431b91a3013e215c04890ef28ce02e40048001000618dc19180390186468c04f8857012243bc05082ed02360c8400f852f0a5601cc3d087a30aae15641d683a9074a2afc4298a7303e6027200fc001000600e406183230026042420e91a3075a5ffc36d8986802700240008003042a004ca1486870f4210542da40138012136c10a857700020c8c0018069155216b43d080bc8003002400080132fa20ccc00f802d006a18dcbcf80090c6e030410a8027014900d60048013042a009c00f8001005a06ec061833301825f4426783bd00d216b42118a61052203bc04f908901220b02016c009003e004c19980c1042a009cbe8802d0c6e00d434380c3083a106c03681b3052203bc24891a3013e00f604890ee806b004cbe8806f0012004c10a8027003e030c016863706660304be88001052203bc10d9173043e238404f80f72746512444d402d801200d200fc009002608540138333000200b49c588492fe2007c425818f020a01b200fc80300265f4400f402d9006004cbe8802d007a007e00486370142019c00f403d801200b401ac013042a009c19997d1000201f40c7890d015e01b4309850309fa0d041fa803d01e900b60168009002600040dd86110666507c10a8027121a063c16887450eae1ebc2d985ad291e1dcc3db8349134100b60048013000206ec4018395042a009c19997d10c6e01a405085b10b5a1d142108a7f03a202fc12897a08027002401687b1002618dc01c805101520424744899d1e7a55ec19983730e8e51cc219849d052202bc01a8803153a147c06080c304a2468c04f8987092613aa028c009005a1ebc3d880130c6e0004028806d0666507cc2e806280a3004c02b80510072000419997292e5603bc10f40578012004c31b880301420e5402880390666015c4cf8251017d015e028802d0f5e1ec437385f900ae018e19d806c80af00242dc8333002618dc40180a100a200e4000971725f20a4402b80630331015e1ca930f049d0146004802d29321ebc3d880130c6e00e400087b30b520ccc1bb86c50e7e01448a594672f8a1eb403580850d42197411a8009002618dc01687af2932000419987b10e7e01448a594670b521b14be287ad00d60214b94803900ad021600483770af61ecc2f3877309ce0d5c149406b8d8a0a7a02bc26f0ab62a12028c06d07f6507c022c3e1049500b6004801300720004320802d008a01440dd805708365e64509806b0b5200bc1bb86c50bce19743cf856515560e9c1ca80aa80d7002401680010026) (q (ReplayFast.packedGroup 6 0x2dc001857901b20004145968100261d046e8808100aa1eac22e86170259004e2bc80d9051e001428880b7013200042bc968101b2014c41f8001006600b407f4005800a000400980b7008620fc02b89490c4a1b14084862100d6009437286db0dd601ba035c16700ea4264c3f910480af010c009883f000a02dc00089490c4a1b1401282610742097409f80ef162e15bc03a850e804b00140008949002602dc021883f00061b14312810900fa00b4c004013800a00044a480430d8a004c01286250fc6042405080db02a2015a012c00500022524021816300ee179c1f680350d0a1b140358a130a66595c2d9815a8027001402186c50002004c07780db015a009407580350cce039c027c3690095009600980050002252402187b90ff6247407386c501de0d9c06d809300021894081856b015a10d42ca811b02c601dc0a58b0f0096209c33992db119a17f426a84d901ea013c01280968027001402180011292189436280130cce1b3401a87d702b232943388d21162e1d742ca808d086a052c587856f09aa541a009c005000202a4002804302c601dc00089490f6615ec04f80350d0a179c0358139009e1564009409f800a000405f8e2d1292010c31281630d8a348404981090c42028404f40bf800a00044a4808d0ab2138427180bf002705ec00280011292010c0b180770bce0fb43628625006a1a1450987730a5e042c2d3812714b605b431081750026030c3d440bf800a010c0b180011292189436281090c4202843eb809fa216442408e9454811b0014021816300ee00044a48625011a275c02785e7012e2f443a780d6812f179c36287b30af600040a780ed0212188405089b1017e442a027c3ed009d02360008ca480df47a48f3967523c9010e002800d8002025a002c00500de003402180390b2a045c070837106660574058839113725a0c41a829110320b74a7397bd1ef6016407480ef011a131c010809e817b0ccc0ae405b8faa3ab2021c7d519f500361db800580b6252406880c901ba010c447856d00ee001c06f80e30e721d2c2bd87b3029e136c076865b0f8e2534b15810f02720a341f68005001a02f4ac3856505fa25ea071c0350fc6044a06fc30101e2036c077836301220e1402587f10cce00d40a040438602037406880c9008600d4333808b01e2036c1b1804a811700d4333830102f2022c02584a106c622bc15f883102ad029e3f180da808700fc0a0937d01c6055c4168819102e221c06f80a702260a340218170822738f40788e330e9e34a2021c3630085038e74f80fd1d161d3c6ac40dd82ee2df2064c0dd0fc6032206ec2dd00b220fc0a08b7d1a5201d41b6808f088e03dc0b082aa81930b7402c883f0282034407880e900ea0d8406480e3011e0382064c0f105ba205440b88191116010c08c819501fa03242b780e081a3043401c80f101e6165c058838301a220fc16e814100b2131a068c0f100725b8c41a881901b65b9c070408b8fc638ca03ccc37185a2f6c3a78b1280b715ec199805b093a00fc35c883f0262044a02dc3330b52199c02d803902260384079862f016217f406d8839107e0b7440b80e900ea023c06e405b8666022c41f813105ba20fc199802f0e4216a4333807900b62e745898b1707221664058825f098d016e0688d4f17b635642fe86ab00b615bc07d899710690346047836d04be050c068813d1785050e74f813d80ea03ec22340d184be0db404780d1066e05ca098cea5175a310c6af839101a1022e2d4802f0be6199c19983770f6615ec0b1817d02860e5401380a126fa04c4a2a810f0b96196c0e8813d01165fc4024896101da0ab426d94a32ee223f41e4408b83a20e5412783590612022a0becea5175a310c3178e928287030c0a18333085a03048d141798fc628f20a2c075028a30b4589815d02f2009c5ed414580ea066c0a2417986da097c1a94145822a0e541dc814510720c3440b880326fa038c128825f075e0ddc0a341778fc603820bac5a72b0e0a1a025cf532b56128200ac26104ba012a009c0150025032600a80c88013002410a4037801200da0b8c0150d8500a600a802880a700240294059802a01620b5c0150b0105a600481a882cf005435f4165802a10420b1c0090c11057600a84f282b3005418840ab802a02aa043c009010d055600a8474811300240444151802a1f720a6c0150c15052600a81a0828f00542724143802a05e20a0c0150cd504fe00a84c0827b002451c4139801227e209bc015139d04ce00a92d882630054151412f801213e2027c009009d04b600486b6825700544e84129802a4efa092c0092c91048e00a9598823f00249dc411d802a4c3a08dc01514d5046600a8e20822f00547624113802a3af2087c0150d41041600a86a2820700547214101802a2e9207ec0151d6903d600a8c1481e7005462240f1802a394a077c015191103b6004855e81d7005469340e9802a3582073c01516f5039600a8b1081c300545d740c3802a030a06dc01519990366004858881af005400083871621032e04787e31a51031600a83ed0c32184412040bf802a197c35e40bd8012136ca1497610a5502e609496e080f3005400480010c22136c2b6900500f102de0048636815f005434e40ab8af60b2a015c0c5005502a600a8478814b00544c340478002011a04fc0150ad1) (ReplayFast.packedGroup 6 0x9c01c803a804f000c019800d004e131401683730666008474494070026007436a844f0f3606449b5823104663b22013c02d066600cc00680211d12501c01c800300660034010899d005a0ccc7449407006a00dc0174021800a00b4199888f016e00f401f802102920414013403f8002004c060801e807b00b457180a108f600e651b8191003900de055801d2906113a01ac005002616840a48105222641e409d91368067000c0008005005a004c01980750666006600c809d21ad0036001800100ea004c02090bd05720032019c033111e00fa019c2dd133a004c0168333006a5fc40194035805a0ccc16e899d0026041c9c58033ae2a0eb4018c0010026007e02096208027000c0028033005a00d4018914b006e5a940018031006e004c01c802d003e4cbc2fd89732f29009e2d09154803f0014019803100fa004c00f802d00720dcc03982dd28ce4be401383ad11060e948bf92dd1769009e0028001005a1acca0285a1004e147a01cc031002600b401b80228063000c009803915d2000c002807d0062004c01680330b520ddc039874b290602dc2e1810f004e089c0609467045900e60168013010a1c4c019803900fe1b5201cc003261100c6001802d00260214389802300624c2436a4031805a004c011808500660174a86847d12e5008e00196350071004e019803d00fe000c0028013005a00cc01e801d07260eecabf86a72c6a15ec3d985a906ee042433385f305420a0c182830b075a52ec02f8129037e008c018823d023e04cc22e806904a606b456e4013800a00b4019803d003a010c1dd807d00121314213841d008a16a43338013161a30cc5fe804f1851004e0008005006601c4016804104fe0eb428e8012808b0014001815c8027004c0724043806601fa01ec07d007a171c20e856c807b01f4019803d007e183420e84d2807f0014001803302b900f6001807d005a02e401e86a707760484016831d06e611f4b5294d8807b000c03e802d0b5218342f9841d0a5e159409087152d4a1d644b98faf0f3500e600186a72afe0ddc3a44035805e0572019c3330059006e26d85770036126c17482e30111006e17582e5011100560208000801b437400c879721ad001600280710029001601e8005006600340af801b098a036c31780350cce1aa401f80c102de16a401c8094807f057c0bd8005007a006c26280db0066003404880b121de00f400d8005098a036c01a86a902be08ec052401b80020034058815f0082010c01f918b02f60eb457b80090006057c00680b102f60eb401e8005008a4594084899d063a0b7400d403f807a02dc01f4045800a00cc07d80628087010c05b803c80870004001815f001a030402080050066059406d8945012218bc899866702f60eb41d485a92602051c1b683912d05005601e8005006600343188014807b000c0028033001a057c25480750c62036c2bc803d1096010c00c800121a61e4403d90d48087000c0af800d007a212cbf880c1006601d4002863101b605ec024801900023ba486b87910f2e437c86e8a3b0496116c09788e2807b01d400680b1091d00e60af8060806b00cc00680b10b2e25e424b832f116e20f4ab54033800a019a016c02d00060432016c0650fbe0002015c3ef0cf500a67d583ad1fe500960248f06803b000c1048046802f1f9c0004013800200a418c80ee801b07a4002c7db0001000e3c48001800a0004001800d0f720ccc0098c37173a0ee401588351d3e20644478dd901f2005c0518e83107e353a009c003001a16a43338333000200745898013107e009c6168bef0ae6024427740138002000c199801d01e6004c05b8078803b004c05b8001003a275c667401d8026000c00685a90cce0004070862f002b02dc06d4013800a163c000805906fe004c08a80b1212a3d3c41b853f1269004e002837f0006000419980f30d56004c002851100ea4ab4a7490da8027000c00683330b5215ec0028001018659d409581450626119c06c400d801a000c00080bc801b0004006805b007100360028593212a20e440580b1001a087424b80b705210036000816b001a0dc43558116801b00040b58005212a20d440c8f530522001484a8837101204543e780b703a9000e00083b70002058c0098015001a1f8c155800306da34a441f808a80070054009849d0002000c180401580020372006c88f0002004c24e83010fc636f40f183690007000c0a080cb022600342234003800220fc01a80031c65004e24e800101e203841c28363002603f444780df01de20fc26280f9028203a403a808f088d004e00080f101c20d8c00280bb0e42191c31c837d02aa0504414400d898a01d2001c667009500060098003000232940018005001a004c00a801d014200043eb86c5004a374469e866706ba012c58f40258c420424882401d886a1b1400085a713ba1c843108109057e15ac7c08134802b004c0008ca68027004c00686c5000a1f8c07780150b4e27743908051004a013400e40258fc6004c006801513ba014436280ef09ee001200ac0250fc6004c0228093002a003436280ef070a1fc401e40258006029a009c003014e1f8c000817b001a1b14077835f0006004c05080251ba2199c0258066804b26c408481512209004e00686c501de0d7c00285a713ba00d43908667009a012c0804003801a))) (q (ReplayFast.packedGroup 5 0x44d2006c00d001200b40058013075a212457b400d8012001c009802d05ae09e2004c005005a0ccc006800917850036002802d0666001c00d8ae327d2028400583bd002600341d68201002e2bb415a80fb0dc6039200dc57901b1006600580210059003e07d8afe801b0004002802d0666001c00980cf01f61f6c072400b805a003c1ba800d0726001c199801f075a002400a84c514d2006400d82e305e211ecb6c85c70b62136c2d680c50015006e002800d005a007c0048015000e0ccc2628019128a0eb418e80132ffe006c84c8aff000a03e45db401b800a001c0668bb715fe03e48b34019805a007c1d6800d001200542628a690666003c1ba80070026093400d80192e2a009c8ae80d32ffd007e0168333001e0dd41c9801f075e200c01f8003000a00b4b5785a90179007e004800c801f00342bb802d001e0eb406c801d8002001401683330026010485e8075098a02842d09134801f00140168333001a15dc00783a901b2005426280a10b420066009800d000e0f2453497151e46006c8ae401580060004002802d0666004c03a8018801f000c002802d072626bc05e400d805a0ccc000802d0726001c009800d001e005418e89733022007c0fd9852802f0004003804123a1005600a8017001e0eb4016400f800200140068bc3005a0e4c011800f00520c3400e856f004a01d45db87270316224c2218bc509aa04440154029800600140008bc3001e001c01689af002a1a9c39191d680471e6c016400d805a00343cd8001000a00545e18007005a003c00e856f176e1c9c0c5889308862f1426a81110aba008c8f54025800e004c84c401d800a2bfa006c015005a00341d68017800a2f0c00391d1001f0014546400d800a000c00a815d005a001c3b589730bf60c740f3827b06e6004c2d4873b03fa003400789d32c421cb4041809a801f00b41f38028801b000c1c9945b004a528a003c02d066600b4003801d000a03dc016800d016e2bfc0348bbf001e005c33385a91799003e0028573113602440074027800a004c01690752e2a081c2d0400d801a001c29e80010006010403a8013005a428c85e8123015e435a003c003000a00340848013005a001c01380751dce053405e4027800a000c0168007001a042430982dd092200bc3ab97f1004e0004009802d14d20eb40208f4b1db6031c787402f800600042b68013005a1a1c059802f263600ce02080b4805f0014001802d004f05340ae400780060034084856d0c264d14343849b0c4648ec00186130212512c32a862d0b6a001c27a815302d10036019800d005a0c74010c33300390036019800d005a0ccc0108e89280e) (q (ReplayFast.packedGroup 3 0x55bc1de86868007000c00c800d005a0ccc005884901824e2cbf8849b0092081404340018006003400380190b5a0024009802d00020044002864b001d0046001800d0032136c00385ad0012161c0058001000a004409284150d190016016800d0032136c004800b08b200741d682d9049100060028001005a0ccc061822723461f6c09b400f80660002006c005005a0ccc5e18005005a0ccc00683ad002a02dc00b800f005a0ccc00391c1019a034c8b389452209005e002802d0666001c009800f21310036000802d0666002c003801300da010485e8075016e0ef44248030801300040048013001a010485e927f01aa) (ReplayFast.packedGroup 0 0x5a001c00583330012003400c85ad0b6217e4001800108d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37640 : (runProg 6 (evenMask 217) (s37640,get4 s37640 0) p37640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h20 h44 h63 h64 h72 h76 h78 h80 h84 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37640 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z6524,(R u1 Z18 1)⟩,⟨Z1137,Z4364,Z7335,Z1137⟩,⟨Z1821,Z5245,Z1821,Z1821⟩,⟨Z2575,Z5666,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3596,Z6732,(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R Z4560 u103 103),Z7710,(R u93 Z1292 93)⟩,⟨Z1983,(R (R (R Z5344 u20 20) u84 84) u103 103),Z1983,Z1983⟩,⟨Z2764,(R Z5792 u103 103),Z2764,Z2764⟩⟩,⟨⟨Z495,Z3848,Z6908,Z495⟩,⟨Z1407,(R Z5058 u78 78),Z1407,Z1407⟩,⟨Z2180,(R Z5423 u103 103),Z2180,Z2180⟩,⟨Z2882,Z6036,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4223 u103 103),Z7105,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),(R Z5148 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),(R Z5543 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3048 u127 127),(R (R Z6205 u44 44) u108 108),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z6572,Z35⟩,⟨Z1167,Z4434,Z7373,Z1167⟩,⟨Z1856,Z5271,Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z5702,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3651,Z6771,(R (R Z297 u72 72) u78 78)⟩,⟨Z1332,Z4607,(R (R Z7752 u44 44) u108 108),Z1332⟩,⟨Z2032,(R (R Z5361 u20 20) u84 84),Z2032,Z2032⟩,⟨Z2783,(R Z5821 u103 103),Z2783,Z2783⟩⟩,⟨⟨Z554,(R Z4123 u78 78),Z6956,Z554⟩,⟨Z1446,(R (R (R Z5078 u20 20) u78 78) u84 84),Z1446,Z1446⟩,⟨Z2229,(R Z5456 u103 103),Z2229,Z2229⟩,⟨Z2946,(R (R Z6074 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z927,(R (R Z4262 u20 20) u84 84),(R (R Z7152 u44 44) u108 108),Z927⟩,⟨(R u64 Z1624 64),(R Z5172 u78 78),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2435,Z5581,Z2435,Z2435⟩,⟨Z3082,Z6354,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z6620,(R u65 Z69 65)⟩,⟨Z1193,Z4478,(R (R Z7547 u44 44) u108 108),Z1193⟩,⟨Z1925,Z5299,Z1925,Z1925⟩,⟨Z2662,Z5733,Z2662,Z2662⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3715,Z6834,(R (R Z350 u72 72) u103 103)⟩,⟨Z1356,(R Z4644 u103 103),(R (R Z7820 u44 44) u108 108),Z1356⟩,⟨(R u8 Z2050 8),(R (R Z5379 u20 20) u84 84),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2836 u103 103),Z5864,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4155 u78 78),Z6996,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R Z5098 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5476,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2984,Z6114,Z2984,Z2984⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4298 u20 20) u84 84),(R (R Z7231 u44 44) u108 108),(R Z986 u84 84)⟩,⟨Z1712,(R (R (R Z5200 u20 20) u84 84) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z5608,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3183 u61 61),(R (R Z6424 u44 44) u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3543,Z6692,(R u65 Z118 65)⟩,⟨(R u8 Z1221 8),(R Z4523 u103 103),(R (R Z7660 u44 44) u108 108),(R u8 Z1221 8)⟩,⟨Z1956,(R (R Z5324 u20 20) u84 84),Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z5762 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3763,Z6870,(R (R u8 Z378 8) u16 16)⟩,⟨Z1388,Z4687,Z1388,Z1388⟩,⟨(R u109 Z2121 109),(R (R Z5398 u20 20) u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2853,Z5994,Z2853,Z2853⟩⟩,⟨⟨(R Z745 u16 16),(R Z4184 u78 78),Z7041,(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5123 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z5503,Z2329,Z2329⟩,⟨(R u63 Z3000 63),Z6148,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨Z1111,Z4334,Z7268,Z1111⟩,⟨Z1763,Z5224,Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z5634,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6472,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,Z6538,(R u65 Z22 65)⟩,⟨Z1143,Z4386,Z7341,Z1143⟩,⟨Z1828,Z5252,Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z5670,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R (R Z6741 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1307,Z4575,(R (R Z7715 u44 44) u108 108),Z1307⟩,⟨Z1990,(R (R Z5348 u20 20) u84 84),Z1990,Z1990⟩,⟨Z2771,Z5797,Z2771,Z2771⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3868,Z6912,(R (R Z508 u76 76) u78 78)⟩,⟨Z1411,(R Z5064 u78 78),Z1411,Z1411⟩,⟨(R Z2185 u108 108),Z5433,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2889,Z6052,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4234,Z7116,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5157 u78 78) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2384 45),(R Z5551 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3052,Z6238,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,Z6582,(R u1 Z41 1)⟩,⟨Z1173,Z4442,(R (R Z7379 u44 44) u108 108),Z1173⟩,⟨(R Z1865 u108 108),Z5279,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2626,Z5711,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z302 8),Z3671,Z6777,(R u8 Z302 8)⟩,⟨Z1337,Z4612,(R (R Z7776 u44 44) u108 108),Z1337⟩,⟨(R u8 Z2037 8),(R (R Z5366 u20 20) u84 84),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2787,(R Z5832 u103 103),Z2787,Z2787⟩⟩,⟨⟨Z558,(R Z4131 u78 78),Z6971,Z558⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R (R Z5082 u20 20) u78 78) u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R Z2236 u108 108),Z5461,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2965,Z6081,Z2965,Z2965⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4272 u20 20) u84 84),Z7177,(R Z932 u84 84)⟩,⟨(R u80 Z1644 80),(R Z5178 u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5588,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3100 u128 128),(R (R Z6374 u44 44) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R (R Z6634 u44 44) u108 108),Z88⟩,⟨Z1197,Z4487,(R (R Z7590 u44 44) u108 108),Z1197⟩,⟨Z1937,Z5310,Z1937,Z1937⟩,⟨Z2671,Z5739,Z2671,Z2671⟩⟩,⟨⟨(R u8 Z356 8),Z3721,Z6846,(R u8 Z356 8)⟩,⟨Z1360,Z4658,Z7833,Z1360⟩,⟨Z2070,(R (R Z5384 u20 20) u84 84),Z2070,Z2070⟩,⟨Z2840,Z5954,Z2840,Z2840⟩⟩,⟨⟨Z618,(R Z4163 u78 78),(R (R Z7009 u44 44) u108 108),Z618⟩,⟨(R u93 Z1490 93),(R Z5104 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),(R Z5481 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2988,Z6124,Z2988,Z2988⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4304 u20 20) u84 84),Z7236,(R u93 Z1070 93)⟩,⟨Z1735,(R (R Z5204 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z5615,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3207 u128 128),Z6434,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,Z6714,(R u65 Z128 65)⟩,⟨Z1236,Z4531,(R (R Z7668 u44 44) u108 108),Z1236⟩,⟨Z1963,(R (R Z5330 u20 20) u84 84),Z1963,Z1963⟩,⟨Z2736,Z5770,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z434 65),Z3794,Z6890,(R u65 Z434 65)⟩,⟨Z1392,Z4700,Z1392,Z1392⟩,⟨Z2136,(R (R Z5403 u20 20) u84 84),Z2136,Z2136⟩,⟨(R u64 Z2857 64),(R (R Z6004 u44 44) u108 108),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z750,Z4196,Z7050,Z750⟩,⟨(R u29 Z1506 29),(R Z5129 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),Z5511,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u63 Z3011 63),Z6160,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z1119,(R Z4340 u103 103),(R (R Z7274 u44 44) u108 108),Z1119⟩,⟨Z1789,Z5228,Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z5644,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u64 Z3276 64),Z6480,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,Z6548,(R u65 Z26 65)⟩,⟨Z1147,Z4399,(R (R Z7346 u44 44) u108 108),Z1147⟩,⟨Z1837,Z5258,Z1837,Z1837⟩,⟨(R u49 Z2590 49),(R Z5681 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3632,Z6752,(R u8 Z262 8)⟩,⟨Z1316,Z4584,(R (R Z7734 u44 44) u108 108),Z1316⟩,⟨Z1998,(R (R Z5353 u20 20) u84 84),Z1998,Z1998⟩,⟨Z2775,Z5803,Z2775,Z2775⟩⟩,⟨⟨Z512,Z3879,(R (R Z6925 u44 44) u108 108),Z512⟩,⟨Z1417,(R Z5069 u78 78),Z1417,Z1417⟩,⟨Z2189,Z5437,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6060,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4242,Z7124,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5161 u78 78),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5559 u103 103),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u64 Z3057 64),(R (R Z6266 u44 44) u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,Z6592,(R u1 Z45 1)⟩,⟨Z1179,Z4450,(R (R Z7505 u44 44) u108 108),Z1179⟩,⟨(R Z1869 u108 108),(R Z5285 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2649,Z5719,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z309 8),Z3680,Z6818,(R u8 Z309 8)⟩,⟨Z1345,(R Z4623 u103 103),(R (R Z7780 u44 44) u108 108),Z1345⟩,⟨Z2041,(R (R Z5370 u20 20) u84 84),Z2041,Z2041⟩,⟨(R u63 Z2801 63),Z5844,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4140 u78 78),Z6980,(R Z562 u76 76)⟩,⟨(R u29 Z1469 29),(R (R (R Z5086 u20 20) u78 78) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2240 u108 108),Z5466,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2972,Z6088,Z2972,Z2972⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4282 u20 20) u84 84) u103 103),Z7184,(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5188 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z5598,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6404,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R (R Z6648 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1201,Z4498,(R (R Z7614 u44 44) u108 108),Z1201⟩,⟨Z1946,(R (R Z5316 u20 20) u84 84),Z1946,Z1946⟩,⟨(R Z2678 u84 84),Z5745,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u8 Z363 8),Z3737,(R (R Z6856 u44 44) u108 108),(R u8 Z363 8)⟩,⟨Z1370,Z4663,Z1370,Z1370⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5388 u20 20) u84 84),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2844,Z5962,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4174 u78 78),Z7014,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5113 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R Z5486 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2992,Z6132,Z2992,Z2992⟩⟩,⟨⟨(R u93 Z1083 93),Z4316,(R (R Z7241 u44 44) u108 108),(R u93 Z1083 93)⟩,⟨Z1753,Z5211,Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z5620,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6454,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨Z141,Z3574,Z6722,Z141⟩,⟨(R (R Z1252 u72 72) u84 84),Z4540,Z7673,(R (R Z1252 u72 72) u84 84)⟩,⟨Z1970,(R (R Z5335 u20 20) u84 84),Z1970,Z1970⟩,⟨Z2750,Z5780,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3811,Z6895,(R u65 Z447 65)⟩,⟨Z1396,Z4711,Z1396,Z1396⟩,⟨(R Z2158 u44 44),(R (R Z5408 u20 20) u84 84),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2867,Z6014,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z759 80),Z4206,(R (R Z7061 u44 44) u108 108),(R u80 Z759 80)⟩,⟨(R u29 Z1510 29),(R Z5135 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z5521,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3029,Z6184,Z3029,Z3029⟩⟩,⟨⟨Z1125,Z4347,Z7288,Z1125⟩,⟨Z1811,Z5233,Z1811,Z1811⟩,⟨(R u113 Z2552 113),Z5650,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u64 Z3280 64),Z6496,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3397,Z6556,(R u65 Z30 65)⟩,⟨Z1155,Z4415,(R (R Z7355 u44 44) u108 108),Z1155⟩,⟨Z1848,Z5266,Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z5693,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,Z3641,(R (R Z6757 u44 44) u108 108),Z292⟩,⟨Z1327,Z4595,Z7746,Z1327⟩,⟨Z2002,(R (R Z5357 u20 20) u84 84),Z2002,Z2002⟩,⟨Z2779,Z5811,Z2779,Z2779⟩⟩,⟨⟨Z531,Z3885,Z6946,Z531⟩,⟨(R u12 Z1429 12),(R (R (R Z5074 u20 20) u78 78) u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R Z2212 u44 44),Z5445,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2933 113),Z6068,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4254 u20 20) u84 84),(R (R Z7138 u44 44) u108 108),(R Z906 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5166 u78 78) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z5564 u103 103),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u64 Z3065 64),Z6278,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,Z6608,(R u65 Z65 65)⟩,⟨Z1184,Z4458,(R (R Z7532 u44 44) u108 108),Z1184⟩,⟨(R u109 Z1906 109),(R Z5290 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2653 u20 20),(R Z5726 u103 103),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z343,Z3691,Z6830,Z343⟩,⟨Z1349,(R Z4639 u103 103),(R (R Z7800 u44 44) u108 108),Z1349⟩,⟨(R u8 Z2046 8),(R (R Z5375 u20 20) u84 84),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2817,Z5853,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z568 12),(R Z4147 u78 78),Z6990,(R u12 Z568 12)⟩,⟨(R u29 Z1477 29),(R Z5092 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z5471,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2978,Z6096,Z2978,Z2978⟩⟩,⟨⟨Z981,(R (R Z4293 u20 20) u84 84),(R (R Z7220 u44 44) u108 108),Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5196 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z5602,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3158,Z6414,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3533,Z6668,(R u1 Z104 1)⟩,⟨(R u8 Z1209 8),Z4514,Z7644,(R u8 Z1209 8)⟩,⟨Z1950,(R (R Z5320 u20 20) u84 84),Z1950,Z1950⟩,⟨(R u113 Z2708 113),(R Z5753 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3756,(R (R Z6864 u44 44) u108 108),(R u8 Z372 8)⟩,⟨Z1382,Z4679,Z1382,Z1382⟩,⟨(R u45 Z2089 45),(R (R (R Z5393 u20 20) u84 84) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u64 Z2848 64),Z5984,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4179 u78 78),(R (R Z7019 u44 44) u108 108),(R Z694 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5118 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z5491,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2996,Z6140,Z2996,Z2996⟩⟩,⟨⟨Z1096,Z4326,(R (R Z7250 u44 44) u108 108),Z1096⟩,⟨Z1759,Z5218,Z1759,Z1759⟩,⟨(R u49 Z2523 49),(R Z5629 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z6462,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3591,Z6726,(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1260 29),Z4547,Z7695,(R u29 Z1260 29)⟩,⟨Z1974,(R (R Z5340 u20 20) u84 84),Z1974,Z1974⟩,⟨Z2757,Z5786,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z471 12),Z3823,Z6903,(R u12 Z471 12)⟩,⟨Z1403,Z4722,Z1403,Z1403⟩,⟨Z2170,(R (R Z5413 u20 20) u84 84),Z2170,Z2170⟩,⟨Z2873,Z6024,Z2873,Z2873⟩⟩,⟨⟨(R u80 Z813 80),Z4215,(R (R Z7088 u44 44) u108 108),(R u80 Z813 80)⟩,⟨(R u93 Z1531 93),(R Z5142 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),(R Z5534 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3041,Z6192,Z3041,Z3041⟩⟩,⟨⟨Z1132,Z4359,Z7321,Z1132⟩,⟨Z1815,(R Z5239 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z5659,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u64 Z3284 64),Z6512,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z6528,(R u65 Z19 65)⟩,⟨Z1139,Z4370,(R (R Z7336 u44 44) u108 108),Z1139⟩,⟨Z1822,Z5248,Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z5667,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,Z6736,(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z4563,(R (R Z7712 u44 44) u108 108),(R u93 Z1293 93)⟩,⟨Z1984,(R (R Z5345 u20 20) u84 84),Z1984,Z1984⟩,⟨Z2768,(R Z5793 u103 103),Z2768,Z2768⟩⟩,⟨⟨Z505,Z3854,Z6909,Z505⟩,⟨Z1408,(R Z5059 u78 78),Z1408,Z1408⟩,⟨Z2182,Z5424,Z2182,Z2182⟩,⟨Z2885,Z6046,Z2885,Z2885⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4226,Z7107,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5149 u78 78) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2381 u78 78),Z5545,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3049,(R (R Z6206 u44 44) u108 108),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3436,(R (R Z6574 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1169,Z4436,Z7375,Z1169⟩,⟨Z1857,Z5273,Z1857,Z1857⟩,⟨(R u113 Z2615 113),Z5708,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3652,(R (R Z6772 u44 44) u108 108),(R Z298 u78 78)⟩,⟨Z1333,Z4608,(R (R Z7769 u44 44) u108 108),Z1333⟩,⟨Z2033,(R (R Z5363 u20 20) u84 84),Z2033,Z2033⟩,⟨Z2784,(R Z5824 u103 103),Z2784,Z2784⟩⟩,⟨⟨Z555,(R (R (R Z4126 u20 20) u78 78) u84 84),Z6962,Z555⟩,⟨Z1452,(R (R (R Z5079 u20 20) u78 78) u84 84),Z1452,Z1452⟩,⟨Z2230,Z5457,Z2230,Z2230⟩,⟨Z2958,(R (R Z6076 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨Z928,(R (R Z4266 u20 20) u84 84),(R (R Z7154 u44 44) u108 108),Z928⟩,⟨(R Z1627 u16 16),(R Z5173 u78 78),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5582,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3087,Z6356,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,Z6624,(R u65 Z70 65)⟩,⟨Z1194,Z4479,(R (R Z7548 u44 44) u108 108),Z1194⟩,⟨Z1928,Z5300,Z1928,Z1928⟩,⟨Z2665,Z5734,Z2665,Z2665⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3716,Z6837,(R (R Z351 u72 72) u103 103)⟩,⟨Z1357,Z4651,(R (R Z7821 u44 44) u108 108),Z1357⟩,⟨Z2051,(R (R Z5380 u20 20) u84 84),Z2051,Z2051⟩,⟨(R (R Z2837 u103 103) u127 127),Z5866,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4156 u78 78),(R (R Z7002 u44 44) u108 108),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1487 93),(R Z5099 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z5477,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,Z6118,Z2985,Z2985⟩⟩,⟨⟨Z988,(R (R Z4299 u20 20) u84 84),Z7232,Z988⟩,⟨Z1723,(R (R Z5201 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z5610,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3202,Z6428,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,Z6696,(R u65 Z125 65)⟩,⟨(R Z1223 u20 20),(R Z4524 u103 103),Z7661,(R Z1223 u20 20)⟩,⟨Z1960,(R (R Z5325 u20 20) u84 84),Z1960,Z1960⟩,⟨(R u113 Z2726 113),(R Z5764 u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3765,Z6884,(R (R u8 Z379 8) u16 16)⟩,⟨Z1389,Z4694,Z1389,Z1389⟩,⟨(R u109 Z2122 109),(R (R Z5399 u20 20) u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2854 64),Z5996,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4190 u20 20) u84 84),Z7042,(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5124 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),Z5504,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 Z3005 63),Z6150,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨Z1114,Z4335,Z7269,Z1114⟩,⟨Z1765,Z5225,Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z5635,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z6474,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,Z6540,(R u65 Z23 65)⟩,⟨Z1144,Z4388,Z7343,Z1144⟩,⟨Z1830,Z5254,Z1830,Z1830⟩,⟨(R u49 Z2587 49),(R Z5672 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,Z3617,Z6743,Z244⟩,⟨Z1309,Z4576,(R (R Z7716 u44 44) u108 108),Z1309⟩,⟨Z1994,(R (R Z5349 u20 20) u84 84),Z1994,Z1994⟩,⟨Z2772,Z5799,Z2772,Z2772⟩⟩,⟨⟨(R Z509 u76 76),Z3875,Z6913,(R Z509 u76 76)⟩,⟨Z1412,(R (R Z5065 u78 78) u103 103),Z1412,Z1412⟩,⟨(R Z2186 u108 108),Z5434,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2890 u128 128),Z6054,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4238,Z7120,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5158 u78 78),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5552,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u64 Z3053 64),Z6248,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,Z6584,(R u1 Z42 1)⟩,⟨Z1175,Z4443,(R (R Z7381 u44 44) u108 108),Z1175⟩,⟨(R Z1866 u108 108),Z5281,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2628,Z5713,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z303 8),Z3672,(R (R Z6799 u44 44) u108 108),(R u8 Z303 8)⟩,⟨Z1342,Z4614,(R (R Z7777 u44 44) u108 108),Z1342⟩,⟨Z2038,(R (R Z5367 u20 20) u84 84),Z2038,Z2038⟩,⟨(R u63 Z2795 63),(R Z5833 u103 103),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4132 u78 78),Z6974,(R Z559 u76 76)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R (R Z5083 u20 20) u78 78) u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R Z2237 u108 108),Z5462,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2968,Z6082,Z2968,Z2968⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4276 u20 20) u84 84),Z7180,(R Z933 u84 84)⟩,⟨(R u80 Z1646 80),(R Z5179 u78 78),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2490 49),Z5589,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6382,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R (R Z6636 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z1198,Z4490,Z7595,Z1198⟩,⟨Z1940,(R (R Z5313 u20 20) u84 84),Z1940,Z1940⟩,⟨Z2675,Z5740,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z357 8),Z3724,Z6848,(R u8 Z357 8)⟩,⟨Z1362,Z4659,Z1362,Z1362⟩,⟨Z2073,(R (R Z5385 u20 20) u84 84),Z2073,Z2073⟩,⟨Z2841,Z5956,Z2841,Z2841⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4167 u78 78),Z7010,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5106 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),(R Z5482 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2989,Z6126,Z2989,Z2989⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4306 u20 20) u84 84),Z7238,(R u93 Z1076 93)⟩,⟨Z1736,(R (R Z5205 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R Z5617 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3208 u128 128),Z6436,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3569,Z6717,(R u65 Z129 65)⟩,⟨Z1242,Z4537,(R (R Z7669 u44 44) u108 108),Z1242⟩,⟨Z1966,(R (R Z5331 u20 20) u84 84),Z1966,Z1966⟩,⟨Z2744,Z5772,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z440 65),Z3795,Z6892,(R u65 Z440 65)⟩,⟨Z1393,Z4702,Z1393,Z1393⟩,⟨Z2144,(R (R Z5404 u20 20) u84 84),Z2144,Z2144⟩,⟨(R u64 Z2858 64),Z6006,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4198,Z7055,(R u80 Z755 80)⟩,⟨(R u29 Z1507 29),(R (R Z5130 u78 78) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z5512,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 Z3012 63),Z6164,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z1121,Z4342,(R (R Z7275 u44 44) u108 108),Z1121⟩,⟨Z1791,Z5229,Z1791,Z1791⟩,⟨(R u113 Z2549 113),Z5645,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u64 Z3277 64),Z6486,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3392,Z6550,(R u65 Z27 65)⟩,⟨Z1148,Z4402,Z7348,Z1148⟩,⟨(R Z1840 u44 44),(R Z5260 u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2591 49),(R Z5683 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3633,Z6753,(R u8 Z263 8)⟩,⟨Z1321,(R Z4591 u103 103),Z7739,Z1321⟩,⟨Z1999,(R (R Z5354 u20 20) u84 84),Z1999,Z1999⟩,⟨Z2776,Z5804,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z518 12),Z3880,Z6927,(R u12 Z518 12)⟩,⟨(R u12 Z1419 12),(R Z5070 u78 78),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2209,Z5439,Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z6062,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4243,Z7126,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5162 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),(R Z5560 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3059 64),(R (R Z6268 u44 44) u108 108),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,Z6596,(R u65 Z62 65)⟩,⟨Z1180,Z4454,(R (R Z7515 u44 44) u108 108),Z1180⟩,⟨(R Z1870 u108 108),(R Z5286 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2650 u20 20),Z5722,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u8 Z310 8),Z3682,Z6821,(R u8 Z310 8)⟩,⟨Z1346,(R Z4627 u103 103),(R (R Z7797 u44 44) u108 108),Z1346⟩,⟨(R u8 Z2043 8),(R (R Z5371 u20 20) u84 84),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u63 Z2804 63),Z5845,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4142 u78 78),Z6984,(R Z563 u76 76)⟩,⟨(R u29 Z1470 29),(R Z5088 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z5467,Z2241,Z2241⟩,⟨Z2973,Z6090,Z2973,Z2973⟩⟩,⟨⟨Z962,(R (R (R Z4284 u20 20) u84 84) u103 103),Z7204,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5193 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),Z5599,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6408,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,Z6656,(R u1 Z101 1)⟩,⟨Z1203,Z4499,Z7635,Z1203⟩,⟨Z1947,(R (R Z5317 u20 20) u84 84),Z1947,Z1947⟩,⟨(R Z2679 u84 84),Z5747,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u8 Z365 8),Z3738,Z6857,(R u8 Z365 8)⟩,⟨Z1375,Z4664,Z1375,Z1375⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R (R Z5390 u20 20) u84 84) u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u64 Z2845 64),Z5964,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4175 u78 78),(R (R Z7016 u44 44) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5115 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z5488,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2993,Z6134,Z2993,Z2993⟩⟩,⟨⟨(R u93 Z1088 93),Z4318,Z7242,(R u93 Z1088 93)⟩,⟨Z1754,Z5212,Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R Z5625 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6456,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3575,Z6723,(R u12 (R u8 Z146 8) 12)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4542,Z7674,(R (R Z1253 u72 72) u84 84)⟩,⟨Z1971,(R (R Z5336 u20 20) u84 84),Z1971,Z1971⟩,⟨Z2753,Z5781,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z452 65),Z3813,Z6896,(R u65 Z452 65)⟩,⟨Z1400,Z4714,Z1400,Z1400⟩,⟨(R Z2159 u44 44),(R (R Z5409 u20 20) u84 84),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2869,Z6016,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z760 80),Z4207,Z7064,(R u80 Z760 80)⟩,⟨(R u93 Z1527 93),(R Z5139 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z5522,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3033,Z6186,Z3033,Z3033⟩⟩,⟨⟨Z1127,Z4350,Z7309,Z1127⟩,⟨(R Z1812 u103 103),Z5235,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),Z5653,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u64 Z3281 64),(R (R Z6506 u44 44) u108 108),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3422,Z6560,(R u65 Z31 65)⟩,⟨Z1158,Z4416,(R (R Z7363 u44 44) u108 108),Z1158⟩,⟨Z1850,Z5268,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z5694,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3642,Z6759,(R (R Z294 u72 72) u78 78)⟩,⟨Z1328,Z4599,(R (R Z7748 u44 44) u108 108),Z1328⟩,⟨Z2003,(R (R Z5358 u20 20) u84 84),Z2003,Z2003⟩,⟨Z2780,Z5814,Z2780,Z2780⟩⟩,⟨⟨Z538,Z3886,Z6950,Z538⟩,⟨(R u12 Z1432 12),(R (R (R Z5075 u20 20) u78 78) u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2213 u44 44),Z5448,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u113 Z2934 113),Z6070,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4256 u20 20) u84 84),(R (R Z7145 u44 44) u108 108),(R Z907 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z5168 u78 78) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z5568,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3067,Z6282,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,Z6612,(R u65 Z66 65)⟩,⟨Z1186,Z4462,Z7533,Z1186⟩,⟨(R u109 Z1917 109),Z5292,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2654 u20 20),(R Z5728 u103 103),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z347 u72 72),Z3707,Z6831,(R Z347 u72 72)⟩,⟨Z1353,(R Z4640 u103 103),(R (R Z7801 u44 44) u108 108),Z1353⟩,⟨Z2047,(R (R Z5376 u20 20) u84 84),Z2047,Z2047⟩,⟨Z2820,Z5854,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z573 12),(R Z4151 u78 78),Z6992,(R u12 Z573 12)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5093 u78 78),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2302 45),(R Z5473 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2979,Z6102,Z2979,Z2979⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4294 u20 20) u84 84),Z7227,(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5197 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z5604,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3169 64),Z6416,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,Z6674,(R u65 Z115 65)⟩,⟨(R u8 Z1211 8),Z4515,(R (R Z7645 u44 44) u108 108),(R u8 Z1211 8)⟩,⟨Z1951,(R (R Z5321 u20 20) u84 84),Z1951,Z1951⟩,⟨(R u113 Z2713 113),Z5754,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3758,(R (R Z6865 u44 44) u108 108),(R (R u8 Z374 8) u16 16)⟩,⟨Z1383,Z4682,Z1383,Z1383⟩,⟨(R u109 Z2110 109),(R (R (R Z5394 u20 20) u84 84) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2849 64),Z5986,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4180 u78 78),(R (R Z7020 u44 44) u108 108),(R Z695 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5119 u78 78) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z5492,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2997,(R (R Z6142 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z1101,Z4327,(R (R Z7258 u44 44) u108 108),Z1101⟩,⟨Z1760,Z5219,Z1760,Z1760⟩,⟨(R u49 Z2524 49),(R Z5630 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6464,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3593,Z6727,(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1281 93),Z4555,(R (R Z7698 u44 44) u108 108),(R u93 Z1281 93)⟩,⟨Z1975,(R (R Z5341 u20 20) u84 84),Z1975,Z1975⟩,⟨Z2759,(R Z5789 u103 103),Z2759,Z2759⟩⟩,⟨⟨(R u12 Z472 12),Z3824,Z6904,(R u12 Z472 12)⟩,⟨Z1404,Z4723,Z1404,Z1404⟩,⟨Z2171,(R (R Z5415 u20 20) u84 84),Z2171,Z2171⟩,⟨Z2876,Z6030,Z2876,Z2876⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4216,Z7095,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),(R Z5144 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z5539,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3045,Z6194,Z3045,Z3045⟩⟩,⟨⟨Z1133,Z4360,Z7328,Z1133⟩,⟨(R Z1817 u103 103),Z5240,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z5660,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u64 Z3290 64),Z6516,(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z6534,(R u65 Z20 65)⟩,⟨Z1140,Z4374,Z7337,Z1140⟩,⟨Z1824,Z5249,Z1824,Z1824⟩,⟨(R u49 Z2577 49),Z5668,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,Z6737,(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),Z4567,(R (R Z7713 u44 44) u108 108),(R u93 Z1299 93)⟩,⟨Z1987,(R (R Z5346 u20 20) u84 84),Z1987,Z1987⟩,⟨Z2769,(R Z5794 u103 103),Z2769,Z2769⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3861,(R (R Z6910 u44 44) u108 108),(R (R Z506 u76 76) u78 78)⟩,⟨Z1409,(R Z5061 u78 78),Z1409,Z1409⟩,⟨(R Z2183 u108 108),Z5429,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2887 u128 128),Z6048,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4227,Z7110,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5150 u78 78),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2382,Z5547,Z2382,Z2382⟩,⟨(R Z3050 u127 127),(R (R Z6208 u44 44) u108 108),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,(R (R Z6576 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1170,(R Z4438 u103 103),(R (R Z7377 u44 44) u108 108),Z1170⟩,⟨Z1860,Z5275,Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R Z5709 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3653,Z6773,(R (R Z299 u72 72) u78 78)⟩,⟨Z1335,Z4610,Z7770,Z1335⟩,⟨(R u8 Z2034 8),(R (R Z5364 u20 20) u84 84),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2785,(R Z5825 u103 103),Z2785,Z2785⟩⟩,⟨⟨Z556,(R (R (R Z4128 u20 20) u78 78) u84 84),(R (R Z6964 u44 44) u108 108),Z556⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R (R Z5080 u20 20) u78 78) u84 84) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2231,Z5458,Z2231,Z2231⟩,⟨Z2959,Z6078,Z2959,Z2959⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4268 u20 20) u84 84),(R (R Z7156 u44 44) u108 108),(R Z930 u84 84)⟩,⟨(R u80 Z1638 80),(R Z5174 u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2470 80),Z5584,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3093,Z6362,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R (R Z6630 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1195,(R Z4483 u103 103),(R (R Z7571 u44 44) u108 108),Z1195⟩,⟨Z1931,Z5307,Z1931,Z1931⟩,⟨Z2666,Z5735,Z2666,Z2666⟩⟩,⟨⟨(R Z352 u103 103),Z3718,Z6840,(R Z352 u103 103)⟩,⟨Z1358,Z4654,(R (R Z7825 u44 44) u108 108),Z1358⟩,⟨Z2067,(R (R (R Z5382 u20 20) u84 84) u103 103),Z2067,Z2067⟩,⟨(R (R Z2838 u103 103) u127 127),Z5869,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z4159 u78 78) u103 103),Z7003,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R Z5100 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z5478,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2986,Z6120,Z2986,Z2986⟩⟩,⟨⟨Z1042,(R (R Z4300 u20 20) u84 84),Z7234,Z1042⟩,⟨Z1730,(R (R Z5202 u20 20) u84 84),Z1730,Z1730⟩,⟨(R u113 Z2512 113),Z5611,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3205 u128 128),Z6430,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,Z6704,(R u65 Z126 65)⟩,⟨Z1229,Z4526,Z7663,Z1229⟩,⟨Z1961,(R (R Z5328 u20 20) u84 84),Z1961,Z1961⟩,⟨Z2731,(R Z5765 u103 103),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),Z3767,Z6885,(R u1 Z408 1)⟩,⟨Z1390,Z4696,Z1390,Z1390⟩,⟨(R u109 Z2128 109),(R (R Z5400 u20 20) u84 84),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2855 64),Z5998,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4194,Z7045,(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5125 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z5506,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u63 Z3006 63),Z6154,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z1116,Z4336,(R (R Z7272 u44 44) u108 108),Z1116⟩,⟨Z1770,Z5226,Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z5636,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z6476,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R (R Z6542 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1145,(R Z4392 u103 103),Z7344,Z1145⟩,⟨Z1831,Z5255,Z1831,Z1831⟩,⟨(R u49 Z2588 49),Z5674,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3619,Z6745,Z247⟩,⟨Z1310,Z4579,Z7728,Z1310⟩,⟨Z1995,(R (R Z5350 u20 20) u84 84),Z1995,Z1995⟩,⟨Z2773,Z5800,Z2773,Z2773⟩⟩,⟨⟨(R Z510 u78 78),Z3876,Z6914,(R Z510 u78 78)⟩,⟨Z1413,(R Z5067 u78 78),Z1413,Z1413⟩,⟨Z2187,(R Z5435 u103 103),Z2187,Z2187⟩,⟨(R Z2891 u128 128),Z6056,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4239,(R (R Z7121 u44 44) u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5159 u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z5553,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3054,Z6250,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,Z6586,(R u1 Z43 1)⟩,⟨Z1177,Z4446,Z7384,Z1177⟩,⟨Z1867,Z5282,Z1867,Z1867⟩,⟨Z2642,(R Z5717 u103 103),Z2642,Z2642⟩⟩,⟨⟨(R u8 Z305 8),Z3675,Z6810,(R u8 Z305 8)⟩,⟨Z1343,Z4615,(R (R Z7778 u44 44) u108 108),Z1343⟩,⟨(R u8 Z2039 8),(R (R Z5368 u20 20) u84 84),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u63 Z2796 63),(R Z5835 u103 103),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4134 u78 78),(R (R Z6975 u44 44) u108 108),(R Z560 u76 76)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R (R Z5084 u20 20) u78 78) u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R Z2238 u108 108),Z5464,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2969,Z6084,Z2969,Z2969⟩⟩,⟨⟨Z936,(R (R Z4277 u20 20) u84 84),(R (R Z7181 u44 44) u108 108),Z936⟩,⟨(R u80 Z1649 80),(R Z5180 u78 78),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2492 49),Z5591,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3102 u108 108),Z6384,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R (R Z6640 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1199,Z4491,(R (R Z7598 u44 44) u108 108),Z1199⟩,⟨Z1943,(R (R Z5314 u20 20) u84 84),Z1943,Z1943⟩,⟨(R Z2676 u84 84),Z5743,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u8 Z359 8),Z3733,(R (R Z6849 u44 44) u108 108),(R u8 Z359 8)⟩,⟨Z1368,Z4660,Z1368,Z1368⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5386 u20 20) u84 84),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u64 Z2842 64),Z5958,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4170 u78 78),Z7012,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z5107 u78 78) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),(R Z5484 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2990,Z6128,Z2990,Z2990⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4308 u20 20) u84 84),Z7239,(R u93 Z1077 93)⟩,⟨Z1749,(R (R Z5206 u20 20) u84 84),Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z5618,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3209,Z6440,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3570,Z6719,(R u65 Z130 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4538,(R (R Z7670 u44 44) u108 108),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1967,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1967,Z1967⟩,⟨Z2748,Z5775,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z441 65),Z3799,Z6893,(R u65 Z441 65)⟩,⟨Z1394,Z4704,Z1394,Z1394⟩,⟨Z2156,(R (R Z5405 u20 20) u84 84),Z2156,Z2156⟩,⟨Z2859,Z6008,Z2859,Z2859⟩⟩,⟨⟨(R u80 Z756 80),Z4202,Z7056,(R u80 Z756 80)⟩,⟨(R u29 Z1508 29),(R Z5131 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),Z5517,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u63 Z3018 63),Z6170,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z1122,Z4343,(R (R Z7276 u44 44) u108 108),Z1122⟩,⟨Z1799,Z5231,Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z5647,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u64 Z3278 64),Z6488,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3393,Z6552,(R u65 Z28 65)⟩,⟨Z1149,Z4410,Z7349,Z1149⟩,⟨Z1845,Z5264,Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R Z5685 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3635,Z6755,Z267⟩,⟨Z1322,(R Z4592 u103 103),(R (R Z7741 u44 44) u108 108),Z1322⟩,⟨Z2000,(R (R (R Z5355 u20 20) u84 84) u103 103),Z2000,Z2000⟩,⟨Z2777,Z5807,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z519 12),Z3881,Z6928,(R u12 Z519 12)⟩,⟨(R u12 Z1423 12),(R Z5071 u78 78),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2210 u44 44),Z5441,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2927 113),Z6064,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z883,Z4246,Z7129,Z883⟩,⟨(R u93 Z1581 93),(R Z5163 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z5562 u103 103),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3061,Z6270,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R (R Z6602 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1181,Z4455,Z7520,Z1181⟩,⟨(R u45 Z1873 45),(R Z5288 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2651 u20 20),Z5723,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z320,Z3684,(R (R Z6822 u44 44) u108 108),Z320⟩,⟨Z1347,(R Z4635 u103 103),(R (R Z7798 u44 44) u108 108),Z1347⟩,⟨Z2044,(R (R Z5373 u20 20) u84 84),Z2044,Z2044⟩,⟨(R u63 Z2807 63),Z5847,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z564,(R Z4143 u78 78),(R (R Z6985 u44 44) u108 108),Z564⟩,⟨(R u29 Z1473 29),(R Z5090 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z5469,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2975,Z6092,Z2975,Z2975⟩⟩,⟨⟨Z979,(R (R Z4286 u20 20) u84 84),(R (R Z7208 u44 44) u108 108),Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5194 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2499 49),(R Z5600 u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6410,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3527,Z6660,(R u1 Z102 1)⟩,⟨(R u8 Z1204 8),Z4502,(R (R Z7636 u44 44) u108 108),(R u8 Z1204 8)⟩,⟨Z1948,(R (R Z5318 u20 20) u84 84),Z1948,Z1948⟩,⟨(R Z2680 u84 84),Z5748,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u8 Z366 8),Z3739,Z6861,(R u8 Z366 8)⟩,⟨Z1380,Z4666,Z1380,Z1380⟩,⟨Z2083,(R (R (R Z5391 u20 20) u84 84) u103 103),Z2083,Z2083⟩,⟨Z2846,Z5968,Z2846,Z2846⟩⟩,⟨⟨(R Z692 u16 16),(R Z4176 u78 78),(R (R Z7017 u44 44) u108 108),(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5116 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z5489,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2994,Z6136,Z2994,Z2994⟩⟩,⟨⟨Z1091,Z4320,Z7243,Z1091⟩,⟨Z1755,Z5213,Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z5626 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6458,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3579,(R (R Z6724 u44 44) u108 108),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1254,Z4543,Z7678,Z1254⟩,⟨Z1972,(R (R Z5337 u20 20) u84 84),Z1972,Z1972⟩,⟨Z2754,Z5783,Z2754,Z2754⟩⟩,⟨⟨Z455,Z3816,Z6897,Z455⟩,⟨Z1401,Z4715,Z1401,Z1401⟩,⟨Z2161,(R (R Z5410 u20 20) u84 84),Z2161,Z2161⟩,⟨Z2870,Z6018,Z2870,Z2870⟩⟩,⟨⟨Z767,Z4210,Z7066,Z767⟩,⟨(R u93 Z1528 93),(R (R Z5140 u78 78) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),(R Z5524 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3034,Z6188,Z3034,Z3034⟩⟩,⟨⟨Z1128,Z4356,(R (R Z7313 u44 44) u108 108),Z1128⟩,⟨(R Z1813 u103 103),Z5236,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2554 113),Z5654,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u64 Z3282 64),(R (R Z6508 u44 44) u108 108),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3432,Z6564,(R u65 Z32 65)⟩,⟨Z1160,Z4422,(R (R Z7370 u44 44) u108 108),Z1160⟩,⟨Z1851,(R Z5269 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z5695,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3644,Z6761,(R (R Z295 u72 72) u78 78)⟩,⟨Z1329,Z4602,(R (R Z7749 u44 44) u108 108),Z1329⟩,⟨Z2030,(R (R Z5359 u20 20) u84 84),Z2030,Z2030⟩,⟨Z2781,(R Z5819 u103 103),Z2781,Z2781⟩⟩,⟨⟨Z550,Z3888,(R (R Z6952 u44 44) u108 108),Z550⟩,⟨Z1440,(R (R (R Z5076 u20 20) u78 78) u84 84),Z1440,Z1440⟩,⟨(R Z2214 u44 44),Z5454,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2939 113),Z6072,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z908,(R (R Z4258 u20 20) u84 84),Z7148,Z908⟩,⟨(R u93 Z1593 93),(R (R Z5169 u78 78) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),Z5573,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3070 64),Z6286,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,Z6614,(R u65 Z67 65)⟩,⟨Z1187,Z4463,(R (R Z7539 u44 44) u108 108),Z1187⟩,⟨(R Z1920 u103 103),Z5295,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2659,(R Z5729 u103 103),Z2659,Z2659⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3708,(R (R Z6832 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1354,(R Z4642 u103 103),(R (R Z7818 u44 44) u108 108),Z1354⟩,⟨(R u8 Z2048 8),(R (R Z5377 u20 20) u84 84),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2834 u103 103) u127 127),Z5857,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4152 u78 78),Z6993,(R u12 Z579 12)⟩,⟨(R u93 Z1484 93),(R Z5096 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z5474,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2982,Z6106,Z2982,Z2982⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4295 u20 20) u84 84),Z7228,(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5198 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z5605,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3171 64),Z6418,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,Z6676,(R u65 Z116 65)⟩,⟨(R u8 Z1215 8),Z4518,Z7652,(R u8 Z1215 8)⟩,⟨Z1953,(R (R Z5322 u20 20) u84 84),Z1953,Z1953⟩,⟨(R u113 Z2714 113),Z5755,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3759,(R (R Z6866 u44 44) u108 108),(R (R u8 Z375 8) u16 16)⟩,⟨Z1384,Z4683,Z1384,Z1384⟩,⟨(R u109 Z2115 109),(R (R (R Z5395 u20 20) u84 84) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2851 64),Z5990,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z696,(R Z4182 u78 78),Z7028,Z696⟩,⟨Z1500,(R Z5121 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z5495,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2998,(R (R Z6144 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z1107,Z4330,(R (R Z7265 u44 44) u108 108),Z1107⟩,⟨Z1761,Z5220,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z5632,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 (R u63 Z3270 63) 64),(R (R Z6466 u44 44) u108 108),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3594,Z6729,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1286 93),Z4556,Z7703,(R u93 Z1286 93)⟩,⟨Z1976,(R (R Z5342 u20 20) u84 84),Z1976,Z1976⟩,⟨Z2762,(R Z5790 u103 103),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z475 12),Z3830,Z6905,(R u12 Z475 12)⟩,⟨Z1405,Z4724,Z1405,Z1405⟩,⟨Z2172,Z5418,Z2172,Z2172⟩,⟨Z2878,Z6032,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4218,Z7096,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1535 93),(R Z5145 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),Z5540,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3046 u127 127),Z6196,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z1134,Z4362,Z7330,Z1134⟩,⟨Z1818,Z5241,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z5663,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3318,Z6518,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3328,Z6536,(R u65 Z21 65)⟩,⟨Z1142,Z4378,Z7339,Z1142⟩,⟨Z1825,(R Z5250 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2578 49),Z5669,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,Z6740,(R u65 Z233 65)⟩,⟨Z1304,Z4568,(R (R Z7714 u44 44) u108 108),Z1304⟩,⟨Z1989,(R (R Z5347 u20 20) u84 84),Z1989,Z1989⟩,⟨Z2770,Z5796,Z2770,Z2770⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3866,Z6911,(R (R Z507 u76 76) u78 78)⟩,⟨Z1410,(R Z5062 u78 78),Z1410,Z1410⟩,⟨(R Z2184 u108 108),Z5432,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2888 u128 128),Z6050,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4231,(R (R Z7111 u44 44) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5151 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z5549,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3051 u127 127),Z6210,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,Z6580,(R u1 Z39 1)⟩,⟨Z1172,(R Z4439 u103 103),(R (R Z7378 u44 44) u108 108),Z1172⟩,⟨Z1863,(R Z5277 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z5710,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3656,Z6774,Z300⟩,⟨Z1336,Z4611,Z7774,Z1336⟩,⟨Z2036,(R (R (R Z5365 u20 20) u84 84) u103 103),Z2036,Z2036⟩,⟨Z2786,(R Z5828 u103 103),Z2786,Z2786⟩⟩,⟨⟨Z557,(R Z4130 u78 78),Z6966,Z557⟩,⟨(R Z1462 u76 76),(R (R (R Z5081 u20 20) u78 78) u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2235,Z5460,Z2235,Z2235⟩,⟨Z2962,Z6080,Z2962,Z2962⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4270 u20 20) u84 84),Z7176,(R Z931 u84 84)⟩,⟨(R u80 Z1640 80),(R Z5176 u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2476 80),Z5587,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6366,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3495,(R (R Z6632 u44 44) u108 108),Z87⟩,⟨Z1196,Z4486,(R (R Z7581 u44 44) u108 108),Z1196⟩,⟨Z1936,Z5308,Z1936,Z1936⟩,⟨Z2668,Z5736,Z2668,Z2668⟩⟩,⟨⟨(R u8 Z354 8),Z3719,(R (R Z6841 u44 44) u108 108),(R u8 Z354 8)⟩,⟨Z1359,Z4656,(R (R Z7830 u44 44) u108 108),Z1359⟩,⟨Z2068,(R (R Z5383 u20 20) u84 84),Z2068,Z2068⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z5926 u44 44) u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4162 u78 78),Z7004,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1489 93),(R Z5102 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z5479,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2987,Z6122,Z2987,Z2987⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4302 u20 20) u84 84),Z7235,(R u29 Z1044 29)⟩,⟨Z1733,(R (R Z5203 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z5613,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3206 u128 128),Z6432,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,Z6713,(R u65 Z127 65)⟩,⟨Z1231,Z4527,(R (R Z7667 u44 44) u108 108),Z1231⟩,⟨Z1962,(R (R Z5329 u20 20) u84 84),Z1962,Z1962⟩,⟨Z2734,(R Z5766 u103 103),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z421 1),Z3793,Z6889,(R u1 Z421 1)⟩,⟨Z1391,Z4698,Z1391,Z1391⟩,⟨Z2133,(R (R Z5401 u20 20) u84 84),Z2133,Z2133⟩,⟨Z2856,(R (R Z6002 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R Z748 u16 16),Z4195,(R (R Z7046 u44 44) u108 108),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5128 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z5510,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3009,Z6156,Z3009,Z3009⟩⟩,⟨⟨Z1118,(R Z4338 u103 103),(R (R Z7273 u44 44) u108 108),Z1118⟩,⟨Z1788,(R Z5227 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2531 49),Z5639,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u64 Z3275 64),Z6478,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R (R Z6544 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1146,Z4394,Z7345,Z1146⟩,⟨Z1834,Z5256,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z5677,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3620,Z6746,(R u8 Z261 8)⟩,⟨Z1315,Z4583,Z7733,Z1315⟩,⟨Z1996,(R (R Z5352 u20 20) u84 84),Z1996,Z1996⟩,⟨Z2774,Z5802,Z2774,Z2774⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3878,Z6915,(R (R Z511 u76 76) u78 78)⟩,⟨(R u12 Z1416 12),(R Z5068 u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2188 u108 108),Z5436,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2892 u128 128),Z6058,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4240,Z7123,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5160 u78 78),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2393 45),Z5557,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3056,Z6254,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,Z6588,(R u1 Z44 1)⟩,⟨Z1178,Z4447,(R (R Z7494 u44 44) u108 108),Z1178⟩,⟨(R Z1868 u108 108),Z5283,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2645,Z5718,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z308 8),Z3679,(R (R Z6811 u44 44) u108 108),(R u8 Z308 8)⟩,⟨Z1344,Z4616,(R (R Z7779 u44 44) u108 108),Z1344⟩,⟨(R u8 Z2040 8),(R (R Z5369 u20 20) u84 84),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2797,Z5839,Z2797,Z2797⟩⟩,⟨⟨(R Z561 u76 76),(R Z4139 u78 78),Z6976,(R Z561 u76 76)⟩,⟨(R u29 Z1468 29),(R (R (R Z5085 u20 20) u78 78) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2239 u108 108),(R Z5465 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2970,Z6086,Z2970,Z2970⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4280 u20 20) u84 84),Z7183,(R Z959 u20 20)⟩,⟨(R Z1654 u128 128),(R Z5187 u78 78),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2493 49),Z5595,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6402,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,(R (R Z6644 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1200,Z4494,(R (R Z7612 u44 44) u108 108),Z1200⟩,⟨Z1945,(R (R Z5315 u20 20) u84 84),Z1945,Z1945⟩,⟨(R Z2677 u84 84),Z5744,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z360 8),Z3735,Z6854,(R u8 Z360 8)⟩,⟨Z1369,Z4662,Z1369,Z1369⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5387 u20 20) u84 84),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2843,Z5960,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4171 u78 78),Z7013,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5111 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R Z5485 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,Z6130,Z2991,Z2991⟩⟩,⟨⟨(R u93 Z1082 93),Z4314,Z7240,(R u93 Z1082 93)⟩,⟨Z1751,Z5208,Z1751,Z1751⟩,⟨(R u113 Z2517 113),Z5619,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6444,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨Z139,Z3572,Z6720,Z139⟩,⟨(R (R Z1250 u72 72) u84 84),Z4539,(R (R Z7671 u44 44) u108 108),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1969,(R (R Z5334 u20 20) u84 84),Z1969,Z1969⟩,⟨Z2749,Z5777,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),Z3800,(R (R Z6894 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1395,Z4710,Z1395,Z1395⟩,⟨(R Z2157 u44 44),(R (R Z5406 u20 20) u84 84),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u64 Z2860 64),Z6012,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4203,Z7057,(R u80 Z758 80)⟩,⟨(R u29 Z1509 29),(R Z5132 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),Z5519,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3028,Z6182,Z3028,Z3028⟩⟩,⟨⟨Z1124,Z4344,Z7279,Z1124⟩,⟨Z1800,Z5232,Z1800,Z1800⟩,⟨(R u113 Z2551 113),Z5648,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u64 Z3279 64),Z6494,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3395,Z6554,(R u65 Z29 65)⟩,⟨Z1154,Z4414,Z7353,Z1154⟩,⟨Z1847,Z5265,Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z5691,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3639,Z6756,Z283⟩,⟨Z1324,Z4594,Z7742,Z1324⟩,⟨Z2001,(R (R Z5356 u20 20) u84 84),Z2001,Z2001⟩,⟨Z2778,Z5808,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z522 12),Z3884,Z6930,(R u12 Z522 12)⟩,⟨(R u12 Z1425 12),(R (R (R Z5073 u20 20) u78 78) u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2211 u44 44),Z5444,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2928 113),Z6066,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z905 u20 20),Z4247,(R (R Z7130 u44 44) u108 108),(R Z905 u20 20)⟩,⟨(R u93 Z1582 93),(R (R Z5165 u78 78) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2397 45),(R Z5563 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3063 64),Z6276,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R (R Z6604 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1183,Z4456,(R (R Z7524 u44 44) u108 108),Z1183⟩,⟨(R u109 Z1905 109),(R Z5289 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2652 u20 20),(R Z5725 u103 103),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z340,Z3688,Z6829,Z340⟩,⟨Z1348,(R Z4636 u103 103),(R (R Z7799 u44 44) u108 108),Z1348⟩,⟨(R u8 Z2045 8),(R (R (R Z5374 u20 20) u84 84) u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2810,Z5848,Z2810,Z2810⟩⟩,⟨⟨(R u12 Z567 12),(R Z4146 u78 78),Z6987,(R u12 Z567 12)⟩,⟨(R u29 Z1474 29),(R Z5091 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),Z5470,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2976,Z6094,Z2976,Z2976⟩⟩,⟨⟨Z980,(R (R Z4288 u20 20) u84 84),Z7216,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5195 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z5601,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6412,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3531,Z6664,(R u1 Z103 1)⟩,⟨Z1205,Z4506,Z7641,Z1205⟩,⟨Z1949,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z5750,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3741,(R (R Z6863 u44 44) u108 108),(R u8 Z369 8)⟩,⟨Z1381,Z4667,Z1381,Z1381⟩,⟨(R u45 Z2084 45),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2847,Z5980,Z2847,Z2847⟩⟩,⟨⟨(R Z693 u16 16),(R Z4178 u78 78),(R (R Z7018 u44 44) u108 108),(R Z693 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5117 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z5490,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2995,Z6138,Z2995,Z2995⟩⟩,⟨⟨Z1095,Z4322,Z7245,Z1095⟩,⟨Z1756,Z5216,Z1756,Z1756⟩,⟨Z2522,(R Z5628 u103 103),Z2522,Z2522⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6460,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3589,Z6725,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1255 29),Z4546,(R (R Z7690 u44 44) u108 108),(R u29 Z1255 29)⟩,⟨Z1973,(R (R Z5338 u20 20) u84 84),Z1973,Z1973⟩,⟨Z2756,Z5784,Z2756,Z2756⟩⟩,⟨⟨Z459,Z3817,Z6901,Z459⟩,⟨Z1402,Z4716,Z1402,Z1402⟩,⟨(R Z2162 u44 44),(R (R Z5412 u20 20) u84 84),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2872,Z6020,Z2872,Z2872⟩⟩,⟨⟨Z776,Z4211,Z7083,Z776⟩,⟨(R u93 Z1530 93),(R Z5141 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),Z5532,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3035,Z6189,Z3035,Z3035⟩⟩,⟨⟨Z1131,Z4358,Z7320,Z1131⟩,⟨(R Z1814 u103 103),Z5237,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),Z5657,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u64 Z3283 64),Z6510,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3433,Z6570,(R u65 Z34 65)⟩,⟨Z1161,Z4427,Z7371,Z1161⟩,⟨Z1854,Z5270,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z5699,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3649,Z6767,(R Z296 u72 72)⟩,⟨Z1330,Z4606,(R (R Z7750 u44 44) u108 108),Z1330⟩,⟨Z2031,(R (R Z5360 u20 20) u84 84),Z2031,Z2031⟩,⟨Z2782,(R Z5820 u103 103),Z2782,Z2782⟩⟩,⟨⟨Z551,(R Z4122 u78 78),Z6954,Z551⟩,⟨Z1443,(R (R (R Z5077 u20 20) u78 78) u84 84),Z1443,Z1443⟩,⟨Z2215,Z5455,Z2215,Z2215⟩,⟨Z2942,(R (R Z6073 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z926,(R (R Z4260 u20 20) u84 84),Z7150,Z926⟩,⟨Z1606,(R (R Z5170 u78 78) u103 103),Z1606,Z1606⟩,⟨(R u109 Z2421 109),Z5574,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3080,Z6350,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,Z6616,(R u65 Z68 65)⟩,⟨Z1190,Z4464,(R (R Z7546 u44 44) u108 108),Z1190⟩,⟨Z1924,Z5296,Z1924,Z1924⟩,⟨Z2660,(R Z5730 u103 103),Z2660,Z2660⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3710,Z6833,(R (R Z349 u72 72) u103 103)⟩,⟨Z1355,(R Z4643 u103 103),(R (R Z7819 u44 44) u108 108),Z1355⟩,⟨(R u8 Z2049 8),(R (R Z5378 u20 20) u84 84),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2835 u127 127),Z5863,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4154 u78 78),(R (R Z6994 u44 44) u108 108),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1485 93),(R Z5097 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z5475,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2983,Z6108,Z2983,Z2983⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4296 u20 20) u84 84),Z7230,(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5199 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z5606,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3173 64),Z6420,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,Z6680,(R u65 Z117 65)⟩,⟨(R u8 Z1217 8),Z4519,(R (R Z7653 u44 44) u108 108),(R u8 Z1217 8)⟩,⟨Z1954,(R (R Z5323 u20 20) u84 84),Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z5759,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3762,(R (R Z6867 u44 44) u108 108),(R (R u8 Z377 8) u16 16)⟩,⟨Z1385,Z4686,Z1385,Z1385⟩,⟨(R u109 Z2116 109),(R (R Z5397 u20 20) u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2852,Z5992,Z2852,Z2852⟩⟩,⟨⟨Z724,(R Z4183 u78 78),Z7037,Z724⟩,⟨(R u29 Z1501 29),(R Z5122 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z5496,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2999,Z6146,Z2999,Z2999⟩⟩,⟨⟨Z1108,Z4332,Z7266,Z1108⟩,⟨Z1762,Z5223,Z1762,Z1762⟩,⟨(R u49 Z2526 49),Z5633,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 (R u63 Z3271 63) 64),(R (R Z6468 u44 44) u108 108),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3595,Z6731,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1287 93),(R Z4559 u103 103),(R (R Z7705 u44 44) u108 108),(R u93 Z1287 93)⟩,⟨Z1978,(R (R Z5343 u20 20) u84 84),Z1978,Z1978⟩,⟨Z2763,(R Z5791 u103 103),Z2763,Z2763⟩⟩,⟨⟨Z478,Z3847,Z6906,Z478⟩,⟨Z1406,(R (R (R Z5057 u20 20) u78 78) u84 84),Z1406,Z1406⟩,⟨Z2179,Z5422,Z2179,Z2179⟩,⟨Z2879,Z6034,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4219,(R (R Z7100 u44 44) u108 108),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1553,(R Z5146 u78 78),Z1553,Z1553⟩,⟨(R u109 Z2361 109),Z5542,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3047 u127 127),Z6198,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z1135,Z4363,Z7332,Z1135⟩,⟨Z1819,Z5244,Z1819,Z1819⟩,⟨Z2574,(R Z5664 u103 103),Z2574,Z2574⟩,⟨Z3319,Z6520,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37640 ok37640)
