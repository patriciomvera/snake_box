import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s41090 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 1008905283517022260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 9371765739143089799212) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 140753863925876) (lf 7449944167) (lf 7449944167))) (node (node (lf 145140366778372) (lf 3342661) (lf 145140366778372) (lf 145140366778372)) (node (lf 131403384938639) (lf 10469621788) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 9371909876321398472788) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 7674584206371291693076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004465171) (lf 3359103) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802505339063) (lf 136351656640566) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364932) (lf 140754333843470) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 8781713129760258621496) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269907) (lf 1134992876326379548) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 9297978754052024352796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338127) (lf 140748628738075) (lf 6510338127) (lf 6510338127)) (lf 1711436586065690684))) (node (node (node (lf 1335435) (lf 3490077) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1144014371850010678) (lf 1400875) (lf 1400875)) (node (lf 15503908999) (lf 7822230230848925761582) (lf 15503908999) (lf 15503908999)) (node (lf 1892519) (lf 1153011673687425032) (lf 1892519) (lf 1892519))) (node (node (lf 13624500363) (lf 3293529) (lf 13624500363) (lf 13624500363)) (node (lf 16308936883) (lf 117658348077086) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 1044920334828765192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 860241) (lf 1153051257046138902) (lf 860241) (lf 860241))) (node (node (lf 14295670933) (lf 12080930868) (lf 14295670933) (lf 14295670933)) (node (lf 35737953558581) (lf 123158724870216) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 747682760361295894) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805995245751) (lf 1153055658179723332) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664369572064459407374) (lf 86866653634590) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 9372080982320913285148) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1130517868833275972) (lf 1843297) (lf 1843297)) (lf 115457101795695841518534718))) (node (node (node (lf 10000343173) (lf 3227943) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 1144026463994478659) (lf 59926403964941) (lf 59926403964941)) (node (lf 7047028745) (lf 9372080995515052818484) (lf 7047028745) (lf 7047028745)) (node (lf 15906726059) (lf 8781713103371979554824) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552966797) (lf 3309923) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740197) (lf 138550008840236) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 698140415009931276) (lf 6510223437) (lf 6510223437)) (node (lf 68727329300533) (lf 9076734923155465437220) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671546515) (lf 14228414548) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 17046683726) (lf 12953526453) (lf 12953526453)) (node (lf 1007711) (lf 140754333909014) (lf 1007711) (lf 1007711)) (node (lf 66528440295481) (lf 1153052362060709992) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 417827) (lf 954857689941966892) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 9150404802561591132190) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 1062963871671484496) (lf 1925349) (lf 1925349)) (lf 141304358772929))) (node (node (node (lf 2617434119) (lf 3359035) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763625100) (lf 1144031961552699459) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 99740291179273090748661770) (lf 954868679756595264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127590605) (lf 1153035863212032012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911367) (lf 3162487) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 109963242962996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 698139315632504846) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461525) (lf 1153052357631524902) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7896026205551422750854) (lf 711654507528044572) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 6346391615862070296604) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 140754334023716) (lf 1728667) (lf 1728667)) (lf 141303956185273)) (node (node (lf 125906229436549) (lf 954858789453594670) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744825) (lf 9150548917749667250206) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693637) (lf 140754334580840) (lf 7315693637) (lf 7315693637)) (lf 3293443)))) (node (node (node (node (lf 90119) (lf 3244303) (lf 90119) (lf 90119)) (node (lf 15637880999) (lf 1144013272338382900) (lf 15637880999) (lf 15637880999)) (node (lf 117111478853765) (lf 7896071249239915102252) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 7674476113383164837896) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004101) (lf 3391821) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664260750) (lf 136349911810076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301381) (lf 698134917183275016) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017663150) (lf 9076861015148939018260) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 112163071557696) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 828747553519894548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113038991888536552793096246) (lf 9076897063737167347768) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1279038238836817932) (lf 774706001822973982) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362575901) (lf 7822320292945868685340) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 936849887965347896) (lf 8523604055) (lf 8523604055)) (lf 141304224653501))) (node (node (node (lf 872488965) (lf 3440927) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1116998268757762112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 126458200129670) (lf 9371810776238875213870) (lf 126458200129670) (lf 126458200129670)) (node (lf 136904835915977) (lf 7674728314962298044424) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 24740957888517) (lf 3473755) (lf 24740957888517) (lf 24740957888517)) (node (lf 8929043885775664726162) (lf 139648580960286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920481182758551566) (lf 1071941932593037320) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16443662547) (lf 6789149506826970382372) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283269) (lf 12885426211) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405189058262908980) (lf 13690847308) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6510272585) (lf 1130511268676403222) (lf 6510272585) (lf 6510272585)) (node (lf 135805189939383) (lf 9003056057440805912656) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302685) (lf 1008895937332641822) (lf 1302685) (lf 1302685)) (node (lf 16980091053) (lf 7527046288075924013086) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 1130533261996294212) (lf 15101305041) (lf 15101305041)) (lf 141304358887615))) (node (node (node (lf 11074117765) (lf 3162411) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 136347495546947) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638077641) (lf 9298023804341949300790) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023324234301610) (lf 1153052355618258952) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707914) (lf 3211625) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322573461) (lf 105564793733166) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 828747552983023628) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028083) (lf 1153055656032239652) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282224791) (lf 14362001475) (lf 12282224791) (lf 12282224791)) (node (lf 16711622837) (lf 138552693194836) (lf 16711622837) (lf 16711622837)) (node (lf 12765696389844098957338) (lf 936838892849070116) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 8121131065) (lf 9076870070726705397868) (lf 8121131065) (lf 8121131065))) (node (node (lf 1466531) (lf 1116987273641484332) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 864777995108745246) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 1130537660848177232) (lf 1990887) (lf 1990887)) (lf 1157564759124410592))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 1144050655733727352) (lf 3154436111) (lf 3154436111)) (node (lf 128656552321162) (lf 9150539929242110165056) (lf 128656552321162) (lf 128656552321162)) (node (lf 1135037413930598604) (lf 1153003977508569102) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 95668115988618) (lf 3342711) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772796951) (lf 117659824472116) (lf 31339772796951) (lf 31339772796951)) (node (lf 46734814781461) (lf 747682759824424974) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513108) (lf 1153029269094957112) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237129) (lf 783712101566103580) (lf 1237129) (lf 1237129)) (node (lf 1548443) (lf 9297870667660967264284) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 936839992360697894) (lf 15101305045) (lf 15101305045)) (lf 1153058410315186360)) (node (node (lf 56628540203047) (lf 1135002774548742190) (lf 56628540203047) (lf 56628540203047)) (node (lf 17248559289) (lf 9372062969021915398174) (lf 17248559289) (lf 17248559289)) (node (lf 6778560549) (lf 1130537662727225452) (lf 6778560549) (lf 6778560549)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 3162391) (lf 1106053) (lf 1106053)) (node (lf 15637717129) (lf 918834390481076278) (lf 15637717129) (lf 15637717129)) (node (lf 125908377182341) (lf 7822338316140471222316) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 9002650693891923230728) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3408207) (lf 1006739467) (lf 1006739467)) (node (lf 385069) (lf 95668115193886) (lf 385069) (lf 385069)) (node (lf 130306960629957) (lf 738675560167014408) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976913) (lf 1153012774138593302) (lf 7449976913) (lf 7449976913))) (node (node (lf 14295408787) (lf 10469531676) (lf 14295408787) (lf 14295408787)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 1044920335634071572) (lf 7986667543) (lf 7986667543)) (node (lf 140204444672231) (lf 8707800059272789360708) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14832345229) (lf 810734798842003486) (lf 14832345229) (lf 14832345229)) (node (lf 8389107765) (lf 918820091125661724) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 1098979474550980664) (lf 8523603999) (lf 8523603999)) (lf 9445872513900345000124))) (node (node (node (lf 1409392645) (lf 3178789) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 109956397858883) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 954858784151945262) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016101) (lf 8560226073697495678984) (lf 16712016101) (lf 16712016101))) (node (node (lf 9887797121271134789642) (lf 3375457) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 64324987412501) (lf 105564659515436) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523156041) (lf 1107970729612066824) (lf 44535523156041) (lf 44535523156041)) (node (lf 16309182643) (lf 9076626836764408348708) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836371475) (lf 13423108168) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639157) (lf 136353133035596) (lf 12416639157) (lf 12416639157)) (node (lf 8120967253) (lf 1130531059885998102) (lf 8120967253) (lf 8120967253)) (node (lf 9150697582724241866934) (lf 9076861048134287851600) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1581213) (lf 1134993975838007326) (lf 1581213) (lf 1581213)) (node (lf 4362592311) (lf 9371720695450234617886) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 1130537660042870852) (lf 942181) (lf 942181)) (lf 9445881521099733975230))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 1117009266760155220) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 9150539923744552026166) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501029) (lf 1153003977374351372) (lf 8389501029) (lf 8389501029))) (node (node (lf 25840603750411) (lf 3391851) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025301) (lf 116559910174766) (lf 134702591025301) (lf 134702591025301)) (node (lf 15034097864) (lf 1130531059214909452) (lf 15034097864) (lf 15034097864)) (node (lf 139104664576181) (lf 1153029267886997542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429905047) (lf 16644333688) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 138552827412566) (lf 16711688377) (lf 16711688377)) (node (lf 2056413) (lf 1130531060825522212) (lf 2056413) (lf 2056413)) (node (lf 136905775554793) (lf 1153055660998295662) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10773348927598900822020) (lf 810743601377476654) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325175) (lf 900806792127774750) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 1062977065811017832) (lf 1990819) (lf 1990819)) (lf 1157564758855778496))) (node (node (node (lf 1237127) (lf 3506497) (lf 1237127) (lf 1237127)) (node (lf 61026049810471) (lf 86871887822876) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 9298276011418640646208) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413527748780) (lf 1153022669206519822) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 139650057355316) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 1044920335231418382) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 9002947957855609290808) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1515669) (lf 864776894858919964) (lf 1515669) (lf 1515669)) (node (lf 1564827) (lf 7895981168451274506268) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 1062940781927301158) (lf 16980353237) (lf 16980353237)) (lf 1007723)) (node (node (lf 10847144912192639614982) (lf 819754099167117364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 680003) (lf 7379508371979579588652) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1099009161364930670) (lf 15638241445) (lf 15638241445)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 1138823) (lf 1138823)) (node (lf 127554490237064) (lf 1116992774085738550) (lf 127554490237064) (lf 127554490237064)) (node (lf 1026937276696404100) (lf 9298113870836938735660) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1958119) (lf 8707538817509052563464) (lf 1958119) (lf 1958119))) (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 109961766567966) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 882790748243132424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909393) (lf 1153035863883120662) (lf 909393) (lf 909393))) (node (node (lf 12147990677) (lf 11544059948) (lf 12147990677) (lf 12147990677)) (node (lf 9076626847213796245654) (lf 112163608428616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 1098963531162615828) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440055) (lf 1153049061109858372) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1302559) (lf 900806791725080606) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 9298113862040845713436) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 140754334187576) (lf 17114587351) (lf 17114587351)) (lf 14093884496544902529118))) (node (node (node (lf 4630683653) (lf 3309861) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 954875282128011340) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 7379517383576880857140) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1153035862943596552) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 116559775957036) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465225) (lf 140754333794312) (lf 5436465225) (lf 5436465225)) (node (lf 68727329415221) (lf 8560226089090658467876) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10256632915856606773254) (lf 13690830915) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 14362001486) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549304248285167688) (lf 1130534358420930582) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 66528440393833) (lf 1153056758496673872) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 123158188507292) (lf 810742501865848876) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309039) (lf 9371729702649489375262) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 140750642700356) (lf 843843) (lf 843843)) (lf 141304359002337))) (node (node (node (lf 1543577607) (lf 3178809) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674276) (lf 1144030864524427348) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 7822320312737077985344) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1153022669072302092) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863667727) (lf 3482023) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 138550143057966) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 1098963530625744908) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028021) (lf 1153035864956862502) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615985488007) (lf 17046683683) (lf 100615985488007) (lf 100615985488007)) (node (lf 1007677) (lf 139653010145376) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 1098968479434702884) (lf 2056415) (lf 2056415)) (lf 136905775456441)) (node (node (lf 12148056197) (lf 900815593925050414) (lf 12148056197) (lf 12148056197)) (node (lf 9371810785588483047582) (lf 1144001175227056158) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852597349) (lf 1099005862830047336) (lf 7852597349) (lf 7852597349)) (lf 3195139))) (node (node (node (lf 1188989884648439812) (lf 3195205) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384971431) (lf 100066027552796) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124497688531386380) (lf 9371900862525073948744) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735087) (lf 1153035863346249742) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 12214452278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 1130534357884059662) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827109511223) (lf 8781695115361749106744) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 237595) (lf 954852741669879836) (lf 237595) (lf 237595)) (node (lf 2056371) (lf 7822203199355556839452) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 1098969578946330662) (lf 16980353181) (lf 16980353181)) (lf 2056427)) (node (node (lf 12282290311) (lf 918833285130903604) (lf 12282290311) (lf 12282290311)) (node (lf 97926090784102505085681668) (lf 9371756731943835041836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 140753461534830) (lf 16443547845) (lf 16443547845)) (lf 3260681))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 90117) (lf 90117)) (node (lf 12416508069) (lf 1116991674574110772) (lf 12416508069) (lf 12416508069)) (node (lf 125907840344261) (lf 7379562415175108132908) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 140754334679156) (lf 7986815079) (lf 7986815079))) (node (node (lf 1122439) (lf 3244363) (lf 1122439) (lf 1122439)) (node (lf 855780147877691534) (lf 116558702215196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 9298276022413756923988) (lf 130305886871749) (lf 130305886871749)) (node (lf 139654017663206) (lf 7674728321559367811092) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46731190509587) (lf 3383707) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 138550679928886) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 738675560972320788) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113039213253971786519593046) (lf 9076861034940148318264) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1269899) (lf 1144003926019784732) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 9371765730346996776988) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 140748629696550) (lf 8523620447) (lf 8523620447)) (lf 141304224719085))) (node (node (node (lf 1335443) (lf 3522845) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 918839882200670272) (lf 3154485291) (lf 3154485291)) (node (lf 15436792008) (lf 7084369475098456277038) (lf 15436792008) (lf 15436792008)) (node (lf 1908841) (lf 8707610875103090622472) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3342681) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 123155906297886) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 1130531058946473992) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657385143260479568) (lf 1153052356557783062) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136309) (lf 136352864600136) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510272597) (lf 1130494776001740822) (lf 6510272597) (lf 6510272597)) (node (lf 140204310323415) (lf 1153056757691367492) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671546511) (lf 954852741804097566) (lf 10671546511) (lf 10671546511)) (node (lf 12685058205) (lf 6420241643651337650206) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818512) (lf 1044942876092203076) (lf 193520556818512) (lf 193520556818512)) (lf 141304358953199))) (node (node (node (lf 11074084997) (lf 3260711) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 116553870327875) (lf 3020201997) (lf 3020201997)) (node (lf 14027399365) (lf 864791189248278582) (lf 14027399365) (lf 14027399365)) (node (lf 16040943819) (lf 9003074032256896827400) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907278172292) (lf 3342691) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025331) (lf 139649520484396) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223433) (lf 738675560435449868) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 1153035864822644772) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159251) (lf 14227767363) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 117661971955796) (lf 12953526453) (lf 12953526453)) (node (lf 778267) (lf 747687708499165220) (lf 778267) (lf 778267)) (node (lf 8121147449) (lf 9076897090125446414440) (lf 8121147449) (lf 8121147449))) (node (node (lf 1351843) (lf 963864884029186092) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 9371765731446508404766) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 1130533262801600592) (lf 1990885) (lf 1990885)) (lf 141304224751841))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 1144037461594194016) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 963875879145553984) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 1153049057351761932) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206178758790) (lf 3252619) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 112162266251316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 698140415144149006) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461493) (lf 9076897053841562697766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237141) (lf 774708756574732316) (lf 1237141) (lf 1237141)) (node (lf 1564861) (lf 6420178592157042720796) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 1130504672680280102) (lf 2056395) (lf 2056395)) (lf 1153058410315284712)) (node (node (lf 8412526040113556504708) (lf 1008901984982138926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559295) (lf 9371909846634584522782) (lf 17248559295) (lf 17248559295)) (node (lf 7315693605) (lf 1071986464089030764) (lf 7315693605) (lf 7315693605)) (lf 3326211)))) (node (node (node (node (lf 548871) (lf 3293455) (lf 548871) (lf 548871)) (node (lf 15637733513) (lf 1144013269854871604) (lf 15637733513) (lf 15637733513)) (node (lf 125908377247941) (lf 9371810775139363586092) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 8707493781512778776584) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004101) (lf 3457357) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664227982) (lf 138548935098396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 698136016694919176) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017630382) (lf 1153055654958497812) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10182981059645083369476) (lf 3506559) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968418967) (lf 12885540928) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653250196) (lf 882790749048438804) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204444672243) (lf 1153055657374416952) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1279055281468424212) (lf 783715955963707422) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8389140541) (lf 9150485866255372320796) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 1130531062167699512) (lf 6376054815) (lf 6376054815)) (lf 139104664527037))) (node (node (node (lf 1409359877) (lf 3473695) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 1135012667535679552) (lf 11745468587) (lf 11745468587)) (node (lf 15436791942) (lf 900815588220796974) (lf 15436791942) (lf 15436791942)) (node (lf 16712016103) (lf 8560172030501967134728) (lf 16712016103) (lf 16712016103))) (node (node (lf 42333143932933) (lf 3490139) (lf 42333143932933) (lf 42333143932933)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 1130534357481406472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 7674593222366639472676) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957683957892) (lf 12886237248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405189058732695606) (lf 116561923440716) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8120967255) (lf 936833944711200790) (lf 8120967255) (lf 8120967255)) (node (lf 9372063017957968363734) (lf 9076843033735778336848) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15100797085) (lf 1116982328389730334) (lf 15100797085) (lf 15100797085)) (node (lf 16980091037) (lf 7822194193255813709854) (lf 16980091037) (lf 16980091037)) (node (lf 17248821457) (lf 1071964473856475204) (lf 17248821457) (lf 17248821457)) (lf 140204310388927))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 138546787237955) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 7896107283534492270646) (lf 14027399305) (lf 14027399305)) (node (lf 1941613) (lf 1153055654153191432) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 3260777) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 109962840309806) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 882790748511567884) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641320661) (lf 1153022670817132582) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429708439) (lf 15033172003) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 139652204838996) (lf 16711622837) (lf 16711622837)) (node (lf 1827037) (lf 936838890701586468) (lf 1827037) (lf 1827037)) (node (lf 8121032761) (lf 9076897092324469669996) (lf 8121032761) (lf 8121032761))) (node (node (lf 1351717) (lf 1135001675037114412) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 7822284265248361283614) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 1130538760359821392) (lf 1892515) (lf 1892515)) (lf 1157564759124410560))) (node (node (node (lf 11208351879) (lf 3375425) (lf 11208351879) (lf 11208351879)) (node (lf 7449468967) (lf 1144050653250650179) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 9298113881832055013440) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 7674584203072756809742) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95668115988614) (lf 3424633) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339772698647) (lf 123157382692916) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433477) (lf 828747553117241358) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040563618513076) (lf 8560226100085774745656) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1515671) (lf 810733699330375708) (lf 1515671) (lf 1515671)) (node (lf 2056381) (lf 9371657643955939688476) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1130517866820010022) (lf 15101305037) (lf 15101305037)) (lf 1153058410180968632)) (node (node (lf 10846928735012479320070) (lf 1135002771931029550) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151800) (lf 7527055302971760164908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 1108015261108060268) (lf 15906709733) (lf 15906709733)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3211543) (lf 1138821) (lf 1138821)) (node (lf 15637880969) (lf 918834384642531382) (lf 15637880969) (lf 15637880969)) (node (lf 1026937276964864197) (lf 9150503889449974857772) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1908967) (lf 1152999579059339272) (lf 1908967) (lf 1908967))) (node (node (lf 2885787659) (lf 3457359) (lf 2885787659) (lf 2885787659)) (node (lf 532527) (lf 98966650126366) (lf 532527) (lf 532527)) (node (lf 121509793800333) (lf 747682759421771784) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 1153022669743390742) (lf 909421) (lf 909421))) (node (node (lf 99516339626131) (lf 10940039198) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 136352327729216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 1130531059751780372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204444672215) (lf 8781587035567761784900) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 103914386137229) (lf 819744752982736926) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 954848888547295260) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 1107986671322202139) (lf 15101321431) (lf 15101321431)) (lf 9445872513899808129212))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 1135017065582231619) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 963865983540903982) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 8707800026287440527368) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797121271134789636) (lf 3408225) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 31339638464533) (lf 109962706092076) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 1130538755527983112) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 1153022670682914852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650327047) (lf 13422362691) (lf 30238650327047) (lf 30238650327047)) (node (lf 136901614297269) (lf 138552156323916) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120868937) (lf 1062934734277804054) (lf 8120868937) (lf 8120868937)) (node (lf 9372063017957162926262) (lf 1153051260938453072) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1843357) (lf 1144003926154002462) (lf 1843357) (lf 1843357)) (node (lf 4362592303) (lf 7527055295275178770462) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 1107993270875504708) (lf 827459) (lf 827459)) (lf 9445881521099197104318))) (node (node (node (lf 7231862348606289805445) (lf 3424565) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 1117009263874179139) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 9298113876334496874550) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501005) (lf 7674584201973245181964) (lf 8389501005) (lf 8389501005))) (node (node (lf 43432789794827) (lf 3285391) (lf 43432789794827) (lf 43432789794827)) (node (lf 103915996881045) (lf 117659421818926) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 1062934733606715404) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706483601589) (lf 8560226090190170095654) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615985488019) (lf 16643981379) (lf 100615985488019) (lf 100615985488019)) (node (lf 2039993) (lf 139652339056726) (lf 2039993) (lf 2039993)) (node (lf 1810587) (lf 1062939682415673380) (lf 1810587) (lf 1810587)) (node (lf 136905775554745) (lf 1153056760509939822) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12148121765) (lf 819750800632234030) (lf 12148121765) (lf 12148121765)) (node (lf 12819226783) (lf 7822320294045380313118) (lf 12819226783) (lf 12819226783)) (node (lf 1089999768121016482) (lf 1130533264412213352) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 1157563659344150720))) (node (node (node (lf 1368199) (lf 3522881) (lf 1368199) (lf 1368199)) (node (lf 61026049810447) (lf 94568469331996) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 9372081002112122585152) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 7674728318260832927758) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 105565330604086) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 1130531059349127182) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040562678857908) (lf 9076734934150581715000) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416360585) (lf 900805692213452828) (lf 12416360585) (lf 12416360585)) (node (lf 2056383) (lf 9297933718055750565916) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1130533259983028262) (lf 14832803997) (lf 14832803997)) (lf 2072827)) (node (node (lf 12282355879) (lf 819754092724666420) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 7527082324569524437036) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1130537662861443182) (lf 16443613413) (lf 16443613413)) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 1204359) (lf 1204359)) (node (lf 1044936279761125512) (lf 1116992771199623222) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1026937276964839556) (lf 9371900847131911159852) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911015) (lf 1153003977105915912) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3178841) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 112160789856286) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 1130511267736879112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726417) (lf 8707908120375079010326) (lf 7315726417) (lf 7315726417))) (node (node (lf 14295474325) (lf 11543273516) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 13422411848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577716439) (lf 1107970730417373204) (lf 16577716439) (lf 16577716439)) (node (lf 136905775308983) (lf 9003074065242245660740) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551960965571011592206) (lf 918823944785068062) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 9371900838335818137628) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 936856480001851419) (lf 14967038111) (lf 14967038111)) (lf 14093884496544902529086))) (node (node (node (lf 4630814725) (lf 3326245) (lf 4630814725) (lf 4630814725)) (node (lf 3020251173) (lf 963882476215304259) (lf 3020251173) (lf 3020251173)) (node (lf 7047094345) (lf 9298023803242437673012) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133265261412394) (lf 8707908112678497615880) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 95118293049477) (lf 3539297) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 117659287601196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223439) (lf 698136016963354636) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 8707800041680603316260) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10256777031044682629126) (lf 639011) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1515703) (lf 15033172046) (lf 1515703) (lf 1515703)) (node (lf 1549304248956272712) (lf 1130537656955863062) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121147509) (lf 8781713156148537688168) (lf 8121147509) (lf 8121147509))) (node (node (lf 303139) (lf 819749701120606252) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 7379508364282998194206) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 140754334285892) (lf 942147) (lf 942147)) (lf 141304359002305))) (node (node (node (lf 2617319431) (lf 3211577) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 1144030862041055299) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231115) (lf 8265042170506912530496) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 7674728317161321299980) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961448981879698046982) (lf 3195253) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 6936804533563976614036) (lf 139649654702126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 1107970729880502284) (lf 16309199059) (lf 16309199059)) (node (lf 136905641205973) (lf 8707908129171172032550) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 118208171532423) (lf 17046986878) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 138555109113976) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 1107975678689460260) (lf 1826971) (lf 1826971)) (lf 141303956283625)) (node (node (lf 15369412773) (lf 900815587818102830) (lf 15369412773) (lf 15369412773)) (node (lf 1581121) (lf 7896161313535881281566) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1130537662458789992) (lf 7047258181) (lf 7047258181)) (lf 3219847))) (node (node (node (lf 1188989884648439812) (lf 3227973) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384971407) (lf 105563585773596) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124497688531337228) (lf 9150548940839411433544) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449731119) (lf 9076861011850404134926) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 3473789) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730988573316399126) (lf 116560447045686) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330671253) (lf 1098963530759962638) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440148023) (lf 9003056044246666379320) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 253979) (lf 954848888547205148) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 9371729701549977747484) (lf 1400987) (lf 1400987)) (node (lf 9298167940976408625308) (lf 1130537658029604902) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2072701)) (node (node (lf 15503646887) (lf 98961281540148) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 7084369473998944649260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 140754334629998) (lf 16443547813) (lf 16443547813)) (lf 3293449))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 155653) (lf 155653)) (node (lf 11208532105) (lf 1135006073083625524) (lf 11208532105) (lf 11208532105)) (node (lf 112713432342661) (lf 7527136367765052981292) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 140753998405750) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004103) (lf 3342667) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664260774) (lf 117658213859356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 9372062998708729348180) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983726) (lf 1153035863748902932) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29139004465157) (lf 3408255) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669479) (lf 139650191573046) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 747682760227078164) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113039213253971786519593014) (lf 1153051259327840312) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1286173) (lf 1144000075715338268) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 7822284264148849655836) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 140754334040102) (lf 6510338079) (lf 6510338079)) (lf 141304224719069))) (node (node (node (lf 729663413244969092) (lf 3359007) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3154468875) (lf 105558351306816) (lf 3154468875) (lf 3154468875)) (node (lf 14362935430) (lf 7379517380278345973806) (lf 14362935430) (lf 14362935430)) (node (lf 8121032777) (lf 1153012773199069192) (lf 8121032777) (lf 8121032777))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 136350046027806) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879407095882) (lf 1062934733338279944) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 7986913395) (lf 1153055655092715542) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670533) (lf 12215148598) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023607) (lf 138551887888456) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839167561) (lf 1130504671606538262) (lf 5839167561) (lf 5839167561)) (node (lf 140204310323383) (lf 8707908152260916215888) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12819095695) (lf 954849988058832926) (lf 12819095695) (lf 12819095695)) (node (lf 16980091061) (lf 6715389548831227346974) (lf 16980091061) (lf 16980091061)) (node (lf 15101321425) (lf 1130531062973005892) (lf 15101321425) (lf 15101321425)) (lf 141304358953151))) (node (node (node (lf 13221568645) (lf 3309863) (lf 13221568645) (lf 13221568645)) (node (lf 7315234853) (lf 117653516173379) (lf 7315234853) (lf 7315234853)) (node (lf 15638012101) (lf 7822284278442500816950) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 9076861008551869251592) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095354028164) (lf 3424615) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 99517816152213) (lf 98967723868206) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632502292552) (lf 1130493675819008012) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 112434676557187077582389332) (lf 1153049058962374692) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 14362001443) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184565) (lf 123159530176596) (lf 136902151184565) (lf 136902151184565)) (node (lf 680011) (lf 828752501791981604) (lf 680011) (lf 680011)) (node (lf 8121131113) (lf 1153055660595642472) (lf 8121131113) (lf 8121131113))) (node (node (lf 1368227) (lf 1008900885470511148) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 7379562407478526738462) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1071971070926241872) (lf 1876131) (lf 1876131)) (lf 141304224751809))) (node (node (node (lf 11208302727) (lf 3506491) (lf 11208302727) (lf 11208302727)) (node (lf 3154468903) (lf 1135043456478969976) (lf 3154468903) (lf 3154468903)) (node (lf 13758980235) (lf 1116998268757852224) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 9076861010750892507148) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86871016292486) (lf 3277175) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 12080234548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771796639890) (lf 1130485979371716622) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104664330421) (lf 1153055656166457382) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10134659209) (lf 774704902311346204) (lf 10134659209) (lf 10134659209)) (node (lf 1548467) (lf 7379409283991684235292) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 882796796832153638) (lf 1663131) (lf 1663131)) (lf 1153058410315284664)) (node (node (lf 1368103) (lf 1116988376039227438) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 9371954882630858309662) (lf 12953559225) (lf 12953559225)) (node (lf 7852564549) (lf 1130534364192292972) (lf 7852564549) (lf 7852564549)) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3195157) (lf 548883) (lf 548883)) (node (lf 12416491657) (lf 864791188510081078) (lf 12416491657) (lf 12416491657)) (node (lf 117111747289221) (lf 7527172396562072010796) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012188368934) (lf 6051171642093026263048) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 1646729) (lf 3490125) (lf 1646729) (lf 1646729)) (node (lf 8781505959233624260750) (lf 139648446742556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 698139315229851656) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 7674584207470803320854) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10537312403) (lf 3539327) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 116561118134336) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1130511268542185492) (lf 1761367) (lf 1761367)) (node (lf 136905775538391) (lf 1153056756886061112) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1279055281468424204) (lf 783713201077731358) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4094074925) (lf 9298059818845317169180) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 1062950677531951160) (lf 8523604047) (lf 8523604047)) (lf 9445872513900345131228))) (node (node (node (lf 2483101701) (lf 3490079) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 1144019866924638272) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 7822320302841473335342) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 8707745983091911983112) (lf 15638257865) (lf 15638257865))) (node (node (lf 42334217805837) (lf 3539291) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864371) (lf 98967589650476) (lf 64325255864371) (lf 64325255864371)) (node (lf 12322920488879407095822) (lf 1098963530357309448) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16577880275) (lf 1153012775078117412) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 117661435084876) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120885321) (lf 1130517865746268182) (lf 8120885321) (lf 8120885321)) (node (lf 9372063017957968363702) (lf 1153049061915164752) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1581215) (lf 1116979577060089886) (lf 1581215) (lf 1581215)) (node (lf 9298023808193998979228) (lf 9150359766565317345310) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214564942032) (lf 1130534361507938372) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445881521099734106334))) (node (node (node (lf 11074183301) (lf 3309867) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 139646433083459) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012041) (lf 9150485880549023481910) (lf 15638012041) (lf 15638012041)) (node (lf 8389501035) (lf 1153056753664835592) (lf 8389501035) (lf 8389501035))) (node (node (lf 918828892453707908) (lf 3309929) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973625493) (lf 112161863598126) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027423944) (lf 936833944040112140) (lf 14027423944) (lf 14027423944)) (node (lf 136905641320629) (lf 7674728331454972461094) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159239) (lf 15033720928) (lf 12282159239) (lf 12282159239)) (node (lf 1581241) (lf 123159664394326) (lf 1581241) (lf 1581241)) (node (lf 1810643) (lf 1130517866685792292) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164280) (lf 1153056760375722092) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10773132750418740527108) (lf 1144008874291871788) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 7896071241543333707806) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 140751448268880) (lf 1990891) (lf 1990891)) (lf 9482770506747171569856))) (node (node (node (lf 1171591) (lf 3408193) (lf 1171591) (lf 1171591)) (node (lf 7449468943) (lf 1144052854756982908) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162629) (lf 9371900858127027437632) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 7674593210272011567118) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783713206178758790) (lf 3449251) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 136351522422836) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704818709) (lf 882790748645785614) (lf 5704818709) (lf 5704818709)) (node (lf 9298276040563618382004) (lf 8707800052675719594040) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12416376969) (lf 819744752848519196) (lf 12416376969) (lf 12416376969)) (node (lf 1564851) (lf 7527046286976412385308) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 1044926383417786406) (lf 16980386013) (lf 16980386013)) (lf 1024123)) (node (node (lf 10847144912193109418018) (lf 1144009973803499566) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 565315) (lf 7822203208151649861676) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1130538762238869612) (lf 16443580645) (lf 16443580645)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 1204357) (lf 1204357)) (node (lf 101166211170440) (lf 954863187500105782) (lf 101166211170440) (lf 101166211170440)) (node (lf 954875284611965060) (lf 9298077842039919706156) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638257831) (lf 8707529810309797806088) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3539279) (lf 2885804043) (lf 2885804043)) (node (lf 532525) (lf 100066161770526) (lf 532525) (lf 532525)) (node (lf 130305886822541) (lf 1130494775062216712) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 8707745990788493377558) (lf 7449944145) (lf 7449944145))) (node (node (lf 117110136283283) (lf 10603749406) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 138551351017536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650899) (lf 1062934734143586324) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672183) (lf 1153035866970128452) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 121506572181645) (lf 819741998096760862) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107757) (lf 1116978477548552220) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 1130538758749208632) (lf 17114603743) (lf 17114603743)) (lf 9335178535360133824700))) (node (node (node (lf 4630618117) (lf 3227941) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 1144024264971190339) (lf 15771984011) (lf 15771984011)) (node (lf 7047028805) (lf 9150548926545760272430) (lf 7047028805) (lf 7047028805)) (node (lf 16712016073) (lf 8781587002582412951560) (lf 16712016073) (lf 16712016073))) (node (node (lf 95118293049483) (lf 3473761) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864357) (lf 112161729380396) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465229) (lf 140747891343368) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 7674728330355460833316) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371463) (lf 13690830883) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953526455) (lf 139651667968076) (lf 12953526455) (lf 12953526455)) (node (lf 8120967241) (lf 1130533258909286422) (lf 8120967241) (lf 8120967241)) (node (lf 9372058511608756486326) (lf 1153052360450097232) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15101075613) (lf 1144001175226966046) (lf 15101075613) (lf 15101075613)) (node (lf 4362592287) (lf 783713201815928862) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 1130538759554515012) (lf 827427) (lf 827427)) (lf 9408965512754617893054))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 1135023665269669972) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107132035209) (lf 9150548930943806783542) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389500973) (lf 1153011673955860492) (lf 8389500973) (lf 8389500973))) (node (node (lf 25840603750407) (lf 3375473) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702859460773) (lf 123156980039726) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 1130533258238197772) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 8707800042780114944038) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118208171532435) (lf 16912769148) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 136354475212896) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 1130533259848810532) (lf 1827027) (lf 1827027)) (node (lf 141303956300009) (lf 1153056760912593012) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11611185285) (lf 864786790463569966) (lf 11611185285) (lf 11611185285)) (node (lf 17114325167) (lf 9298059819944828796958) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 1071984265065775208) (lf 1876069) (lf 1876069)) (lf 3162371))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 95667980976156) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124497688531386436) (lf 1117002666804363336) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735147) (lf 1153029266276384782) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 109963377180726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 1062934733740933134) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 1153035866164822072) (lf 2023543) (lf 2023543))) (node (node (lf 1515657) (lf 918820090991370268) (lf 1515657) (lf 1515657)) (node (lf 1466539) (lf 6715398554930970476572) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1071947981182058534) (lf 16980353229) (lf 16980353229)) (lf 2089211)) (node (node (lf 11745419399) (lf 864790088998453300) (lf 11745419399) (lf 11745419399)) (node (lf 46734412161093) (lf 7822230229749414133804) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1108016360619688046) (lf 15906676933) (lf 15906676933)) (lf 3211529)))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 1335431) (lf 1335431)) (node (lf 127555698213000) (lf 1135007172595253302) (lf 127555698213000) (lf 127555698213000)) (node (lf 15503909065) (lf 9371909854331165917228) (lf 15503909065) (lf 15503909065)) (node (lf 2023655) (lf 7674584199774221926408) (lf 2023655) (lf 2023655))) (node (node (lf 11476787339) (lf 3211609) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 10603839518) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 936833943771676680) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893033) (lf 1153049058022850582) (lf 893033) (lf 893033))) (node (node (lf 12147925125) (lf 11678277678) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 116561655005256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038103) (lf 140747421474836) (lf 14967038103) (lf 14967038103)) (node (lf 140204310421719) (lf 9076861041537218084932) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10551960982613777399830) (lf 918821190502998046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 9298275991627431346204) (lf 12953559197) (lf 12953559197)) (node (lf 17114587295) (lf 936856485035114564) (lf 17114587295) (lf 17114587295)) (lf 14093884496544902398014))) (node (node (node (lf 78582687194285503361908741) (lf 3162407) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 7315234859) (lf 1135019264605519939) (lf 7315234859) (lf 7315234859)) (node (lf 5436416009) (lf 9150485879449511854132) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 8781695088973470040072) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 3195235) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 123156845821996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 698139315498287116) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867061) (lf 8781587017975575740452) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10256777044238822162438) (lf 639043) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622839) (lf 16643981390) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248956256328) (lf 1130538756467507222) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 66528440393785) (lf 9003074085033454960744) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 319523) (lf 94568939372588) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 7527082316872943042590) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 1044949473161969744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358969569))) (node (node (node (lf 1543626759) (lf 3277113) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674252) (lf 1117010363385823299) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7181279307) (lf 9150485886046581620800) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639725) (lf 8560226075896518934540) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593105863866925062) (lf 3277173) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 100067638165556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 140747891376140) (lf 14295916691) (lf 14295916691)) (node (lf 136905641205941) (lf 1153049059096592422) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118209782210711) (lf 17046683715) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007679) (lf 139654620758136) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 140748494503963) (lf 1728715) (lf 1728715)) (lf 141303956283577)) (node (node (lf 99517413499013) (lf 918829992434565166) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 9150539910550412492830) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1130538761970434152) (lf 7047258149) (lf 7047258149)) (lf 3227907))) (node (node (node (lf 1188989884648439812) (lf 3260741) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 105015105872015) (lf 109961632350236) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082885) (lf 9372081006510169096264) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438094895) (lf 1153052356020912142) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 117659958689846) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206549) (lf 1107970730014720014) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826975260727) (lf 9076843020541638803512) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1286299) (lf 963856087936163868) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 9371756723147742019612) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 1107976778201088038) (lf 1826911) (lf 1826911)) (lf 14020088513050675347516)) (node (node (lf 100617059360903) (lf 954862087988478004) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 7527091331768779194412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1108019659154571380) (lf 15369543845) (lf 15369543845)) (lf 3326217))))) (node (node (node (node (node (lf 548869) (lf 3162383) (lf 548869) (lf 548869)) (node (lf 15637733541) (lf 1135006070465912884) (lf 15637733541) (lf 15637733541)) (node (lf 125908377215173) (lf 7822284272944942678060) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986864231) (lf 140754334695542) (lf 7986864231) (lf 7986864231))) (node (node (lf 1122437) (lf 3375437) (lf 1122437) (lf 1122437)) (node (lf 1071952929991475342) (lf 123155772080156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 9372062999808240975958) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 8707908119275567382548) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46731190509573) (lf 3441023) (lf 46731190509573) (lf 46731190509573)) (node (lf 100617327796375) (lf 109964048269376) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 1130494775867523092) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113039213253971786519461942) (lf 1153052358839484472) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10478020865789331144716) (lf 774708756708950046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575917) (lf 9298023790048298139676) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 882806692436803640) (lf 6376054863) (lf 6376054863)) (lf 141304224653533))) (node (node (node (lf 1089541) (lf 3408159) (lf 1089541) (lf 1089541)) (node (lf 7181033515) (lf 963875879145463872) (lf 7181033515) (lf 7181033515)) (node (lf 15436677254) (lf 819750794927980590) (lf 15436677254) (lf 15436677254)) (node (lf 13282196222757368004680) (lf 1153022668803866632) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 24740957888523) (lf 3391835) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308920467) (lf 138549069316126) (lf 16308920467) (lf 16308920467)) (node (lf 12322848423588720623630) (lf 1130533257969762312) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16577896691) (lf 1153056754604359702) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136348821) (lf 12214362166) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524816023605) (lf 139651399532616) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120885333) (lf 882790749182656534) (lf 8120885333) (lf 8120885333)) (node (lf 140204310192311) (lf 8781695128555888640080) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191210140077751713934) (lf 963857187447791646) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 7084324430306089467934) (lf 12684992669) (lf 12684992669)) (node (lf 17248821471) (lf 1062957274601717828) (lf 17248821471) (lf 17248821471)) (lf 141304358887647))) (node (node (node (lf 10000375941) (lf 3326247) (lf 10000375941) (lf 10000375941)) (node (lf 7315234829) (lf 136350381572174) (lf 7315234829) (lf 7315234829)) (node (lf 13490495625) (lf 9150449851752004452406) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 1153051256106614792) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891447050372) (lf 3178857) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 100067235512366) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 747682759690207244) (lf 123709085556937) (lf 123709085556937)) (node (lf 112434528969722038816768052) (lf 9076861023945032040484) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671546503) (lf 14362632278) (lf 10671546503) (lf 10671546503)) (node (lf 1515701) (lf 136353669906516) (lf 1515701) (lf 1515701)) (node (lf 614427) (lf 882795697320525860) (lf 614427) (lf 614427)) (node (lf 66528306077753) (lf 1153056760107286632) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1400995) (lf 1116987276527599660) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 7527136360068471586846) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1130534362313244752) (lf 1925351) (lf 1925351)) (lf 141304224555201))) (node (node (node (lf 1122439) (lf 3522875) (lf 1122439) (lf 1122439)) (node (lf 3154468879) (lf 1135043453861691459) (lf 3154468879) (lf 3154468879)) (node (lf 15772246155) (lf 1135012667535769664) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 1153055654421626892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95667109314694) (lf 3309943) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 116560312827956) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 738675560569667598) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 7674728341350577111096) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12416376981) (lf 783715955829489692) (lf 12416376981) (lf 12416376981)) (node (lf 1548459) (lf 9150296715071022415900) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1130511269750145062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1121531563521933496)) (node (node (lf 30239724199943) (lf 1116988373153112110) (lf 30239724199943) (lf 30239724199943)) (node (lf 17248559293) (lf 9298275992726942973982) (lf 17248559293) (lf 17248559293)) (node (lf 7852564517) (lf 1099008061853302892) (lf 7852564517) (lf 7852564517)) (lf 3375365)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880997) (lf 900819991971561526) (lf 15637880997) (lf 15637880997)) (node (lf 125907840311429) (lf 7822320301741961707564) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 8707502788712033533960) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3359055) (lf 1138699) (lf 1138699)) (node (lf 4362461229) (lf 94568603549726) (lf 4362461229) (lf 4362461229)) (node (lf 130306155323533) (lf 698140414741495816) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976937) (lf 1153011674626949142) (lf 7449976937) (lf 7449976937))) (node (node (lf 12147925139) (lf 10940022812) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322663) (lf 117660629778496) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839151127) (lf 936833944576983060) (lf 5839151127) (lf 5839151127)) (node (lf 136905775538359) (lf 8560226106682844512324) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10537312397) (lf 810737553727979550) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 9371846795140289593372) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 1130534360702631992) (lf 6375989279) (lf 6375989279)) (lf 9445872513900345131196))) (node (node (node (lf 4630585349) (lf 3522847) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 918844280247222339) (lf 15772000427) (lf 15772000427)) (node (lf 5436416069) (lf 9150485876150976970798) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 1153029265873731592) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797121270128132100) (lf 3318163) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987412517) (lf 100067101294636) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 1130537656016338952) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 7674674287159932289060) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327059) (lf 13422362659) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639157) (lf 123158993305676) (lf 12416639157) (lf 12416639157)) (node (lf 6510256201) (lf 1044920335768289302) (lf 6510256201) (lf 6510256201)) (node (lf 9372063017957968232630) (lf 8781713142954398154832) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1843359) (lf 1134996726899245086) (lf 1843359) (lf 1843359)) (node (lf 1564735) (lf 9297933719155262193694) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1098986071620747332) (lf 843877) (lf 843877)) (lf 9445881521099734106302))) (node (node (node (lf 13221666949) (lf 3309873) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 963886874261880899) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 9371864823832450269238) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478797) (lf 6051198665889813790732) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1171471) (lf 3342697) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 11677581358) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034097868) (lf 1044920335097200652) (lf 15034097868) (lf 15034097868)) (node (lf 139104664576213) (lf 8707745999584586399782) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642887) (lf 15033172035) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 136353804124246) (lf 16711688377) (lf 16711688377)) (node (lf 1810635) (lf 1044925283906158628) (lf 1810635) (lf 1810635)) (node (lf 141303956300021) (lf 9076897093423981297774) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10773348923200854310916) (lf 1144008871808360492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 9371810767442782191646) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 140754334384208) (lf 1925283) (lf 1925283)) (lf 1157564759124213952))) (node (node (node (lf 11208417415) (lf 3440961) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 1144052852273938499) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 9298122889031309770816) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930401964) (lf 1153012773601722382) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 138550545711156) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852433429) (lf 936833944174329870) (lf 7852433429) (lf 7852433429)) (node (lf 9150688575524852891828) (lf 8781587028970692018232) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1220745) (lf 819740898585133084) (lf 1220745) (lf 1220745)) (node (lf 1564843) (lf 7822194192156302082076) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1130531060959739942) (lf 14832804045) (lf 14832804045)) (lf 1040507)) (node (node (lf 10847144907794593103878) (lf 1144009971319988270) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614467) (lf 7084360466799689891884) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 140754334613612) (lf 15638241477) (lf 15638241477)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 1335429) (lf 1335429)) (node (lf 127555698213028) (lf 1008906383028650038) (lf 127555698213028) (lf 127555698213028)) (node (lf 1026932878649892996) (lf 1144008871808450604) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577847527) (lf 1153002877594271752) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3244369) (lf 9597722763) (lf 9597722763)) (node (lf 167130062766124) (lf 105563719991326) (lf 167130062766124) (lf 167130062766124)) (node (lf 8707854109071898132676) (lf 828747552714588168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909417) (lf 1153029266813255702) (lf 909417) (lf 909417))) (node (node (lf 10537312389) (lf 11543085091) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 139650862661696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134423) (lf 1071941933398343700) (lf 14430134423) (lf 14430134423)) (node (lf 136905775440087) (lf 8707908145663846449220) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8117414155484147122316) (lf 864777994370547742) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 1134992876326469660) (lf 8389107741) (lf 8389107741)) (node (lf 15101321375) (lf 140749837656120) (lf 15101321375) (lf 15101321375)) (lf 2089087))) (node (node (node (lf 2483200005) (lf 3260709) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 112155421147203) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899512329) (lf 9372062977818008420398) (lf 4899512329) (lf 4899512329)) (node (lf 1117020816129425608) (lf 9002947931467330224136) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112710479093899) (lf 3490145) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864341) (lf 11543363628) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412361) (lf 140746616168456) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528306159701) (lf 1153029267752779812) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 47832447049751) (lf 13691543628) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 14227767374) (lf 12953526455) (lf 12953526455)) (node (lf 1549304248956272724) (lf 1071941933532561430) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2039929) (lf 1153055658985029712) (lf 2039929) (lf 2039929))) (node (node (lf 1843393) (lf 783720904101576748) (lf 1843393) (lf 1843393)) (node (lf 8523358271) (lf 9297942726354516951070) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 140750642962500) (lf 942183) (lf 942183)) (lf 141304359002361))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 846771849111306380) (lf 1135023662652096579) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044949476249731208) (lf 900825483825446976) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315497005) (lf 1153012773467504652) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789794823) (lf 3457393) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702859460757) (lf 136351119769646) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 1071941932861472780) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028053) (lf 8781587019075087368230) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782145171) (lf 16912449603) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 138553498501216) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 1071946881670430756) (lf 1827019) (lf 1827019)) (lf 141303956299961)) (node (node (lf 15369347237) (lf 900815587817930787) (lf 15369347237) (lf 15369347237)) (node (lf 17114325151) (lf 1116979577060179998) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 1130534363923857512) (lf 7315726437) (lf 7315726437)) (lf 3187075))) (node (node (node (lf 145136138895364) (lf 3178821) (lf 145136138895364) (lf 145136138895364)) (node (lf 96218744414351) (lf 98966515908636) (lf 96218744414351) (lf 96218744414351)) (node (lf 12248998395249496195084) (lf 9150539933640156676168) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735119) (lf 8781587005880947834894) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 112162400469046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319253) (lf 1071941932995690510) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827109511255) (lf 8707908139066776682552) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 101165137297544) (lf 85767142006812) (lf 101165137297544) (lf 101165137297544)) (node (lf 1466523) (lf 783712102304301084) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 1130534359494672422) (lf 14832738461) (lf 14832738461)) (lf 2056435)) (node (node (lf 15503581351) (lf 900818892459933748) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115943860034904130) (lf 9297969755648862617644) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 1130538762373087342) (lf 15906676901) (lf 15906676901)) (lf 3227913)))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 1204363) (lf 1204363)) (node (lf 127555698196616) (lf 1135007169977540662) (lf 127555698196616) (lf 127555698196616)) (node (lf 14430052487) (lf 9298276000423524368428) (lf 14430052487) (lf 14430052487)) (node (lf 16577781927) (lf 8707601867903835865096) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3277145) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 116558836432926) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 1130517864806744072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893009) (lf 9076861016248450646038) (lf 893009) (lf 893009))) (node (node (lf 14295408773) (lf 11677491246) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 117661166649416) (lf 1515577) (lf 1515577)) (node (lf 16577650839) (lf 140754333892628) (lf 16577650839) (lf 16577650839)) (node (lf 140204310421687) (lf 1153051260133146692) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551960982613777399822) (lf 89620801503262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980123837) (lf 9372062967922403770396) (lf 16980123837) (lf 16980123837)) (node (lf 1144037465621446814) (lf 936856482887630916) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 14093884496544365527102))) (node (node (node (lf 9463472261) (lf 3211559) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1144026466477916236) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 9371846808334429126708) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 1153049057083326472) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 3228003) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025196665124454420) (lf 136350985551916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448841) (lf 666609718919331852) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 9002947946860493013028) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10256777044239291965446) (lf 14227767331) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622839) (lf 16912449614) (lf 16711622839) (lf 16711622839)) (node (lf 778315) (lf 140747891458070) (lf 778315) (lf 778315)) (node (lf 8121147497) (lf 9076861061328427384936) (lf 8121147497) (lf 8121147497))) (node (node (lf 352291) (lf 954857684640038947) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 7896017198347805163550) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 1130531063778312272) (lf 1892581) (lf 1892581)) (lf 141304358969537))) (node (node (node (lf 2617368583) (lf 3309881) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 1135024762163740739) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214667) (lf 9298059838636526469184) (lf 5302214667) (lf 5302214667)) (node (lf 130307900154029) (lf 8707800028486463782924) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911371) (lf 3342709) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 105565196386356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 140754333827084) (lf 16309215443) (lf 16309215443)) (node (lf 136905641074869) (lf 9076861025044543668262) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782145159) (lf 734173611149213724) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 139654889193596) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 140748495478820) (lf 2056403) (lf 2056403)) (lf 136905641238713)) (node (node (lf 125906229502117) (lf 95662746656814) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575609) (lf 9371900839435329765406) (lf 12953575609) (lf 12953575609)) (node (lf 7852630117) (lf 140753058881640) (lf 7852630117) (lf 7852630117)) (lf 3260675))) (node (node (node (lf 145140366778374) (lf 3293509) (lf 145140366778374) (lf 145140366778374)) (node (lf 131404458746023) (lf 112160655638556) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323595) (lf 1144031961552699470) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485231) (lf 1153003977911222292) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 123157516910646) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 140747891392526) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975162423) (lf 1153049060304551992) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1302683) (lf 1116978477548462108) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 9150404801462079504412) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 1130538757541249062) (lf 6510338135) (lf 6510338135)) (lf 1711436586065756220)) (node (node (lf 127005875364007) (lf 963869282075697204) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 7822239236948668891180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 140753864188020) (lf 1892455) (lf 1892455)) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p41090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa875c72d0cfe174a874cb3d0cee2d7283cc44720f1439e0398ffaa1cb136429050e38d4e17e42e950e182de3a0286fc4ed07f9435e17990d6a1bb22bc3fd431b8c3a019c214431986320db418d50db807e42c2831c1bb20c5436637482a10ce1435e0de90d090832104404c8e3101143560de81ef21a7421c03e50d18c0a01840f850cf837a03c417581f1027a433642190cb91a62052172c06d084d0b86172836505c143260bd876f0b060f0c3ce8f690339431e0a5859b0a41431608d85730a0930ee22785ef0c6d2fbe3798c3b072a2fba379c38b070a0e1c5fb46ed8e2a40ba338c6f30b861bb2337c6710b8219ba861c4c70ad61282860c5fd03c542fe27a8566a17b1a9c37543018d4e17e437542ff86020bfc1c041138bfa078c0898127004a02dc20d50bb879a0c4a85cc5d100493ca685a8f29216a3baa794c7491e513bb67758eef0d1e3bb285bc869119d073e0dd80330492073a85ac74b0e8a3bc2859c12705bd42c604b80c6a15f025c01250ad8eea1dcc3e647338d4e1bba397c72f0b921cca838c36120e223ca855c61f040142a61e38ff0a14f039c116809704bd42962b4856b0835428e486886786c221d4433485791da215a850c6170f461cb284fc25904c208b4062509d812e031284dc18302fa031284cc4db0d65236e47888daa12f025c0725095838e08b4012509385da07c2848c01d0ba53c263a2874b1e11423e41b88dd91a62372846c29d0701422e1b4837b04ad42260e2861b0ba5421e34487f2a10b0da42b35083a1062bbc35d8ae6a1071af435f8b48a10301ec419c83320ff23c43fa507d8d12231a813c01b204d41ee1158282a0f3011420c50778ba61ddc3568566a0eb013c20c5073801e20c447787d4a0e3240c43048eb87120f723f4c7e911d541be1f683faa0db154c2b28498a0d706ec0e7477d8eda1df2834c60f0c6d41963bb906488630fb42ed843107f5419e343822b070141963548566a0c70acc2ee803703a141862ed84350c4d417e194883d11de216282ec22b013a038a82dc6e50f21416622d8476a0af052c2cd81a6819b16741eb87b28193032400980cca0ab15bc2008498a0a71dd42cc87270f6141460bd83bf01b2067a827c6e10d9e174a826c3950cb21e02825c8b7117221c2824c7730ae21b5c3ca504787961eca0c5c17909de062a3c9c5750f2541163b987910f261a9c2f985d28fb7013c20a47d9801e1f6c3ec50438c8611a281dc071207541063ba870b0f621554359503f8b461e7c81ecf67116140ee28f861d085540e61ea87b4a06f17bc2095035810214e444f87f8a06717740e75031867e1da2817c3d10f5d13e618b8521053a136409544f389e613e42b3502d830a40ae2d081b8a0531c242d88626a04f007c0725025854a0e02811c56f0939408636f87669e570a7418a4ef39e563bac39f8ef29e571d2c3a18f2aa03f404442d501d874a0ea40f1501b82a210aa3dac7750f692176469885ca033070c0288024a02f13642b35015888a402a406c8f1101933e667c8cf70acd404e2fe8051082d21fe457887ea02323c4419500f8a1a14e2806c4492017184c213483b81ea0e023f2c7e51075028e0c180a2913f234c44f5009813e0392803c619200b18841425003858e17ec35586f09fef075401248259fee2092800c67305113dde253882b8fd620aa3f8c7f11049224e7bb88929fff18f43414ffd8eea080430d861f0f693fee31084269ff30714100488f911e3fde48188b09feb044408f80249fe717343754ff184560a227f7c56f0a053fb62c084a70fe2223a7f5cfd50b453fa6310842a9fcf071431082009fcb21ec401c8e310053f8e481888e901f234c4074fe18d4e1ba27efc56b09313f763b987929fb723c443c4fd9903622ca3f5c7eb11251fc63f88fd79162168a7eac8f5116522663f488989fa721fc45788389fa30e6c7d04fcf8c6a115a7e6c85311da20727e5c22b1f253f261a78fc78c6a1da23d7c7750f5d3f1643c88f111913f0e0bf818301c93f061498aca8eff1af41c8877e9f7f18f43354fbd90a623b447c4fbb84560a127dcc6110c6d3ede115866503ae09627dac5c90b9a1a0a7d9c5bf0b821a0a7d8c7ed11f93ebe052864b1f413eb630b872c9203240448188d491af1fac46b4f8587263e127d5cf6711e53ea63b7858d0cee1e627ccc38f1f313e9e18e8fa586ea0a327d1c1c703920e027d0c22b04b93e7e23285669f3b1dcc1d486670f293e6e3b6877e9f331db435e877e9ef30ec47bc4f979ef60f727cac86d103723dc40d4849874208ac0e98f93091e09623ebc7d7109208a27c9c1d30742095a7c8c86d10a323dc4284f8f926200927c6c0bf03ba097a7c5c40d00493e2607f86b50a093e1e03884269f0b19543c04f83853a3e0611583a107013dfe0bc818a9efb0a545594f7b91ea21b27bcc29b05f121ce2fc84188d1720c4344c8ef107903ae34485c70d1503a6074801901d51fbe3f788729eef23644844f7587aa0f1c3e54f7389b214127b8c1d9043523d647b88f49ed71dbc7b54f6f90d63db648188249ed7163c0bd867707861e7c0cf8f69921620b645c882c9ecf240c4804f65874209627b1c901120621aa3f6c7ed10413d8655f80ad16613d7e25d85810b453d760bc838903153d6e0bd8585076a06727acc463092d3d5e324837b0acd) (q (ReplayFast.packedGroup 6 0x424e0cc9096a06b172c012500f80b601f242fc87911e2403a427c5eb0096111441ec495082d1e1602c807c8927124c24285668e0f17bc3c247058a2a159a100c26301cd04fe0c78047018901fe75c813f0b6a16bc03f87051d821c1c755820100b60bb441e470780fe00043fe88691146185439b85d50c6a1c1c8494705a20201fa187c70b0ba501fe2da85af221201fc2ea91090c260c3c1048eaf00021fec457885f0ffa21a44748ec10e8635346a48637088a3ad42f28ebf0e0a0b9c7f3884f1d85394e3558380909f00bc04084e721f640d2382c5b10b5e1c14195879707b63b0c3c187ca861f16bc88485b5061e01fe755805b00fd0c3e00087fb115e213c3fa88f110f207142ea91090c2635346a48637088a3ad401785e51d7e1a9c2e9863d0c7e190475e910b06123f9c729872d04c6145428d83d521e21ecc2b383db03261e0c2b487d286130c241878380a21717542d9878b0dd61ba41d084e70cde11ac1fc51099d76178480a8eb4a1f7143421550f790d223a245ec8f1117a16f2470c8ef11c1424e75f875b1d85403e3fa80789d0301e46a5c005027913f600f80ca827f3ae427e813e84030804757470788521c1c80744fd89fa184c31a84268e0f139c6a544fd89fa3b043838eaf04123aac0de805b0c1601fe03f87fb115e21140f782630c2609ac8798ebc8e0f13f476080010ff622bc42287071d5606f402d87338c16424a383c0010fea23c443c84fd1d821d0c30985eb1a9a352438382e71fce109c2228eb507da00bc87783fd1d7e139c0408ec2849f18f433640819d0243dc3c18255049e43647ba8380800301fc00080808e0f184c2f587f50ff623c4457887910be0ca415586370e0e11141f68eb48e0f184c2f58637088a3ad401790ef07fa3afc2738ec30f0619c227ec61309fa3aac02d807f0fea1fec47888af10f2211442f87331d5e0fec3834733a1f6442402d81bd0c2617ac19481f1055616e43998eb50f0b111431b44fd89fa1e14000805901023a343fa851f062223c443c8e528f0b184c2f5807f0fea1ff4478886910f2228c88487851ca6143429c84e70c6e111475a802f21de3afc0c98ec28f0b01fc3fd88af10be1fd4478887905ce0ca415587851d6a0fb439951098c2617ac3a48ec31d7e064c31b84e7088a3ad4882c3ed005e0ff2879c63d0d0d41d630786869d0343dc3c1822b1f2619c250dd0f30cd1064e35387830dd104fe75c8ebb03263aac02d813f1d5e01fc10087f511e221e450d900b088a3ad41f6802f07fa13b41fd8e811d820bcc0b38e8c87f70fb41fd4a1b80b606f43fa87fb11e222bc43c884503e216e43058ec12016111475a83fb805e0ff487784ed0e663afc1688e80827f016c309807f0fea1fec47888af10f2211409f83fb05d60bb47468ec10a3e443a1fdc1bd03e2182c8808ec0827f04fc02d807f0fea23c443c87fb115e211483a885f07f63a3450d82ed1d82147c7294a1b80b606f40f88a1b0652313430582ab088a3b043998eb487f7016c03f87f511e221e43fd88af108a41d43f988ef1022217c17583290556442a09fc05b00fe1fd447888790ff622bc422907510be06f430982e7027e07c41948e8d0b72182c1558ec122220fec3999108a0eb016c39b87431d863b0483a90fb85ce0bac729851f1d1941d60de81f103d618241318ebd0f4603aa0c9c19309fb082475742018ec23b0a0c9cebb032613f41004d4b89d613bc75a90751d0108061008e8d0c26109c2228eb5005e02043fa88f110f20fb487d42d79036209a100c1c503263f9c3098d4d1a92016403f87f50ffa1fec4788869115e21e4451884f1d86352c1778ec10eaa394c28685390a76168421384450c663ad41f6802f0e6643bc27682011d7e3a041ed86a705ae0b243e885d30f4a41fe11983809ca7184c2148731088a1a9c75a910d1d7d352e02c807f0ff622bc3f988ef1022217c3fa88f110f20ca4155910b0c6a439a27ecebb0e6e1d0c3a48ec31d823afc35390a12209064e0e2861305ce13f409f8e8d060e0c340c987079d6a11142134193805e064c0408607a0fe21e21fdc1510851064e6a68d4907da00bc1fe83fb09da020427384731d021fec72980f3115e011c42f8025065202641558381032604aa09fc2e700b201fc3fa87fd0ff61fcc4788869115e23bc43c88a311d2217c408832b06520aac88591111d82144429d813f0b0a0ed47618d4b0eb63afc35287090e0e181c81f51118c261c6c887c75108523afc2228eb5221b00bc877510b80b21e1475a83ed005e0ff41fd873309ce13b42398ec11d02394c2888047027a03bc0c7812a8f0b11145914733805e0ff487784e71d7e17b439944fd85ce071430987370e861d247608ebf062217b43538e8d0ba6016403f87f311de20447608ebf0d4e17b476186131a9a3524215850d0a2a146c09e80f11d0213f42b38643220913f627e87850dd144262228eb4852f06f430582f303e1080630a81c50402098c14b86570c6e11141fd8eb4a1db06f4175883d83e243b441e510784d207ba882c6931d7943ee1fe84ed21f5440e0278176a2031d5476150ff8aae125a87ec5d70c4d43ee0b18e80a1f309ac0f750f78f0643d633590f38b9a1ba2878c3ed052e1a4c11c8ebb1d861e0c335866f0b9a11ac37484e707f143be1f685e509d60ff2876c8ef0fe6) (ReplayFast.packedGroup 6 0x44ae5728b3d064e2c2a88ec5af20dd202640487dca1eb140c2ae8498a1d713b458e50d181221f62866c4ff10e5416e033842498f731ec09b8c4ca0b3019c471504d8b3a069a819c46501453e9e1e68fa69ffb06f44938d490fc221127c2c46f20dd3de604d848520853d5e02f912a920718140f7443188de10c247bc5f5082d23c61e6831491df3ed439548ed8c1e3ffa420c0dd108207ba472c80f001d10a6310842891c7184c21448d981a21f62469c61721d5044e0e1811291a3016c40b48c5838a3ff2460c7791ead22fe02b912a9173016c88345b580c216d245bc1bb206522be3b6904c915b1dcc82d48ab896641620cfc17b033d07360dd81cc83a306ec0e8418d82f206320c3c179030d06260bc818887ef0fb41fb43f987da0fe21ffc3ed07fd22a61908f78834305ec0d0419d82f606720cdc17b033507ae0de81ea83df06f40f741ed837a07b23cdc76f0f351e863b787a08f3b1dbc3ce47998ede1e62453c76d1f091dfe3b6877e8f031db43c0479f8ede1e7a43ac4352261064e3a78192905f21d4417482390ea208a431c8b910c5223645c88b690d322e444647e390d21f8a402c86910091ff643487fc8fc322bc3f048a1915e2282405c8af1015222e46c888a8c1b23b4306485391da214a31dc8f70c75213647b884c8fcf23dc3f3488991ee2222432c90310c921564818854914b234c472484b91c6212a3efc8e30fbd225e4718896900323c440047d591de1f5231dc8d10c751836462860c8b7b23042de4885917e16f22a4c8ad0a91220e454854890cb22942a4486391561522426c8a70a91118644284609097220c230436190ca0d823f3c86306c108a642682288fbf212c114403d8fce00f2007c7df001d1f763ee800e8fab1f5400747e18fc2003a3f1c7e3001d43063c185f321e9426630c8422a0fb070c86050578eee42620e7c5e3039d414e0bf90568f271dcc3c950518b1e4142823c775208d40760e1901c81fb060407e46b38eee1aca11bc1c7046d1eb63ba87ac8f631dd43d847b38eea1eca0cbc17d032d078e0e181e28c931de432447918ee61e423c7c7730f1d1e363b9878c8553072415441a782fe069a3cac7730f2940a61cb8f9a9fcf187488e4f9d87a2414a066c77501993b0e0398fe69d8315d47ce4eb5891a105a757c37506de0c52755c15d03e603a203fc08102d201fa423c14100491c0e21a907c84c31f4436b87ce83e318140de902903e101fe381808100fe019442386211d01096e12d836704c13a36223842680ff1c0c03f48cf80c206f487890cd21a1228e21a8ec2902b1874213431b80ce1434212407f81023a34755806100fe18147578847085a205418d8080908f3a34040807f1d5e1d2c8998eab037a181417590d1108e21a445188cf20c2189c75a85d5088e41e4273853906371434288831b1d8144ce899912d010144ce0468080a26300e4761512f8c32109a896c0671ff543f631e8668907b17d441e4f83879a3e0a410c82106c222e443250df88ca1272381c175010116c62d88702a17f166481c50ab8c2e18f42e9507d807241847e28ec2a05341f43134ec387da176c86f4ebf805e01f275ec19903713aee07b85669c3b13ec85f4d4d837a09d40f743fd87da0ff26a4c1bd03e122760de860511390c4603781c5062242aa0c9c5f3032502068968e1d1d7e01fc3118081043123a643487fd0001020603f844100021434039807f088235346a487fd10d2228c46788e91fce3af476086030e7e189c87e85390baa176475d84e701013af63108ebc91d323a4467807f05ce0c1476086030e7e40a275fc07f0c463ae410c40819d7e3b0c3ae8080a25b01fc311821ea1f306f487c512b8c0a441a894c09b0acd4496036842a9d7b01fc34e86971d763b0c75e90b78c7a1e8c3414f878c7e159a75cc0731fd139ae31e87830cd121e685b87fc80ff01fc2168eb90c263e1c43c80611cd63ae489287591d82182c0de82f30ebe3afc35287370a221c2447288d3108607c2892ceb90c2601fc216912520be3872893d08700ed449675c807f086e4492382c51b0e09230e42385bd10d2230a890c6131d013e1e7c38e8ca23b01c428f842890f33ae4309807f085a21e475550cf80c2433a870c56f0a0939ae75c861300fe10b4735905f80ce109a81fd0c503713a0621684269cd7085475c861300fe10b443cc073084d21862c1903e902f0bb482f8732900f23bc4034815a19e43823fdc90310c20d821fdc81511a61fe203fceb900fe0154039807100ce3aac7468e1d22420fec39b87590ebe3b0475f82f30c161444352870911ca23a446988690ff2205c74043fba24201b473580671c3a01c474680731d56015488e800105e61fd43fd8ec111e222bc43c8845220e16bc1fd91258e0e3ad2890c07300da39ac0338e1d00e2015489051238c62174a890ceab1d5e3a3488fc2eb22391c1e3098706a23b06f41348001210e07aa88dc0f109da00e40855107837a441a88cc6a70e55445e015807ca22b17ac12751138b9a1a1a03fc07f1c3a3ae4888c613089a109a87bc70921ee211a285c71b0631141e283854d0a15443e1cd8256a21717043435109807213b407883fd027a21dc408c8ef1021440617787088b6b16d42d7889d85d607c241ec04b10791cce0de87328a7b21e427688f1113a14f2878c0f10279))) (q (ReplayFast.packedGroup 6 0xbac07885b903d623648ad51d580ee1fcc3449106839b0acc0e651d389fa3b7c09c8e451cf6015c0f582eb1d3e11248c651cb9d12472c8e98f3ea36317f48d851d389fa3b7c09c8e45005639ec02b91271ead472e09c8e45005639ec02b807709fa3b7c09c8e45041e3b1c7a4860f005639ec02b87f50fe63f6c3449107233e16bc7a585ed0ebe472c2168636a39704e4722802b1e92080478e91c7888a41a28cfc5e7057201dc41981d089fb471c79f8e7b1e92186c27e8f1d04123c0c8cf85ef23960acc15a8e891e9613fc0278445083113f68e38f3f1cf63d2430d82091e06081c76391cb027239140178e7b00ae471c79f91d100f21fd480882071d8e17a40198e65238e3cfc27e85e9233d13f615581391c8a00bc73d8057238e3cfc8e880790fea40447ed83fd20de139c23582011d12011c1038ec720d608e40c784fd0255474609c84371c89473e0b18e88a39b1aac15451cb82723914016805700ee1fd480891871e9607442f48f1d088a465c7a651c79e92186c0398e810272391473d8057238e3c74017807b2396176c3fa8fdb085614344518e89239a41bc23585a1099d473609c8e4500ae01ec3fc889f0a761d2c0b88f02a39704e48e38f490c3601cc3118457084d47260258414a38f01cc0b2c1650d42110c79851c58a3a10aa8e1c139000239128e0c5dd006546fe2fe8051083546f604d9042a37721b41ee42378c8a08da8dcc0f709c946de7a4842b0d0e03ac28685cd0b823e743a5853909ce1bbc3db86f0a36b17342e086eea36700a402b807aa363014420c51af80fa1fd48088032a35b11ac83751ab888646828d4c8cd20c743740004f499e92418a8d3c5e9040146962f7844f2341468e02790cca343012c75a519f840e3b1a8c9d0151e39464609c843d1c89463e2f79172a1f3182487c4f499e92463c8bd9192a31f3d2409c8e451cf6463c78191910d1246641048edea323463c78191910272391402b919d8fe601da8cdd1910bde013c10784171d8e11ac12180aea32304e4722802d041e3b1a8c7c1391c8a3d248c78e652322009c016802f1d8e3c742f8919b0fe60004216843d1d6a3cc28cdc1391c8a1a248cc8edf232b01cc80a5191827239147a4805723221fd43f990110d12466476f8615232a081c7a68ec7232e461c7a551998c1222e28c3c2b5230d465e2f6875b0c6d46567a4844923271a64798518f827239147a4826d00ae00a404891910fe6201c06e84a3231e11247985191827201dc722518f8272391402b8f49201601cc03b8edf0fe6182434488b8a31b01c4805518b88d646262f4906ea2f7184c8bd517d8c1200a48be51878bce07428c2c5e91f09460e09082dea303118c324517f853a0c5a80fd01f065145f613a90d4a2f711241725179a01a3cc48bbc46f228d45ce2228416a2e31f543ff80aea2df11ac26440338066090c835516d80720acc0e8516980c20bac6a45167853a0f3418b512d8a961482849c5bf084d3ff61d08fa09fd304847b9489d828a03f2250c03b0bd2080415988810fca074218dc24322e9080627683fc827305a409c41658d2e45b209cce9f027239ec02e806702ca3cfc226820b11c63b7c286821304d23c0c17581eb1086432c878916882cb019c0b285ff22ce109a0b2c0670272080428681651fd23b7a0b2c50d02ca416a100ce9f04023b7c0b78e89219e12820b2c42d02c90806046912c827345c418d8e65094204e439b874b0e923cfc7a585ed0c2618da09cc0631d3e04e404b889d10b62164808868921263ff479f820b1dbe018410081ea9ffb3ff4763509380c60b9c1758edf04164584831d16f1e7d2276763889d05ce418c1758f3f04163b7a831c31f00c6188c10b916122dd3ff68319168913b0ca415991688273025c031820d040a08447818edf1e7e0184302889d05d61d2c42186892196231c8308f1d203203bc849813886373a7c7fe8e7b011a0c6c03180a51d8e096c0198243156645cc78e84a1008a05bc18f8ec71d1203c41598aad039a0b8441b85f9101e1064273810a863705bc74481751e0608141088edf1e7e181418d90cea2eb17a48358fd307f945ce21784351e62403479f5171889a112c0f88f3ea2df1a5c7a44ffd9ffa45a2839c36f04b93ff60ba8ffc8fbb200c3ee4ffd80623a7c078809100ba3c0c8398ec71e063a7c10282111dbe0c6479f82eb0c0a3ff2839c031014a072c0dd82430566096c48d907303994446033911082cb111c0b2516da25e3d2288dc03907da03c4472911aa2d7019c805516982de3a228b3c44b03e31a8479841659e3a39ec02f860502ea3c0c3a581f10e060bac74481651d3d12860ba8f028937126c2a784a0a28f00e48a35165969e2d548b1c523168d4586140861b1ff1457e1e78316a2bb1cd427186af01f9456e0788138a2b31b242e95157878a0faa8aac29d05b5454e1529056a2a308cc2e9514f81fa00928a6c5110e11452e27f841aa293171c33448ef8c2e23ba7f2c5e1012200d412380af1fca41ba8a3c4ed07f145163ad90c0a2870f441c051419f6a1cd289fc81b1eb944f630c842aa277219440c453d8a7a21d289cc08d20b544de2b4850283e3176c3a581f0822b045407e51358bb21d1c3134431806a10c2899c5e507f9202640480dca26317bc20b4c3381360312406c80d1025309e6198137184d) (q (ReplayFast.packedGroup 6 0x215c43752898ef24a1e3218566a50b071c0e2828282b705540ad8024a507160c3b7817910994a0626c8502a4cf0b64933527f84620a2293ec6d10dc6174a93dc4570c2610aa7a4c3bd1e913f667ec85a2a4f317e48d1841924ef02f40cb52758aba155c29052738b0616145e7527187920f5c3e8525d8eda4972937c63f08d149b61d58790a4d746f42b352398af248e2934c11905c1499e2fd81e2a4cb07d410a5263867607e410a526187aa0a2e38985990f610a1e145836f050d497e0f98318a4bb48443c05249804a173c2344c4d8e4e492261ccc4d187a0c9461c4c4d864e0c84626525b8236140a92cc1f324af3abc14252558b2a1ef4929c3d50f65494627080fca49f0e7c7ee524d8a9a1482925c679248d49260a88316a48f0f0c2c8879ea3cf03fc8f342d185a21baa922c76f0df20a6c851879ca4871ab427252418d5e0c0a800c0cf200148fe38a87b08f3719e43cd523d83e60a1291dc29b06460aea7a4c5831e9148e61d58fdca46f3d9c8f9435f86be08ec15d4fbd8d863ef291ac45b08f148ce3388f0aa4631f0c917c6d90f2148b62ca87b4a45707f485d47e18fc216f2914c3b723e316248f85227876e1e728f9c58d23e548961c886c31f35488e2b683a90b2a1ee41e88fdd0f621ecc32e91f6a44308ac1ea8288a43f163c1e191f2a43b074c16d521b8cf21e7a90cc71b0a41485e36b9208a42b155c24e52138bea1062908c86311f9483e2c88f4aa41b1414905c55d093948261d487c3240f15b43c852059d5611d2901c45b08e9480609085049203240435151ff85363ef28fec1e505ed3ef61c88fbd1f3547ee42b8828a3f317e420b50598df21e7482c874ca3ef185c82251f589ba03f28f9c6770f3d47c637b879ca3df163c06c81a0a3db046416f51eb8f0609628f4c1d305b9479e35a82de8957116c25551e580d600928f1c083043d450630b9140a3c30f0c3ce91df9ed2067a8eec61d0845224e44984a4a3b7163422d91cea3b3072c12b51d7814a192c12e51d38cfa1e7a7decfbd0579474648288f50efd473e3cf88930955470e1ba8258a36f1364280519b814a061a8bcc6bb1f35442635d9028a15f3eac7cd50598fd2241a434c8691215407e1e382889e9b1c043ce4f4b877a3d2637c879c9e7f0abc3fd4f3185361fea78ec38d015a3c0e08481869dbf222c40f4ec78c3a417a755c86911f93a7e234856691ef140402788f69d1317cc3758e658b9a19a2722c12d0dea0c5a354c1f3050513ee038842483e317a40194195889a41620b2d187056a407a09cc05700ed03ce023812b02fa06542b340ef9e9213ec88f8165088a3c7409c8e45005e059421681f11e92183c27d806d0892466c2158f310fea1fcc2868fdb20221a2440886a91d8e03bc74f80f31cca45e48e740f382ca081c76f81c30272391401781f109f6012404b802501e6055474480ed0402098c2d781ee81df05941078f03040e3b7c0e181391c8a00bc1f681f109f616d4175910920de04f4744846f01de01348578e648d5304e4722802f085a43bc7a581650c6a18cc27d8f490bd246140e8820107fa39941558e8909ce025c37780470ba21aa47da80250b3203cc29041f19e92059430784fb0272391402a805900b63a7c0f88ede82cb13ec7a481391c8a059402a805900b63a7c76f861b03e30a047618eab0855059679f81651d1207c47a4861909f601b4740911f0272391422191c2860703d415441659e7e3d2430c84fb00da3a0421583031d8e04e472281651e3a00bc2ed807d0fea1fe486e8fdb113e233487783fd1e96139c2fd82d9236e1cdc3a586ef1e063d342e686a902ce1a0c3d38520a36f0c0c76382d91e7e3d2430c84fb00da3a0431386051dbe0a041018ec3236e3c0a0b2c4fb00da05928e5c06b22c1470e46c8f1ca33704e403e8e44a32700b484091c08607072c27d8f49027201b41818e65012e086414080e686073cfc7a4861909f601b474081391c8a00b40e591c1043e086441c916121ba0c0c03d80591d3d418e8318838a323025c07351338b2a1ec288fc06d225d39ee42f90ee91b300ac88b8607114505960b28f3e910713c489944fd89561fac44144fb91b205c478184fb0272391473d805709fa3b7c8c8911f1d3d46460b188d8a2b702440f590cd81b61f6609787d889f713ec8e88f1ca0d31fcc6f6c689117d13ee27d8e6520d23cfc8d28f31232237b2834c1391c8a11046f6d1c309fa3b7c09c8e451cf61fcc3448ded117e3cfa6f6c7f9113e13ec73288d9009e3d2430785ef234a3cc48c884450832139c211850d0a721cdc83444fb91b2013c27e8edf1cf604e472284fb1e7e18146f690cd1e9617642208745236621e43134ded89fa3b7c09c8e4509f63cfc3028e7b085a46cc3f9868900ae35248ad8ded1e05444e2e49112a2b713f476f88d905d6058c74f4ded82e2236227dc5ef11b23d24307804f088a106427a84fb0aae402c21180710a4113ee46c85ef009e111420c84fb22e63d243078e7b027239140488029014a015c6f68deb093a3874211859901d6098c03b87f50fe62004344919b23a63c0a46cc4fd1dbe04e47228e7b00ae3a2401591cb1e0601dc3fa88d91fb63a7c8ad85af0c0a3cfc038919323ab00ac21b8200a2b739ec09c8e4500ae13f476f8e890056475246cc7f310221a243fa81bd22d2) (ReplayFast.packedGroup 6 0x1fd47ed869717ee17fc30285db17e52fde34b802f0bb61fd47ed83fd09ce2fdc6fa8df9032637c25fbc6190c7a1a5c3f986890fea3f6c2ed8bf3117e016c0f7826325761a1467f87a319f918062ed818102fa18043138703119223347ed901121ba00046448c8d006a07c41fe90ef1922139c656804d17eb0b6409546018bfe18043018bf70fea2ff40008bf497ef3f6c5fb4bfd800232a25fbc6050c0618042ff85db17e632a45faccb1216e32d25f9c02f221a41bc1fe846b09ce2fcc6f88dfd216e37fa5f9c5f317d637d47358e0497d717cc35381931bf2360c5c4c63d21112db62fa81ce90bf180c39f86268bc31e0c1bd8369218219c40ee825688e706040c190b8839f122c20b40338302060c81a400980120da41bd825d254600cc6d381cf194a010c95085530aca127c6698473225e112c55a846f1b8111ce0048de32552002495181cf194a010c6a980331b4e009c95080411a2a44842769174839f00241b4837b04ba4a8c0198da719a6009c2398d53009a073c6e8843910be1784451c6971bc5178695d82810bc235c242fc00906d20dec12e92a30066369c0138cd308e6354c02681cf1ba210e468a8cf500ae23620e7d121039e1fd47ed8d151b4e05f42a985610a06451c276846f1b82112460780ad171111ce42f84731ba1217e0f8883921ba10e48d9807b0d2e33d402d8de325760a046b8447383e220e443f90dd224246cc8c28cf522f63702019c02700a2011402792a11aa6329468a8033039d115602c8076839f000409c843d088233d46e0917b1ba100ce66987f5202241ac8e081cd0bce37446c68de70ebe1c1a004d2a306d20dec12e85650aa6073c0048033048e11cc022849f11462db442f845525492db61238bea9147154c0228565093e00cc0228247099a217e9578ab488e7073c239912e8baf02440574473a546073c004836906f6097401985d70aca154c45183f308e6127c42f48a39932113c34e8ca090bf4a8c0e7800906d20dec12e8033048e2ad22ebc69f193900ce2b28553191201140218041093e4a8434e8ccf0066175c9578cbd1996154c2b0850309da30422ebc60f08aa465c66e4033997a330c66583690aa60ddc2b08cd905c614245fa4009839e4a8c01380090c32217c66785d7114600cc41c842721ba10b400048a3804e06040c19019009a332c65e8439114623a6474888090bf002480692b280674a848358cc28013073c00480330c32109c216844310be3f0c34e8cf090bf3f9495245e180b6181486a44c9a0c64702019c0090d3e1a746de4009839e4a8c264900d0bc600cc41c90dd106a200c123802710be10b403b800900ae02bc23885e090bf178c019883921ba20d44018247235e46cc00480af08e24abc6778445223d178688f8cee8993073c12392a3004e0da41bd825d0aca06042a985610306132442f9019009a17c40ec820f093e2fdc2f084731b0e359402d80770fe61a243998db30d4e1d4428186ee8bc3183c1b4855317e62ff47ee9197085a2db46828d0b00b617825b6c17d16da154c2b092b497fb05f45b68bf30aa6158495a8bf306e20ddc6858d09181a304c37583230d4e0c545fe4c0d8c6a10dc6064bf78aa6159424f836902fa15843ca850917ee2fcc5b68c1518221b0c0848d1897ef11cc6c38daf1a160adc3298bf690bf091c03a802706d20dec12e85530ac2350c10a805b10be1e546ac8c3b08d611cc95b8d470c6a013c28290369877183c03a85650aa64afc960849f18761d846af52c1982a357c3b08c1318761af435d805317e604a4608485f8bda1d7c95b885f257f1a7c03f485f8c1e30ec31b8d47085a17862f0885f20dd4ade307847308e2351c61d807e8993073c10384c921e3060c0bf828101d9132612392a3004e339c8788091256e1fd440080af08e6351c22784c8a56f009c09c44c988d613242d58d5e9fcb11cc7f250f186d20dec12e85650aa6127403f847115692fd627882b917e92fae2398ab4839f0dec1b881cf05121a74349869f1baa45ec6e241cfa5460da41bd825d256e1a4c0e74ba980b243c20e7d2a11aae178c66b8027039e20d441c880321ba21fc5d48045195215942ad85530ac2060c0bf813901da33e25d4ccd7004e15942a9817f093e36ac2398beb175241bc95f808719514afe2b2855b0aa615842198439015e37146ea80d122f633e295bd2a306d20dec12e8565030205f42a9856103064064026849f0d2636ac66b8d1708e6091c5b681d917e64ad6084850318214a8e0c08183256a4a8a954c6971ba14a8695f92a119a54a8e954836906f609740c08371030600940e2828525764af495192bf256e334a95fc243048e354a95ed2bd04da09a46ba52bd8aca156c2a9856119d209ac67c52bb830605fc07652b99aca09a467652b7998e32ec6618269048a4a8a95ac1c300494ace34f8ccca1ab060c0bf80ed04c64352958c3b507b94abe957847108da332a957cccd08e63672954d2a90306060401285cf0b964ab61bd83710d0e4aae7e18282a55306040c192a7838a0092952c69d1b454a8e0c08183136e0092950c245198522b62b883a511594a7e056818ca53b07cc94dc33b04394a660909297868e05da94ac52f0a622c8a949c4b3015a063476f9234a52317d42f98500a51f3e5c3c0528d8b361c6c0ae8520a5170ec417a83dd10df)))) (q (q (ReplayFast.packedGroup 6 0x364425892bd1be2339c1218df5238220e443f8de308624ae26f1c9191bc537d667882691ad9339e6a1826919cd37c631e9074896336441b8837b05060da468c8257032605f425885cb136e259c05689dd1d1a41b2258c7dd06e20dec14181930302060c25880249bc706040c18045004936461b8837b05061f740c98cc7197609a46c84dd98f6e1e426c8c181030612c46bec91d004912c62b28553008a12645668acf0962022c5654d5b8486351a68cc1930302060c610c1c300860092609c2570cd91f767e18d69199a064c1bd818106d20dc40c1828319de09a448e80250086095c03f82431555181e1a382148bc30da42a986371826085218dc02900f10b4603c860707f1064e16881930bc236f418d86991ba90c6e16881930bc232846de8ccf0306060418d81c5004a009c00485650aa61f7424c8da31842353c31e85f71ab530862198c208fbb002431e81930bc2333c0c1818106360714012837b06d217d480c82571a9e06ec121866d009e34446508ccf004e05f42358405081a447c6788ab914e6246c02b80910bae040c3ee45e18306060418d81c5004a0b44004837b06d20ddc2b085eb0bc218f4844820704ae19b4335906d080a1c1c214870d19b31b2435945e18636082489085e097e710dc21e8d9c8bc30b442f08dcd0d3237e22f0cd190aca0b442a990150932060c0c0831b038a009401380090ac22fcc66580010fea3f6c8778cd90eb61e0c2f08e890252140a5f9cd19202a0c6c1688bf31b3a00043fa901103e2081c03f4bf385a234642b28553202a12640c1818106360714012802700122fcc6c380010fea4044103837b06d2095c6a3866f230e1e0c6d74bf388de009c34c80010fea3f6c8c291471aae013468b4bed84ae19ba18dc31b22420b4418d80090bd615940c0855303062fcc31e8bed0386406401284991ab707543364bed80120c6c5f9863d05a217ac2b2837b06d2154c12b8bed093219b25f9cbf31a330b44606cc9d0d3232a25f9c2d1063600242f5856506f606041b4855303062fcc663805b1ab6346424c8cfd00f61fcc34490f9181a335a68ccd5b17e6331c02d831b0302060c80c84451a32304466b807b210e43e26adcbf3198e0b446668181030610b42198ccb203234646088d0919ad2fce18d912117e534661b4837b0306060480c825706360dc488f8707050608541a78cda9a13016c89390f897e70b4418d80090bd615941bd818106d2154c0c18bf309323424606c63d181a19b2684c0290302060c5fb81c3004a0134684805b00f61fd43f98fdb0d1243e46e28dab22ee345a684cbf7030606040e18025009a35a46b28d0508de00043fa8fdb228d2fde0148bf71ad235946a18c2183e23f4c8c24bf78052016c03d87f50fe6404434490f91aae07c46d54bf3a02a0c6a5f6c4450e0e08541a78c2086370b440c981810306333c6508dbd1ada0c6c6d1901904310c6e02d802908de10cc03d87f50fe63f6c344906f0b5e22e40f78bf319e10b460c982d1201a333c6ea8ca100520c6c5fb8d6d00b643e441f88452022437403d842d01da33c45f68033009e01346d181f11a9d2fde0c08183038a1884012804f009a368c6a781f1107243745f68fc319e12fb674091b28637064c8068ca105a206040c1831b17da40645fb4bed8326403465082d1063603b46678cf11baa368c5f68ffb1ad92fb602b843722f90c6e68885530ac2110c2818ccf085a110c6d184ed0636353c014800900021fd43fc8fdb113e220c8a38dd908d62fb411c866f0f06377a5f6c1830302070c012842d1baa342495d8cf104da07545f64d0980120dec1b882850c4210ac2868ddf0a721cdc2f0431b80520c6a606cc0d04ad33f6014802f1995336e66d829305222ac266dccdb155533ee7f9866a99b70a545644c219efa2c1a278c4f1056e3082658c1810306009261dc33305bd304e3b0875f0f210b4680682d0982300b40148cc285a3002460882d10326333c6508da30052304c6a781f10bd220e486e8c0f235e46cc02d8cf121e235b2609cca1181e186431e92ad1826015c8788cf0982717dc127846b05a2368c03d87f51fb641bc2f28dd91826451c6884c13809a499a608c37b06d2095c0c18181181b070c7fb419383263034607c42d225d30360c984410c012ff634b8daa81db0dec1b8818302fe03b480282e485a317d41684bf79ff608625f9c26325752fae34b8dc48c031a5c65445b18c2e42da264c6a11939064e300819319321a5c65486a117d632720c9c0090326132466591a90d2e36ac6db863d17e61fcc4708619085642dc341850d1b661e5c30185b110bd2fce8d98fc319d91326004837b03020da40c1901904ae132434b86a119ae33345f5c443225d13262648183030240642fa86970d42355c03f82d18916093a0c9c00906f606041b481830e6e1d2c3a2873f05a2406412b8beb032633646c88d5923261a5c02d80571be235e467d830522c12fae66d8d5b23261a5c02d80571bea35f48788cfc8327060c0c0901917e6064c66e8d5f23261a5c02d8bea97e7060c0c0901917e633742648d5e97e71e0c2fa8181030619ac33785cf1f150b462a985611b0e36bc6db82d11b65180600483f30c021cdc3a587450e7e2fcc2a98561192e32b465a8cb105a317cc0c986a70f060b442814bf380121804000873f0e8a) (q (ReplayFast.packedGroup 6 0x381467388a299c333846b44ccf90ea00246678cf786f60dc495584c899c333dc6774ccf90ea37ac95e8de700ae01ec451c7f30d12240c6674875811639ac02480470c4201cc2ed86a1001246a443a8d031a1e1a5c2478d170c7a43c4670805710be381468d8239216e228a43ac0010fea3f6c43a424f916e17cc11c824e9bd7033c6f3c6970aca156c2a985611f8633e26eac17f212d37466a38d0b0bee094c0f182cd043937062f9866c9ae3123c24a8d9c9a5f094c0654cf7a0d201ea21fccd3087e4112669c55b06e20ddc2b086b30f061ec245fc5db20dd10fe31e87a30d09022e020807500e6022c10c40db88862db2045c371008201b41bd8073050601c402a80750012087421f84c901b6022c67b869719e1022e04587f30d12333c45f91991ba9333e6b686971ae911562218d1481b700242168d1519fa334c06d84391aca349c45f884521ba115206dccd319fa333c6978d6d1bea036a669ccf1087233b221fc075008201cc10e837100da0dec141807100aa334c6b88cf1087e33ba6b8cd71087e34ac6668d69005240526b8cccf1a5e35b46fa802901b7024406d4cd380da01c4039805519a6333c6978cf11ada37d47f94cd380aa01cc038806d1aa6334c95e8acf1ae233a467b8cbb1b4f00a46844d718116128c3f98ded1ae9354e6778d2b199a35a40458029012237aa045c07b2366022a699cfeb0f013456245901299a713240044ca58c321a1a613c011007e01025fac48f21352ed66138bb491470da42a9866f0cda17cc3c847338302060c2e7802481e7185c343400991461ccc6e0800908963292004ccd31b4e2fd46a9803b114610b4004807d1a6634545fa8d531146334c6d385e9007610b41bf8565030205f42ad85610fea3f6c80883fd03a2139c155812b01e637f2004cd331a2a015402d8d711cd6011c0044d3397ea354c4518cd31b4e17a401d842d19eb23a41004bf597ea0044024800897eb228c3998dc117ea11246e84bf591462fd40468ca497eb334c6d385db0386228c216818102fa060c017802500aa236468a807d0fea3f6c1fe910d09ce2fd46f34cd38e66370422188a3914633d44518d331fca369c45180110e6637047c58e81194a00b40148d5319a617f475a4f8b9146020c65287331b823f946d38f8b19a602447fd8d711146015480250158122401613480db81b646727fdc073114533d60368cf49a6701c46994ff3805246cc04880db0fe53f9645180731ae23f94451837b06e201b467a828304d22b2a7f2ce81086e32927c7c26905d604e484381ea9d03019c451ce811ba244bc451468b8d1641aa7c5c04b091a426a7c2c37b06d205f40c180c50192012412c4e818e6640346e04e6b8302060c0e28073004938162f4803b1b1b420483547339b1a1ccc66984af06f60da46ffc2590aca05f42a981830192030c02584969b1b1ccc66984af0aca06042a98183009237fc02a8e051cd635c4033806d00e2329467a8d331d02369c01782690d4201ec6e887f30d1207ac175820f1b193a06038806d1c0a39ac74086a11ba13a066998cf51ae20dec1b88377088a083c1418d8d062609a41758c249c0b381421e8ca49c0b019c7024cb18092070c6584e6b80e638163998cd30306012425785530aca06046ffd019092e426a399c73319ea029403680088e6702943998ca500ce0022399c0a50e6601cc0204733814a1ccc25785650aa6127421f84331ba2369c2f791731bfb004400447338122015c6b887331a6600a48d98deb8fe609a406d47339ae200a402b843d23661fd43f98fdb1bd61a246a482e70e6537ae2d786050c1637446f58fe7088a3e146d3473380ae06040bf807102c2147c07787331bf9210613a8609094621026fec16b1b19036e0de88070d1207bc0f580db0b7204bc3ea4df984d22b326f1c591033d36466e290f91ad134661cb878099974144661cf6f07b932f62518cd699133d845444c2182fa05fc0dc4c1386860faa606c3db0371239685b904483e301040f8806d191520d6472810a83e301040398c9304d20dc4067837b050632241b481f104ba32941238aaa90071e8c29047dd89462b3a0f8c1f10c2601040398371019e0dec14187dd089243cc60647dd83e217ac309804100e218dc309855b0ac2108c65a87550a41132630c90f283e3064c0208073192632847ab883f1fb6087410c837b00220da40b88347191a21d464c844320fa404c245825c8327132465040ed8c3643ca045c02b02e232f2020c193011a00241b4837b0082095c0ea803303ae070c2398c130cbe174a020c1930302060c61080090326022c0e78181030601043ee89191a31010666180350326022c00481cf18260104665846b03e2090c41a88030bae03b2665c435201a353a020c1810ac2060c7c78ab300821f741218fef21d6340a218c03b0bd210c40f840ed8326022c00481cf1f8633b421a8ccb19e244bc0764ccba01a022a661c0090326022c0e78ccb19863644665817502de33242508cbc9b2310d48068cce9ab7148482d4c138326021c0c08183182617140124c138302060c012800906f60da40e185cf1825073e2fa804508a2073a68cc087004910c67e9906e8117064c21881c50302060c31080250116109a3eecd5b199512c619f81510e360c5a218cfc306d20dec68c82570fba064c00483710506) (ReplayFast.packedGroup 6 0x323428184ed1861093e03b83f901da32740c981f10012213c64c842f1cd6081c0238c91191a12841048c9683270fe403b819301db132403b83f903e200241bd817d06e2123c2d780ed05060a247358ce1004e011c0248c99181e323464880c909da08e48ba40ed899201dc1fc81f10012093c0768615040e13c421f8bf489e308240f88c8b195209b465a8c97234a326430a83690aa60ddc2b08e6b0892011c8cb8c8d0a060b6c2788cac81db01dc1fc8ca10c02093c0768008849f16bc03b83f9001207c42478cf719521a5c65084490302060c2f58613049e1ccc0128669038617822d7c3f900ee07c4004801117e91326036807707f237540f843f9984e06040c185af254e16bc020817f212e16bc0208c2700122fac0c1837b03020dc414183f919ce35f21fcc4c9085a002461385af00822fd484d846b092a060c0be80c30472022c22683f91b4516be04284c88acb020c02044c9984e417c0338032811717a4045444f82d214821fcc6a11b39022e01d8882810300ec2f4906a80ef0fe4045808100120dec1b88e6b09920104038806d050637c495e844f159e159403b843d1b8901de1b8837b0506010402a837721f2211486e807706262b1c2d784a31a560bac6c445af99c60bac6754077808201541078c1100ed15966b48ce9094635d2227c08b1cd6002404083f9089e159421b8d648acb02041fc808b1cd61324020806d00120dc41bd82831be2113c5b684371a1236aa264c3f9085a002441e8bf30012022c5fa43f98116002404085eb06f606041b8818307f22db43098e6b089245ec141863709924af44ec802500aa01c45fa837106f60a0c95e89d713b60ddc03d87f50fe61a24403856521f2331c6748d211b0622e43b08313184915962b2855b0aa6158466b8d7519f2456c69b43f98fb20fe46ea808b1cd616bc02d805719d116be1b8808b1cd60dec141818303020fe401281c30e661f640408009109e184c34388a287f31f640408009109e022c735837b02fa0dc40c1805500e201b41418df1257a228c129820f019611ac5fe802f00f61fd43f98fdb0d120fe48378bf709ce16bc8a281ef1b052ff66938d651b56361c30490ec97ef00bc83785af0bca07bc6bc48a391461a646ce8d91005e434a451c17d0306355c6d5802d1c0a01ec11c87f501963f6c8c547d98116002404085eb06f60dc40208bfd114639ac03691730fb20a0c8459115257a2fdc5678cbd19751f66045804117fa228c02a8009010217ac1bd83711cd601c40369173050633f403d87f5041e1f646638cc119763e3c66447d986ee0dc4189817f199a35946908ce907da11bc048893515361f6457b4ccd99a633346938ccf19c5334e6c38ceb199f11bc6fc4ccd86e20ddc18f82eb1f1e0c4c676846f15ed2ff602a8ccd1cd601c403680291ad234ac6a98cef1f1e3622451d06d008200740458009010217ac1bd837117fa184c735806d05062b2c95e863d0d0a174c451870697fb41b4222808097d705f40c1825301852db6016802f02fa060c2278cfd1a8e123c69748e580d6425a0e6c63d06d2154c0e648b981224332451c55b06e20ddc2b0870b0f62465c3594883a0de3f4c835444f889e2db20e6c8e519a5022e0088041010201d4004808b03ca093c02d86130092011c0258027002e004400485eb17e607344418d0300f638143fa87f304723f6c344918921f211ac88a8d169107012c5f9805b222e1fd43f98fdb0d1243e48ea8049001216bc2f481ef1aae098c21fc0170bd60da42a9863d0ba61a1421f88758cd202fc33541cd97e6016c0048d0b1a8e445c684919f0fe636ac6d786890c7a174c3538db30c1622e486a8cec81170204008900d010200440208049011621d402580271146082400087f51fb640440e68d87234e35120e6c0110082012c023804906d20ddc16d85610aa6140c0138009039a351c44191471ab211ac6af875b0f063a220e6c00917d607348c382391b5e45146db4beb8bd245b2451c08b0022010402480471a06012c68585e91a1e009c040800900021fd47ed9011231241ac2358239222a004402080470d32345a43ac08b0022010402480470096009c6b28d051a8617a467a424f8c26004402080490bd6112431b83530429022e008912101030204220808101160024216883d086e368a040c081114635b402d808b049e368c017800902fa060c5f5801100da21d4678807b1a9e1fd43f982531fb61a24065910708d644725f5c081011606040c18beb1a9e070c024802497d7022c45180811ada016c1278da3005e01ec3fa8fdb0bd221d402382011a21228e040808b049e368c7358047009234446a785e900021fd47ed91d490eb093c6d185e9005e05f40c1807b1c0a1fd411c8fdb235a032a127c0090096125484d4081811601d4004817d03061a841278027005e00b40158e6b1ae237440658ce104a60202127c6a10116002443a8ccf114633dc66780091ae239ac878804b008e01246768d0b1a8e015c03d87f5233e40441278dae9147022c43a88a31cd6012c5fe48a381161a8443a8ccf0012228c6708bea914735946f5805b114601ea670c5f52355228e95e88a2999f0024008805500e601b467080db00f635948348cec90eb1a84045800906f605f41b8818310ea333c008805500da0a0c670848f0992032c11c825300f6))) (q (ReplayFast.packedGroup 6 0x496a8a8c39722a14a8647f877ca53b23cc949cf6718614a3e37482dca4f318443da5277835a03a26a7c5731a9d49b6308872c89cb13942b3526b8b160f0c618813722d9499e1628380a4c703fc0bb525b8fda339a90dc6350435451e1cb9146a42b00fc12b51e984560a0c7dd80cf0ce647a46f1520d83be240a900c1ff05090bee8fd82faa3db10b431351e99ed2491a8cfc3d5233d479e38a8bf6a3cb13ac77451e187a63e028ebc0bb04ad37562b98dd4a3ab1bd4096831ca3a711c43c051af853a44847c18777235d472e07f919aa38f15bc90651c3a11e1b1a037c59d07ae01ba8e0c38b1f3546ce39387b48f371be43cd51af853a3e0c1e687791a5d46b636f91a982420b828d3c6812071467e340867f1fd5467636e81db05c146660ec82da86230764170406f862201bc6f351938dca34da8c5c36f04bd46260f98bb4a30b16348e9517d83e60c528bbc169253945d66ce890ca2e732448b6cf69033939166488e45033945862a6855d093d457e1e99052a20f048414f9106a2b705a440381b8a23b0edc88e5001a48e40046f151518f023ec4673514b8a9648528a3c8f510360e846478ce70f020dd48eb514582323f4a893c779045e0e02890c3a103be1b7416e511d91e623fc88bcc111b39211e0a388469fa703047e9510d83be442e36e82e0a20f05048fa50f1825a4392876c6b5218b136486250eb814a408a86ac181053e3e0285bc397216e3dfa869c62f0dba1d9a81ec0e1207943360ee811d05c142fe76c8e9905d63bd285cc12324ed42de7d89028a167019c0bb50ab83ba4272845c4012501421e0ef825ea10b0644060926aa1030dd414244978ade125a83ec3a3216541d67b7819ea0df04b40bb50698c7a0962462c3a106ea0b1412b4311862223140358806a0c716fc885406fa396231403781a6a0b30dd41b3837b1e9941361ba836705b940f606f8024a06f18d43b5503585421aca802c2a10d9a41027fdc713217d3fce14f80249fd70e847c08fa30542174a7f2c56f0802354c2804fd38aee065a6d9c7251b653e3e118828c9f170f543ba87250e3e3d367d1915107013c26110825e9d6b0a841c04e818b8616fc3984d2b9a560b8a6f6c3a11bd937f6025841a8d5b1ab42e94df988ae019c21544978802125a6facbf701e603326f6c25905830b041c04deb83a634426f3c59d07ae1ed26eac127032d374634085d29b8b1b7c69b4db38e3e174a6d7c1f3011a08726d5c22f2301368e1d88f969b3b1fbc1ee4d918b16067a6c3c3b5033d35d62bb8d749afb0e9c060825c9af319fc8c04d75874e03040b881969ae30e9c0608fa09adb0f3c1c04d69845e19226b2c1371ab3162c0ce4d57880235126a9c55d092d353e1d081270182065a6a3c6530f01351609085069a870a740a483169a6f10042834d2f8ba634840ff83149a570dd412f4d27858a097a690c70f0e32174a68dc29d22bd345e0e9821e9a2308ac12c4d0f877a4162430c76f10c133062ba8cc09083017c4204d0b80b63e3a684c38b251d34161c9929286bf0e341af48d9886a236229ec4350a79044e027811298771b7c61d4c278bf2309a681c3c1243510fe2ec843e99fb17bc8e34c4d87a2313267cc08324c533de26c925a99eb12cc91a4cf18b224782676c3a323d933ae1d091e8840300ec8ba4039807208023b8c05f220d18ee3b8863a845306fc11447d7837e1f5a3efc1bf0fbd212e1f7884a88c30fbc2304ce987264a7a648c591192130c61de8c3096db0e945b64ce7872e0632671c03b2311338621b910c99af18648e24cd38e7e3c2207ac2c901e916be2fc85ae999f15e4936442980e610a2666c05120f933263b9817d07561e54330865b0ace137c2e94cc78796411c85587b099831dcc245847d210a3f7265dc3c31eda3d9c65d4cbda43e40f47af4cbb8b2232440ce86f5025a1482656c3d50d0207dc7dd4ca98982168a64cd013107a095a092c125032d30ee14e81271875325e2c888f31eda3d9c0cf8c9384da491a648c3c30f39323e1cb881b11ea3dfc8f39028991b0e9409086e505bd322e0f990ba986316247a64c2b8b2a0f443d84c27882615dc93c4c118b223db47b3819d05de1e7241ac091006220d2607c5850ede168c43088b10ce63db485480cf033d2ff681e879c8d530f343544bf78b3a0f5c3d84bf588b615225f9c54b0aaa2fae36f9200976b05241e7831296db1b643c74a1b86ea0d940e9825893b70a14144809723c9240e1d0890293af0e841a481d31207470c8f448b9871645e2451c7130ec9220e0278e1d2425213e3338792861f1c44187480787ae41323ecc4830922159a300c1a507aa03a207ac0f52399178602d89028b5f013c8a5445388a645aa278c63d0993186434144a18be6286a21fc6030e72189a1fcc011084d093e200845683e31a0c38991dc83271b5c3c840ed891619a203bc00906f60dc403b83f903e2132464580ed193a064c309884f193210bc1278c93050609a4250843f1855128625190f3195110fe03b83f90992322c1278c9304d20dc41bd8283032600240c08377030605fc250843f0386083c0128071083e323c1898bb4887f01dc1fc819303e20024427837109920dec12782831916324c134843f02e2085221fcc990aa6158421f44a19916324c134837106f60a0c0f8884f1932154c2b08047087f) (q (ReplayFast.packedGroup 6 0x192c6be47a1877a1e82722c3cd1c890ce61e28338a7030e7c1e29380a7cf0a6c9e153e5873e064a15ec385057922a609688a8a7c714440ce53d985464f62461c1bd118607b29f0c38b0f014f7e27080fd06f2159a83bc61d20ed4f76111838d0fcd4f6e1c8877c8fc316fc2fb87e0a7b30cf464553d78106086a8b9c3cd03e60f0c2c88c8b22e60c529bccfbf0c7a4de29eacf331d123cda427c3a9109d4d9e9cf814906764d9a437c29b07624c6c43782f6a7a707549d653d187521b243c84f6f9ede4c6a9e7c3a907014f360f9833b17694f2e870855d276d4f2604f93b6a78f0cf418a5323a6463dfa9dbc56f093e4edc24e53c584ae18f42fb8668a7870e3c9e14f0983963c229e1cfcd263d4f0676086670f461c8c6d5904ea77f008400e80e2a77b027c23451f787ae1dd40bf8fa323ee3f729ddc01f0036039a9dcc71321c94ede20084d0a6ab0e6c9aa51f78cba47da9dac3010a094ece325825a9e630ee479853b18d561baa9d7c72721c94eb605f8256a7570f2c3df9350a7531ac427082a8a6630f1c1cd9330a74f1be418853a5854a0c529d1c1f3079a47a29d0c29b05754e7e0f983cd1f754b9e1db92e689c7138c359528b85364a2a9ced3870f3d4e6e0468636a5170c84945539985521abc3b353978eee0a9c1c053958b96173c3415393803e0054062539188b2159a800cf6d1ece4002127c635049d4e3e1c293708f4316243d0538d8dae3b0299dcf7f205203fc99d538ba63e3ec49125387872e4e1a9c4c1d5010e087a9c3c905121a36769888d9ca70b070c0e28216a7071c6c3b453818f8a0ce619c83ea832715c40c9537f8f8a4d427e6c1091f994df60ea80bf04b54dee01f80c4a6f316fc342537785460c5a9bac6051a914dce4798819071e3dfc1589028a6e30edc9b7c32707b94db64358f6723e147f637c91fca6d71bec45453698b3643929b3c7a324bd4d767b68f671bc6491c067935ca6cb02340bb536384821fea9b0c30f269b15d49a6535f8dae1d929aec67305194d6e0a48806a3fb0ef4191829b02f616446488cf1248a241c067822110ae47f414153598d4e1cb29abc3c726ab0d341f55353878e4d461a783eaa69f0e7c3c8534d8cc21b543c651b387a246ca8acc5750f261e4432d866122b14d2e1e29349866a0faa9a3c1090d7e0af29a2c6130ba54d0e36b878ca3cf1edc8f352c78022039a94fc3cf258d208614d8821253d4d060f98fa6a5bf07cc354828706ea4b7a99fc6350439495e1e681f3066a4cfc416890b1922491c37a867324ad4cfe19a83c30b22378c0ce933d819e04b499cd3390d514cee35a8f72a103066c096925f19161e8c840533986ea322a8bbd17719154c461cb931084f70a8c645409d84f6027299bc23b0ff54cd60f98eaf24be068c3544cfb8be633ea999c1fd050539167b68f671c8a0dd4800533184563ebc482882720014cbe2f8825aa65b1a443c0532ba5d6157482a46db8db61b2c6e85329808605da993c5ed0de14c967bf8eb326470ae481453218db61daa98fc38f02123dfa7dec1091f794c76436931b87620f727d7c397103623d47d75001878640026b2c3bb1ac93ebe6738faf0f014c668e8920ea62f0ef48f953158c221cd2989c81b1efd4c4640d88f51efe0adc81451fb826e162c17c91fb03394c3e052849aa61b0f1c1f54fcd9f9a0af2985c6db0ba54a861cb92a119cd4c26010801701894c1e024804705b50c46188886aa60b0edc8f94dd18cfe37428c4c34723114c0e00c8011018d4c061de8c1110314bfe2c883c303394bf61d286e50ae21e5297dc3c31821378e1e18de2825310340948feea5f315bc24f855d0a113e3e30b8f8f00494bde11880b720654bd62f885ed05c14bce1db858d07ba3d8c7a552f18ce6033c14352ef8b9a171c39852ed89b24bae2008feea5d317cc33552e7a2ea1e7a96fc7a325bd4b960e381c505094b8e2cc87b4a3bf491c1e1859123bd239614488e505091e6633987988f431c043d052e1853a1b743668d2ea0ff1de483f52df84f20c5296ec4d90ade100428052ad8b8e19aa0accf67255a1dbc1dd817b1eda3d9c6f182f1019e1fec110828882a705640a98024a3130a748c442f1877a164464882f103393ad63bb8eb4a02f011c02482e09bb30e9436c8dd8846f15bc80b409d813a08da96dc579247247dc31e80cca5b31b643db8ccea17315dc1d190b8a33313842b341238746048c8cc52d78386072416e52d18dbe15cc96852d591e61e02722c59107863db47b38e44a47f0f4491f52d385b617ec16f4d6d853a35b2968c1271ee54b3e329877c86c320b41b052cd92161e823f0c217043e01947fc43119ece32420f4c11d0621079e0f481e70fc14b2e2cd81a6a5933dec81452c78b3605740d352c58c3a1cb2950c82325414b0e0bc8820a583157c2a88502a57f074c93451e3816a478c01252798c1e49e295ecf9507b94aee1c4818c8e9b13bc3a651cf8b1a473a95cc06300ca0a0a95bc14d245547de5fb91f701991e6e1dc879aa56b106c8df804b04ad475e1d081dd23ad48561d081dd24294ace3dd83eaa55f0e8437186630f1d45ce37a812d22e54ab63399246a5571bdc67852a9872e3dfa953c4df0e1a1b3481a52a58eb61f228a2c3a1228945b61e1859122da491a91bc3bd246d47a61e191e8a5470a74189525b814a) (ReplayFast.packedGroup 6 0x465472b47e5a34a1d54100842d1fce394466e87511cce337c39b82eb0912009c02881651ca9122644086310ea2184420c8417091211f470e87e49103146c8ee487d85660ad47454801900238bc2178e38900310f421b8f14891f118c24e4201891e08043ac87550c6210b42298e27087a3bd48d5917b1fce465472c8e711d263b2c01480572029123e3aa87590402123c2298e26891f1d543ac820100ea123c7499103231e11ac02c863110fa3bd48d580db22f639647828e710052024403c87f51002091c057487d8eaa18443a887590c620804247844500ea440c8c784af10fa10646cb8d99110212147478e1c9103080431884450eaa1d443ac8075091e440c20c8611231e21f427a856f1b2e366444087d91d1f146c21148818c62184424e91dd2016118c386909090fb01d488184190ade1f967b98422891f08042228fe684031d543ac8ee90ea23c2c1008e2719c222043fe802f293a01e402c8e930c6a3f9a100c7550eb252743a88f0b1dd217948f286310e6e123c78282111d6600ec877887710fa220434488dd0fca18d410582011d9608e4a528f0721f201847f38e8ea94b1a247df877b0d8a447c2db87711ce1123e3aa8759091e1a7c77a448fa93a1d543a8875923ca3ba41088eb3040208e412282431e0a3964247866f199e0322a4ec7590eaa3ba4308842d293952867748f211d6e3a5ca528ed09d1f3a9474994a11d1d529617582b50651528e36385b722d1528601d918681030914040508fa11e0742a4fc067201947968f28f0aa2eb45d4913541b8b06506c913549d886e417c713549b8aba153c28054998ad21404a4bc5550b5952561de94538b06514aa49c56f0a0152462618b18a1ff15ac87f85aca91f1f1c3c8548d8ad23dca695c3a103a634aa7c3d2910cd21de47c342d7a5520b5c0ce548b8b060e2c1db85a3116222cc45d8f6711ea1fbc9138f9b07ba1bd435a831f0ecd460e14e83312305522636c9454a6c31edc9a18bf70cb64d829f2c7c527c9521e1ea87aea90b0a5453954838c26108a8c0c65b2301520633086e10f2951fe1e191f0a8fb0e149b750a38ede088c8518d02a8f70e3c7bf5335866a4cd2a3cc353206d464e09091928f1f0ea43c7427b867609ea0f4c34703d135e61198d78a30b0f048c24c3b874630ea271c2a709c5335e0388cd6a8ef0dec03b864b06d20972a3ac02d00fd303e1e18c0e999315e466449dba5ca276a92ec38b24b949161de9244839b17240e65473881204540124c23877a308a95ec38925794e5e0c09396a41b17b49064c978766325aa38c393031951be1b18316a8db1cd43b3542b83ba50aa8d6c34b23594af695e818c87f7043c1fd4be38b0616142bf8be2a8d7160c2c28aa8a8d33ec445748eb876a23aaa33c8b30b45519600c80110185209641285a2a8c718842e95461979a148c5e5545f8a0a140c373945d8096105a6fec4951bf9516e11a864897bb2f7420a54598aba153c282545787263dfaa2ac3a50f29506ea0d890aa8a72ff42d154518b06489aa27c01f002a031aa26c2a120ad510e0e19442a1570e8412c90ab04b9512e2bc8794a8930edc4305017a02e42726eac3a31ba9511e0ee8052822b137408a5437854250da6b6c17f1ad951161299268a887071c12c50b1a02e42c244ec64b00ed0fee270889c82770fec09d5441874a1dcc0be857907020b0c3ca542582a24a8a72fc2450486397a643c5ef083132165618adb051e2c5a5eec05128492f6e5ee852b0a622f6a5eecbdd0a462f82640cc850a5614c46404c85990e148c642543f874a49f43ca44e5853e0de415084e48fe31fc45475433838650ca3f8ca7119d22a6a0cdc5850fe2066aa1ec1d900a550ee20b80170ba531ee294852b18f5045614f8114913b0a7c44e54398dce0b72a1bc6d320ad50d626f871d0a4150ce0e28214a863206c674542f8bea104a6fec5f51bf90b8e1b6836305c550b61e8871f274950ae08e805296e70e241c3838b16e5453e0b9816d229d2096412819ca8533b0c10c5075876a41d2165cdb30f690b0616582c0a2871dd414e9142a84f068c0bb54258742012c0278d2aa84701a403592a2a8432b341478ab4a83f3594579541d874605f47f9cfa31fe60e02a0dc88d0b454a5694a8b470a6a2c72a0cc5a122ca14ac2988b42a82f17242df86e8a51f070c0e4928ea82b01a403181768c0f074c303528f8ba21714947541391720e2c7cb4c698b0a0ed462ec5a3104a067a62ccc5918d214bc62e541187620bdaa07cba5064a2eb262cc5350a623162a06c38707162b02a05c3b115f5502698f82d71ac94c2e00d801102551b2e365930aa68715c49a14be5876e0ed45f240f982fe03e40d354078ae2413c3c853b3872e206c47a8ce70f0202949d953c38d7e4f0aa02cd031f56351aa01cfab0f0150060a681fd06310bf61c082fd05054ffe08d8196a7fb17ac7df53fb8bf61baa67bc57319ed4b6e2fd86f081f303e41c0519d86924672185c3d702fa1dd41d58fa325b503e618580f8a58f004c96340e58026004407253f9a24e03ca356c6ad0acd4fde15483808f1f198c36a878ea7eb40f4079539b842e4e6c10a53f38b32494a07cc0f927e31abc15453ef853647ee1dd91fa9e070e3c781427b828609ea9f6c6df23053f4e1d38fd2824b15cc1d380bb02494fae1c791fca7d3))))) (q (q (q (ReplayFast.packedGroup 6 0x16c18d90f91a46365c692831a9a730b3c9fd4d258bc2098c6e64d2386361a7402d90f90e12186422a8de486370c6c69186190e11348e612820f1b4a348c692803519460d1c0178d6f00b61ddc3b993fb1cf6376a18dcd391a4630941078035194635bc02d8dd721f2211486e831b1d7e369218dcd6f00b6375c87c884521ba0c6c66885fd235534e6612820f1b7e17fc69ac6991bad34b61668ccc9a47309410780351946348c21b8da48d1b1de41be83730eea186488f82830d19348e612820f1a460d1c6664d2586a63092691c7090c32375c6918cd104a61a4c6e94d238e1218646eb837d06d6029412e84550d3236fa612c035043a070c6124ce58eea1f240db87ca985b43748074c258be223863bc87772689230e309821c8bff1de43ba84c88a731cdc830446d88723afa01ac035085a3b1c0b48035085a15642af8d5a83df1a5c6e340438d2e37ea01ac211040a083402180350d12362c6b781ef02d234c20f7c7790eea01848b482eb21f217fc0f58e591bad010e01a8689041a08143bc8775008623247ed81690a7218147ab81ef1a4a339403188c31a7a1de42b1837f0ab215440e1861d20ee1c242fb85fb1a5234d469d846d1a5a112c17248c38ab2157c37a82ed0a4207b4135913d1a7107be030916921ae07bc87c8d8f1b2a098c72b453982d20814691820d1ac60de41b98313006a010c465889f11c215642af85390c3a35fc290851105de0234625453991861de43bb81c30e12174c6b385fb1af61d1c29c8d7f05de1a948a645398eee1dd439a850d0a71230e3bc87770eea070c2ff86030e12174c6bf8d670bf61cd43968d7b0a1a1cdc29cc4eb0a7100d64638877041a081402180348e131de43bb81c30bfa174a236c5df09d611b41fb4035842208146b7820d0ef20df42b1837f0ab20dcc2a8855f038637dc6d287091bba41dc2ea85f70bf6075c2808dd31bb613ac87783f7006a11ac2368cd11b7e436c225828319e609a46164709842208141068df71b4a0fb46b78d8b0ef21ddc1b9877506f2070c37a860b05da0c5461285d30baa17dc2fd8dd31bb61cf435288c31bae1c2472cc2630d191c266b782ed0c16019c0f68843114a43ec38448c384d618e44614c259ade0bb41be83730c320a146eb826b011a30926fbcd6f1b161de41be85630eee0dfc2ac83730aa20de40e185fd088e41dc2e98ddd062a186417682851bae09ac612404380861de43bb81c31bee17f42e986190d3a1a5c3508de501b6371a6fbc7790eea37dc34b84c91b1d37de3bc85630eee0dfc2ac85510386396483b85d30bfe18646fb86971b5937de2ed86970c4e1d046fb4e598bee17ec72c86051ae71a746b94e598d3a44d46f44e578c2e1a126e6c77501d5365e3508dc69b1b176c2ec8db09abf46c426391be9a970e7ca474d0b848a41aa680c5f9291931760848b1c91bb13043298d3291b7195c32a8b328d8f183c30d82188bcb13ac2f286c6858b0b14181485b8c0a189a42cc751217920de2c883c120a219f441692cc906719e44304811872a195469948018eea467a3f2c58518b91dc62c28d3285970f341654759874a15b491845b5903623d40c590288acb0c9498d4453848a3632194c3a11f02449c34341f184021d643a887550e6e10b40f88453065216d4108820b1db23b447728ead0bca13ac01d9187032a20dc41c850d113e21fc2b285368b6b1d543a88201085a07c419488010b6a10dc2dbd0e71c4916d67908ed11c5e081c8bd8eb71cea00b409c8833230d0ca639b87550ea21d6410081f10652114c78a842d22f639d402f8269293e38bc7f38e9705d6342c0f580051086432c09e850d23b90ca62168fe70651122623584cc86531cdc3aa820103e210dc21684890bca13ac19482111002386c8bd82eb00c2384c13481eb107e210c7ed90cb113e4774286813d0a6e00142b2c5a122de0ffa244c7370eaa1d4410081f10eb2114c21b8f37293e392a194c7370eaa1d4410081f10eb2114c27585e5086e122401d82b5230e0ca441888371d321a2446e917b0d8e39a42db877089131d54216861120be3882229c42d095e2004108820b032a3f9c2868453085e3c8475b94a11d2e216417580611022352c0b24453885e3b420f8c75503e212242b28453087a46547124565a32a3b62244c1f10ea21d5446d8565091237346af843d042232d2244c7550ea207c424488db0aca10b47f38d01040218c430887370fca10f403f81c32362404c2738329056e16d474247e58912114c3aa875103e2236c2b2842d1fce340410086310c221cdc71081c32362404c2738329056e385c2dac4230e1a146c3f285d286530bac194885910b61a242da48db9e6e10f42298e4a8acb08043aa81f1085a3f9c68082eb0c621cdc15a85e70aca1064273832910b7216c42c88db0d12528a680ce99087a114c70d47e588c638722b2c02702c912260f8842d040218c43ac87510c221d541b587770ef2380c6e785d3087a070c0e292d7197235846c281951fce0ad438d8d4105d627c20f8c42d0c6218443aa91a522f61f94244837306d61ddc1be87791a0207c42e9943b1bf6070c0e2848b04be35846c2828d1bde092413a89b689131f948bd842d1fce46941008755091234fc67f91951b06337c2b28cb499bf00a46854489885a1224216861107f11f968d287550fca) (q (ReplayFast.packedGroup 6 0xac6b082eb197200b42f685ef1c0636ec8c3883910fe33828b4c37306f20c547f3831285d7019c17551678eee1dd493642eb85d6238e8738d8485d705a46a08d9905d60dcc1bc81e506261de43bb88e308ba18748b381f10c62283c2e9516783ca455e015821691c7079401585590abe14844718216a27f065c2818505009617e424284169fef097412c80971fed01a611586a9079a0e04645807700d2192c6588258a26b0f34115829d1f0643540c19477260e0094a119332a20b0f2c97150fb86ea0d9c16d50ef8bee2e22658ccb100810b4601782d0a1b750b46e850a382324872847c35707b941ee07f8f5c9ed346147b49050a0ef0cc48b350618db249a2823c3890ac940561e78149066245fa807c7d111593f5e3e8884e9f8b44fc4594fad8e3637927d5c5950f5923a61c488e89f2f0f443d94f958f8a213a797c3c51e5d3dee2c18d0290670f044194e578796395a7a7c3c71f753b8e7a7826b1dc53dbe07f8f7e9eaf1eec8234f378f8a2db2797c32d22fd3c361f4821e9e0b0f048514ee5873e4dfa765d0011fad3afe1e587ae9d673cbc34b8f249d5b09146f74e8b86fa3a2a747c36b06fa00ac12b4d73873235ca72ac2451ca91d1e1de88608e83500c923473d8e821d1c7a3873d1dfd1d1e39c87471e191d067858f550e823d12745c02b04b139ee07f80a5031139c61d2922e9ccf0e4c123818c9cb300ac1be836b04b1395e1cf92b29a0b195c6824df78716351a6f9c321070a3dbc6b24de5867a497a6cbc3991b2d377626094909baf1edc42748b5911622d26e3d431116536d61d48fdc9b6312cc2d14dad87ae0a2a6cbc34507d5365637c80ee9b1f1b643e28cce9a870f3c6a14d8d896a48d26bfc11b1fa535ee7bd92b09ac70edc6b14d778756065a6b9c32d22ad34ee1cc8d3a9acf1b641d282de9ac70e149b693709ab70a6c19186fb23f5352e2b885029a8b286c6754d3d9f2a3dfa69dc29d065a0b7a69cc29d065a0f141894d2d8692074c1704d2987320d141e583ea9a4b23d49124d238f9e1d9268ac6df1a89343606c8e7c9a1715b42ca87b90b5922e67d588b89a0f0f1c83d4cb38bc6342a657c74f019932ae1e892de993716642b348258b0a0eec41248bf917e4aa264ac29d07424872641d46919d131061989424986f0e6c9d54c35837e07043f34c2fa40a3462612c5a31faa3462474c3b707b922fe7d88d18917b1ad407f90b6907f192c3fac0a522a1114e2f184528f3718f432082888e1316fc2e3866c8bcb179c01d908f0bc91ade37291828d1b0e5432a878088df1d3c2f98783217910c623784308c9f140c8fc850482cb1d1c0b2463b8ada352a313c61d21c517fe4598f5e8bb336643a58de08b7b0e5c7cb8d188a73111c82d407ba1de3f1403d44558d3e374a1fec77906fa0dcc3ba868301d6186c141431b8d42374a182c16f1a250b363b987750f9109963bb87750c3e0c1439640358ee61dd41f485ab0f9d00ae0158035085a439a01ac02b040e00d40e181ed0bee17ec132862105990b3e34e8dc2859b1de43ba82cd0d3a1a5c3418de4859b00bc6ed88e921dd0996132802b040e070c6d281ed0bee1a746d442658056070c2fe81ed8ef21ddca3140358056081c01a87790eee070c65186210ba617dc34e8ca681db1ddc3ba80438c3e1caa015c035184a0c6c0158c950086359c3bc856306fe15642a881c301da35fc83b85f71ae503b621c85db005e1ddc3b986030e7e217c38188c91a0e3f6c16683fd21de139c96d8d7a808700ac18d87090c321a5c6bb402b984a0d4c01a831b0c0a00ac6128043118e1a240f680ed11920b3c65785d908aa10b421a843b1936327c68a826488ab32bc173845d19661a947ed81bd0ef21ddc2a887730abe070c22a87090ba6326c28085f707da13ac65388bd1906193c1fb445585ce1174659837d06e618641428cab08aa09ac20e8c2e88bb1ddc3ba92c488ab0df41b98775050a32ac1358c370e0230d20f6c1ed04c609ac6e68caa81db00d4612802b06361cdc1678745195d010e01a802b0636010c64d85fd01d90b3e3bb87731a7103b63bc87730d421a7464f80ed194d010e01a8c2500560c6c30285db008632bc1678627085a1a5c3468caa859f1cdc39c8cb319721ddc3b987750d2e32ac3e583351f5901ee3a2906080870c6c3028c250eee1dcc167853927f500ae0158689118e211486e883f1fb60c6c612804308aa01ec38440438086115622a8d8d00b6117423687451b611176220885a88ab1ddc3b982cf0bf61bc49fd84e70eba36ec1fec5db08724412021c7770ee60ff416793fb0eba010a1fec455088609962fe837d06d615442af91b12342141412e8d2c80f71a8430c81ee80570c6c220802a808717fc021402b863630943bb87731a4600ac16793fb0eba36ec01783fc8057016c612831b1a46099446690dd08da016c612831b1a46233486e90f90bc2098c22e90d71a52059c03d802b1a1911766d687790eea395c6da42659b1a016c87c86051a920b9c2f082630d3a189c39b85bd087e18ec01783ed0bc20a4c132805b21f218146a481bd201e1fd486e8fdb117e1174882463b8eee1dd46da8fad1b5916f63ba80eb1be511763b987750d7e1aec35b85bd08ba18ec482879b18e60d0462043fd8bb61ddc3b982cf0bf61bc49fd84e70e6e0ff47e2885a9a47) (ReplayFast.packedGroup 6 0x1c8c2ec4c7d86424f9a62ac3cd04560a240be83a707020a8c1528703016a02ec01244ab896a12aa625c08703aa085261fc6e51fd130b6309912496cb130c25d8b1a91b707cc795487596aa2d6437c8afe8593236c55a865315810656164839906ee065490e42c996ca0f1c7c08a1b078e0e641f581951f96094c170822b1d6a17cc5b28c2b10ea0b240d6909690eb025c12982e10be61e0c115863d10ea50547f94c2b85122e241414bed896a30ba5eac6670f912f4e25d819a918b2a742598a9a859342a40358f4e832b08ac5b28399078e0654462947707010656115819503a63d920cac1950bd605bc68b4195878e2d9432580771f020b2411583991d6a011c86a89db07d618f40c78feb1002422430b860f1a0e4274333876703292d960db8379073200ac16e87730eea0f1c1f587c9254a1b7401587790eee085c9c281f70ba5283e14492e5207927de00c80110189238e661819c91a3345480991ac919b0a7491548c9853a0cc416f48c78cce35f245bc76d109908ce119918090bf15e4086819690b717b47f0483586e61ec20aac4e102aa14823d6c7230e3a174a3c2c0a51f251d5e7b188e88e57199c6b8470384560a0c7d090ef04ad1abe1c48d3d11d11a2e40d88f5267517a631a90208bcb116c2eec5a3116a11d22ecc5990f5917262bc9239199e0ff46e040db8ada164c2d693430dae52348db804f01b5158e40d88f525523e247cd446d8f720e943c8445d8b2a15b43d883730f651156016805b0d163522126c24d04a20e02229c6110d5e174a21fc089010a0092219c7910a96154c3d88fa3061d10c62ed805b08da21e442d44298b8e0ccc14e85c90b7e34ba1fec3a927a21e3c7ee865d0ba50dce30b8fdd0c7a411218ec71518550c6e31e86190ba50c1638a903085d72414485881b105a067c168d2a9106a339a167c6a70e9e1cc215ac73122861caa025c04b1bfa106c159c5f90f29099631f809b08d107be21385c708d1059602c80f1027605920f6c5990e261eb20e7c0671d1906ee0228414806b439c01a4165805a1e12045c5ab1b9101963f7803986424c6a01ac0390c4600d48ab4039807201943bb80350ef20594a19808a82cb1dcc6728164832b06dc3e44065807200d40b2855906e60de42af816904160c4c0328521032905ce63e8b8f187e4e2c63c416797aa2d945dd938b17a5022e315912280cb1d548b34039806a00ac1b58379056a4e1410b80650072059c16d802b1aa20df41b583790abe05a40438d3101fa00940458cd104ae090c556408b811e344c0158d510376025c679805d22363694045883d1ba60914556416782de0ad201cc2b5005635446c582b3060900d60b2803502ce00e40b981cf08aa36fa0e7c1730d420b3a0b6c02b039e05b46aa41cf848a090c66a417381161de43b985f50cd5022e015837d06d6095c41e8e8a8073059c015808b1aa236fc6d281cf047200e465184331c0a016c8738d6e807300ac11c8d510bd200ec835883910fe05cc689842f0071073e0b3808b1b4a36fc2178167011636946df81cf1a6a36fc0158d51086233443bc87730eea3efc9bc866f25d217142358ddb05d613ac651821905a20a0402b8cf28117073c0b286a103de3684015807f0ef21dcc3ba8265193e10e404582390cde4de4974846b04c6372467188771fb61a2446485e1087e372c3ab81ec811710e4015807f00761de43b9808b116e11ac41c866910fe17cc6708dc884cb09941b98dcd05d6447c942426580560df42b1836b0aa21dcc13242eb85d60ff401f83790abe025c8a742eb80c60ff2132c49917d9073e0b381cf0d3a1a7c6df41ed9b9609946b541cf8636370a0b6c2471989059e0b287730eea1d841f487ca82cb114c703855906e60de42af816d1b7605946a085210a2210a46c2831d05e6312c21a84371bc2065465c416582da114c7038165231a37820b2cdbb02ca180c39f870302ce347a0b6c453039e18843098de103da05b42208169197105b622981cf0c42184c0f68d850bb205b465c41ed9c0e378439f8d850ab20dcc1bc855f1a82148418e851105e6315446782eb0ec5073e2298e07005635842ac855f08ba37842ee81cf10be231c34481ed1a82148486b84291b0907b62298e0708ba37840158d610bba073c42f88c9202205b465c802d116e17646c281c503da17d475645d9805635847038de10bba217c0168c2d119905b60b68164839f11746f08441087632e46e78067225e073c6fd868f1bdd11763bc87770bde4244213445382ca0c7c2298de104020cec8b344538c3a114c82f8cb888a73f9c6a08165005635840168059088201f43f9868908a61cdc132845d1b0a0b9c9ba44539fce35040158d61005a110402c807d21ba23342ee885b11c50bae8d18d1e82cb059417582b58056087a0b2c16508a636640158d6105d632e41b583790bb2381c4fb8e0305ba1d9415a86a5140623442f28d851b7617bc0f649f78bda23842ec8e0705d632e46cc816508a600ac6b081c51b0a0bb44688a0f056610dc68f91a31b7517660b28d99005635843bc877706d60de430891670c621d440f885d31c060b7415a89f688a7366439b85d922ce1d0c703416585d632e48b78de122d207140f6802b1ac2366401682e702ca380c2fc8dbb087217cc6f7842902a2350402c8452a2df45a40e281ed1b32))) (q (ReplayFast.packedGroup 6 0xe844b647538b9617140e281c32735032e48789550ea60d2c4b683a10195236e19788da92db07240e1896785ba22f416d496381fe4c4a4afc86b1eda3d9c1f34951864225061c58da31f3524c64368564923305c4a46487d87160c9c6bd877e90434b241ee43e79bc64bc492343e58b2616b21f0c0ff29190f7e2c1879e87931ee4667439d835e268a123c02302d909162bc8d7684770c44474416d9256032e14a891881170e5446e40238046022c1b181c903860d0416d816f2865008e04583c7078a008c1ce89ba8047032c3bd802301160f1c1e283cb0b9e172c2e285d10d0a05b439686eb04760f944e6423b8b9e17143bd866b047626dc4f286551b2908ee0e28ee30df20a444e3416d847605ec065802301160f1c1e283cb075e1d4c1a7816d270a164431a8245052226e41c890af1a05091604583c7136e278c4ec8243872a19542618d3282db28240b689cc8477022c1e489128197022c1e4891301160f2c4ad808b0b2205ec1e283cb0b9617440e180cb0e5a0f7c490892512a208ec48c40cb8196022c1e281b11242249404583af12aa24649f282431281032e04583c71239008e011895501160f2c4ad808b078e2474065824701160f1c1e481c5048a491c9df836b84da09ac7374245819624843b6808b078a2494482817b01160ebc14d93dd1231032e12380cb0eda022c1e383c507960f241d781c50386261c4c789b31326262c1ca85830536088c1b588f30f020f843cf890527ba09146ae43e18cfa267a1b5cf670ff61e7c1358d80848f0f8c045416d872a1db451089ed05361a341119070819705b43a9894c80471ad40b687c5199e005c010808b06c61e442ba80cb00464f9409583c7078a0f2c1e483af1232091c5048a21136627b451f898314b20e3414d817b04463c740568109103232fc3fd42478046005c09589210ede0e34123899b1346264c4c5895f1e3a0a6c11192c2848f0e343b7817b048e25e44f08a151472088c410424782f60e343b781c3048e274c508896d04463c74056810910323cfc727424782f60e343b781c30536090c4b389dd263e04240568819266e393a121c29b02f60e343b782230ff6206498f890e82db1ad404583630b9617140e281c3048e05b44dc89c70d7e27042b8879107c24e6a0b6c2470ba2022c1e583c50b961cb41e3816d052227920b6c6b50c760f1c1e283cb07920d8c121836b0f22333c2b883e70b0605b429889fc82db0e3435f897913c228540bc816c87cf282435f8a5886d70f241e583c5078e1ad431d824307c20dac1f2c29113d90dae1b5839d8522274a1b5c58303861be41b583231b2608ea1b5c29113a108ee37c838d0646491411d8eb08487298c4d48a1713c6090c500424781160f1c1e283cb07923314123836b0c960f2c1e283c707920e541f283e7073a1af4504859128063d2a1cec3e502f60f9c1ca8a03073a29a21b5c5d107960f142e5872d078e0f2443e839507ca0f9c32a817b01de0dac5018a6913ca0a6c2c88f0490fb0a444f443e794321af44f843e593561af44c7439d93ca088c3b683af0d7a0a6c433890d230a291a1b5c6bd14121be44f8424794da299450289af143a27a4121c38d02f616440b6c2232489022e121808b036217143b985cf002e0084061866b02d9022e12385c50ba2090c3b9836b0dd6173c6628e03073a19ac6f4869f01150e7612385c50ba2090c3b9836b0dd633143ba87c91c050dae1a78243270a18d401a424784860dac0e481c3048e0e741a283eb0eb60b721cec24306d61dcc0e481c306860b6c090928e848f0d049c24243838e0724121839f1261090e12181c7003a07241f28246848734c412189cb073a258c1cc89b903860f9c43e89c70ea627146b788b31ebe26f243ec9cb073217142e8873719861bac1cc89b9073a258c0e183e7216e3c2c76480ff10f9090e1218d30848f0e040be8d8b0081090e1f3839d0486362c0e182471ca9362e00b8021018534c60e381c91263362c1c046bb8d76299450286bf14a91aee49889fd0d76280a121c07704863e8a498c6bd0d862942121c39d07320e0c2e285d107ca0f9c12189310dd5090e487893112aa070c48c8d312542090c764493192aa4e1431a8753035a2534498891309861dc26c5c017003a00840be80c3008122760e381c90736510c44e83809a6325444aa86bd1241347e33383a9288523c60e281c911e1251e18f83b5038a07244908321124a344c4a3858b033a04b4189831907a21bd4648895a8ea734c468f831f124225546c581b3036e05ac19f8171121e24ac492829b1f7a25046d2886b1eda35944a385930ea536961c892b08ea715a426c8f730ea6148268fc1b71a6225544958d8b12420e440e281c9038606cc48782950526246448e93b3286621b40b492b12176347a6d0c3211b334ecc98e4d8b835e244a6c2d13902ed35be47a881b07224c449924d6b876a0edc4d94d6185363ef26aac33d1aa318d43b34d498ad216b2698c1b31a6134f626385ac9a631f0c6a48d3d1a61352600b80210186213c9844d3d838e070c14a89191a6b0ea412b4d31836e24aa697c08d2435347e19089249a2705442854cf38dae3dca672c1af131d338e2cc93b899c305f43b983ab1f4533564d98f5b14c533463e88fdc998b271c661c9b90d7a272a65cc32127dd328e6d9902e993f) (q (ReplayFast.packedGroup 6 0x12d449c4d858eda05ec1f883ef10ca2134479890523821cec6484d8187161db40bd83f107de219443588f3256235ee3a491c08b730ed42dd85b9120a209c4368c91033a44049584d77920a487a6b7c1b7125935ae3298d189abb194c6174d358b2a1ef42d64d318eda255a45bcd310b1e05ec1f883ef116d22562c780d907de12bc2538895105e4142698c82720a134861cc908c9a3f18740e7445585e61152689ca3f034d031e12580c69a1b2ccc2598b3e928f0f340f98285128e0dd418f917299e70fbc1f8884c99cb0f3492c4ce18ade42dc81480ff11fa496c87a4cd58cb60a5a490c56d0f29240e31581d31eca2484481822f0d9a0a5a664c48b285d331e8e88f488f330f14645925f03e60dd437a8799050933161db838b07ba1d0c3a490af28a12f7e2d185830b0a2fa42988bde998719f4430424787960e7c2ba8246997f3b043e7490186da3e92473c7bd1f55228625a93050cee240215cc53b1142239a0f5c26900be07aa0e8c2b903a1328e352873b229907468e181d0992718443aa863693a317cc31f8296802f005c4e84153802e054a123c017048d171600b85c48b97005c2e545cf802e173a41ac017106931ee00b8ca2887f005c21f47ad802e1eb218dc01706350dce00b837287fb005c1fe45c9802e172200ec0170039315600b8c548853005c2144c11802e44d25eec0171fed29b600b90da8c4f005c3134a69802e4d82165c0170595238600b88e094cb005ca394a63802e50fa52cc01727e91ab600b86ac94ab005ca0346cb802e1b2a4adc01712b5211e00b884694a3005c8ac4979802e25e24a6c0171299291e00b8dd08db7005c36d4987802e261a51fc0172079249600b89249473005c6d94a21802e4112187c017061d287600b8cc89433005c6904a17802e331a0adc01702b5285600b8ff49423005c93e4a09802e488a469c01711a5281600b90e28ba7005c8274297802e174a012c0170049018603082969407394c3c84a018b2610aa4fec7131bcd27c6325915093db0e9437749e98cf634324f2c3710ab61eca4f1c6530b7927861d0914293bb42bca3f402387aa008a4ecc3d30195274e0eb8d1093a31f141cf9158861b15d43ca415381c2037c012815327b10c1e18683070701202602e8091101127363c184a093970a8c928470f8e1e0a9418b49c78aae155482a91cb25d527163189320938305f42cc84d9092633da4dec3ab289526ee1db8583273926e611586a8936f166438987b707aa1ec24d9c1090d5d267e2cc899e935f209c7b688f5135722c49f0869f0b4526a647a869f27c121be1c2886e929b0ccc4a6424d805609324d1c17f23c1267e0a893ae87cb15a41f2445380b643e20e4c1c908a5266e2b88cf282ab166c0aa499387364c324c7c569236d1ade1d286b690b315d4a4044878bda21621bec36f06f90c763de831c84cb121c132498b8cbe36aa0f3c397267506f60de81e6930f02ec8f142fd879a0bf24bcc61f1f1d25b60be908492bf143463d495ba782213a437c32110dd25561c79322929b0f349704937a85e2f72272c37709c924ae1c2928a8fc317ac3f04925866646ba490c5eb24190b0601582c0923b0d2c9f64913867e4e0a2e8c3a923ed0df61be9058839b17440e6490f8f46439241ac599207208cc3d645cf8b321eb43d845cb8b3217161cf83cb048d117615286b2848f1eec41a8f5684831b5c86241c7823609120e2c7b70325070e36b83ab0236412469b8507107a0912071c3cb0f7e0a2a00ec7b908b9005e12385cf0b9607140e381c9002e038c1cd94430c9601dc12081c301961a141f1891d003a0dae1b58e7d04d23b820e1c1b1038509060e381c90eea0f2c1c041c392aa071c0e1839b04ae0294a21864b22a2243a071c01712560a4c48e40cb8ee64f3a00bc0171256091c0e28f4f01c61dd49ca4017802e091a010c3d50701005e1ed81c30042005c487838912aa032c18f8d9906762492065c3db002e2554065890f0b9617140e281c312da248435d894d124a09049cd46bb87123682010c1c703860e9c12b80c112260e140108921027e0d1c35d4913838e070c1d382570182510c2e785c5038a19a46708937036606a41d783cd07aa2534489892512b6160c4a38ca9182222c24a3c95f256122766498de281c70f1c44e401d803a00840d280e2923305c4281416d82120c9c35740238b2a1eca00bc0170042008c0b68d1f0189008e0e381c3004634d40b64023838e070c1cf8257004523c606c867b096a39da35dc1c903860e8416d4241838a0904138c33f1a2509060e281c904821c541e893c684831aec487892101960e246b59387048226cc19f827107ba4c44413894684e321ac4368f6d103633547ae812d01fe3612120c921121e1aec6b5938717c61db41c48179038a071c0e481c328a21e7c37a891910d621b47b6881b11ea4c447ae8ce72646470468c82b1014a1fec19f8241062a0c644788ea906c604b412b82711eb62e8a48cd3870f3e0e241ee931111661d4e34c85a28d7707140e4833f17690f8635a83e0873b49342d640cb92f2243c0658753068e0c7c2e285d10dd6246435d8389130e262c52a8821076a0e724c5c3891316281498f93c310360d6c8dd498b871220849c583b519c9261e5328a03271629423a9c0cb0ea5260e3de828a92f3172c00e842a92db) (ReplayFast.packedGroup 6 0x174c96e496589b2167429049618296338a447c7151bc9069e39d8f9a81fb03f44a7415b8b36056c0d340fd81fa25dc25d80fd09023d7c33986770cf622c445988bb130a25a47f188f50fde0f546f480cf111e26044b0897f0a6214ac4bd897d0ae2267c2e58c3f12de25c44b583850ac9258607e8ffb12fa148c4bd857127ca1edc6ec8971019a521c376896b12c21bd465c896e911f03f43468964890312ec44740fd9d1625cc4ae89ab01fa12044f545c98f6e07b491c86190b9112062408eac943b29142918a42890328742408c2f083a17240d489a502f616142cc8d9f0cc2196c14b8e4f0f5a137c3c1852109c62f8a2e4c3ab0f6e07b4528863d0b9130be6178023099628741f68ddd1b36367c2c2858103522682617c4810cc2196c6178e4f8f5a173c2ec83d5194930be3db92948903287491c87b7035226940bd85851b3e4a542cc85790ee605f420f8481185e127a6cfc02307da133c6c58d9f0b46365667988b28903118c232885f090202f40a292750f5a28dc529c08d08ad217e1d5824510be045c0124a1d8756012c4e084050886287491c87b714a6166420f8d9508ca121442f80249b2b15e43b9817d093a30be2b384e1017928764e0804b090630bc3db878314a6166420e8a1c985f37f4122804b0cb6120c4e084030af205f46678627185e166420e9065052d30be4e0844514a605c43b449c187563a3461389c104892f8e0a780bd14bb058c12240bd816e02f401243738f460dca4d2ca5d134928de2f685eb137927ae5378a570a62148c5338a5f035226c4491ca4b0976223c49386731ff627aa07ec9ab01fa248c4ab83ab2092192c0e286d7038606a48628a4117c61772491c0fd1356248c4ab45dd87da0fbc26085dc92474f942c181c31b2922ae6d888b5115503f64d5895712a626ac617812701fa06c40d4891502f6160c3b783f107de21944968a3712453306485888d1b6103f607e8c2f92a6247e295894881fb247c0d48cf7081215cc08d908b122a03f4096814f028a0544012895d09b2046c2b9817d0eea16642b3809b048a28f450f8cc11049247e67b90c50bf2046c617853514ce247c5354c2f99ee43142fc811b146628d448fc245038e517207ec95d19ee10242b9811b211643142fc84d902fa1dd42cc84f321ca1eb420f864308ce191c924900901fa0db46c58289127a249c48f488f9ebe223c72749ab836230bc49685850eda05ec1f783f110ca23cc4d54a5d8a6226b252dca610a46296a529ca5314ba14c45274a538a56148c5294ead9292148c4a14ea9934e148c4d24e8d809e468c90989bc9d1706c449649c19bfa26f20e3c7731382071a093c57909b21b9409385049cdf160449e4e558fa62fda729c5811489393e1f785810949381e7608e05852a273a4e1c2951385380e3e287b7145925967f889649bf70e2c2b24def87ae414a6f4c3ef1b9f16042534d8586a61d92660c4b3149530be0d48914929f008c4a74973927a12ec6c245c58ae21712499c4bb1449012e1d585790096091402785af083617d44de4023836e008c4964927877e25ca467d2470946378a45bc2f3119d221e89d92a88047008c443893287c323d440d92a907c240a2443c1af122a24f4617852d0a66163c4438dcf0ad630bc39b83ed128622dc4a4895d09b2255c2c9899f0f72342c4938cc1064a24647744de18b264392443c8871271376e50a8025081a140a6e8c6e51d81373e25c8d849b9b14446484dc38f86213a617c1af185d36162c68d84985f254c01183ef122a24cc1da893d0972163c6e18d8512ba16543de923f07aa494c493828b0ce630bc4a44d8587de36126e5c423084a16fc00884169b93105c4c74dc3927a25cc48f4dc18c3a0b926d1c41508260044849480d901a04f2443c1b3110d244653089ff1bb22972443c911033211ac4434d99896a1292617c4a5105635924b9c0d91b45221e4b98887127128de435938e910f255c51b895d0ede16444434a37804628ba518c37106d20072443c17b07e20fbc43188651216221c6cc924712b928be2668d0a92eb0f5400e4973804637041c5802307da0fbc517897312ea351c32984bf240928be0118a310ca61db45178a3702f60fc41f7858f097221344488693094928c60bd83f107de49742c78a31146e0fb41f784bf185d37061f683ef133226744b084bf1ab936fe33b92e697db194c5f64dbb88124a026d9c40121164b7407f8783261e061a6d5c15d0e4e4da2626c29d06623132670c40119c21ad47f2949b0c961fd482a491b864a504a011c023122306bc48a4895896a473a15cc6b50f02192c7f2402385720fbc6d08d0b0f7212bc2638939127a163c44a891f07aa008c00e867307560ea42528911123650c44484da5875600726d1c3ef0b1e3ddc0cf4da192ba24f490f859102f61dbc67989049b330fb41f786930d3211d26cac3ef127a24b46c58d85a60a19dc4494d8199d2270a6b7c17b07e20fbc2a4882f033916e61c592b08573255c6b78d95057216e43de88b79b02254a2dcc93d07de05ec3b683f1109a224445b891f004619cc92e869f09490ae64ae89571b2a35bc1da876d02f610b42d083f107de213415c8905104e4f8c91342b987161db40bd83f107de21346c282b90b7136562c7893c9b273db4416886b12164ac43a192269a7b15ac69e4d8b927a)))) (q (q (ReplayFast.packedGroup 6 0x253a03cc673129e1204525400b800e25841ae800b12ae01e4003818b0f6e07148f38a69115a0e0c5098a23007227e2005c94f00161524459881b0d8a255a2a4cca9129d0d7607e894f02f20fc41f7876d072e0d742a48939129215fc4328819116223cc67391d30b4515264a7800b07db03f41cb876d129e05e41f883ef10ca221c40c88b111e603fc67385a320521e0405284af0d6a192c8e3435d92c2001a03cc871111a21b440d8007129e01e41ae83ed0f6e36b42a4857f1386168a2a4c0070f6e36b406683d70eea1cdc0c5892d01fa293c513931f1eba27fc48880ff06961b645b683a50aea0b8431e843303be28821f6c94f1ebe292a1aec86b01fa253c0bc83f107de1db4737886480f321b440d886b000e03f44a7817907e20fbc4b086c512ae1db4432800b8afe394a003c007125a03f44a7817907e20fbc4da83ed134e3aa42bf852b0a5226b4005886b10ca1db403c89b08017001c4a783ed134e14a44cc852b135a3aa407e818b132e0e2449689b50016265498d8321132246b436f81d328f2355c4c487b7133a320c4d8400b800e253c1f689a70a52266429589ad125a26d438a835d00150fb6003818b132e24b44da894f01fa16ec1f689ad0a9226921f6c92d000e26d42cc8713134224b400389b5129e1204339867b207226321aec0fd000e062c4cb8389125a26d41f6876d06ba26c41ee87b7063e36e422287688b77001c4a78871111a3d7c4d04549a08e267c4ca418b800e2452005c9a101fa253c0bc85811b2a3d7a003c94f0b0a03f40bc83f107de002c003876d072e1524431882311fa40a40c58942800f002c6d08007129e295c298852314ce248c52f400b800e34c4003894f0b0a03f40bc83f107de218c67988fd1166168c2dd800b0d6a40a425d8a4a8b7703f40bc894f0b0a0fbc1f885491046001c07f888728f60484503400b81fa253c2c283ef07e205e42a4882f1b42001c283800b06aa0e241c783971ade28ac503812d1a76287c6b28a5f0686166487284ff9a3e05da005c50701fa05e41f783f1129e161443188fd000e002c3258d1909fe28f420090e1146613642948a5e89ff03f40bc83ef07e2253c2c2886311fa192c68c8cf31166001c27f400b81fa253c2c283ef07e205e42a48823031a0294a2c8cf31166168c257886311fa001c811800b1a3228f427fcdb11495002e07e894f0b0a0fbc1f881790a92208c0c68cf31166168c2388938800f16ec50e84d90ae2001c0058599001a4a4401187910d9e0c6c2ec8c9f12e1008e2cc836306d21ecc94485ce801b166426c85710ee61e347ee86e106c60da42e792870f65002e50e8007115a15c42dd894f0b0a24b407e8a0b001629ac29a8a35001a03fc8458a410046493c7ee8a2d07520c9c4be89ce8047253c32585dc801b03f449688ad14160e3c2b8817907da0fc41f78f7f1032206c432886d06ba36e468e936f09fe4d3c516400b925a28749f28193145a0ea47024007943a16ec4a78585125a03f465b8007001629ac4cd80ff1efe296c7ec400b800e249c1ed80230e6e1f42003c927076a16ec50e8cb7121e001c7b6886b26de15944cf800a800f253c2c280fd121e001c2d185bb0b320ed450e84d90ae23d6c09690e50f461c9c006936f10da206c7bf80ff0a0a140c3c186271182118c6c5400d89b215c407e894f0016411c436881b1efe03fc28286e51ebe27ea005c571187e27ca003c3b5143a139c2dd850d01fa253c006800b000e22c445988bb1eda206c3f78f5b1efe4dbc2b2880d0215243e2dd85990f6e28744a785851492168c1498c691162279c14a80cf1eda0f544e48f5b1fe204b44874927925a380c4938a290f7629aa493c5bb143a32dc2b8894f12ba172c4fa899f141a0a6c19189330b7628742b885cb133e28341dd859909b2253c2c280fd0b46209445888b3025a3db442a881b21ca067c7bf86f50f4a1e8c38e8723019e03fc17b8a250a0a079449386e113aa0df41464a5b925a296c4a74cb78ae224b407e8389071e27d43dd8c3f141527d62b88c3f13e92926524894e94c317e42094a498976292252dc4bb149928762dd819901fa061401181b912ba038c6c0495d925a25724e1c94f097628724b9c6d91b3d16ee4a785bb1d59237e4968a5b129d16ee2dd897312a516ee4a78585125a03f40bc83f107de16ec2a4882312ba1b1636b857101fa1edc0e2934306c60e0c7bf80ff0a0e14142fa85550f621ecc31e830e8b7725cc4a789c30a5224b403c895c8b6724b44a785dd0cae192c4e783a9209101e636b84e70ef616ec1f6800b000e16cc3db81c5268636e4700836506c617d4362904111be0c6c3fe87af00f2347c65b49c3a7ca24b45308a27038a0ea44e14d9f874a23224b9c9490a56253a496c3f107de253c07e9283120a24b441392470b0622cc2d18de3094624f2496c92d122b06b448a492d925a25cc4a74d9b8d321e7a6c0c94f128614c44a94c2f873e2952522c5710ba61e3251dc6df1a75288607e8d81147527ae215903b13cb01b440349ab8e2e1c3414b488781fa05e41f883ef110d26162b887910f1a0d94330865b147231ec82b8a4693030cec6d7497f871204dc2c588e28e3f0f4438f87b492fb02b44bdc3b5257925de26f903492e31dd43d989e506c628842b3863f1fb925be14d8323278525ae331879492d3) (q (ReplayFast.packedGroup 6 0x15260da8aa116a62ce47af8677090212ec45888610e8e2c3c7b383c115fa3ea456986f526690fae5428b5107d62aec59c88871ebe12ec57488b3184a206c47a864b2552339c81480ff014a1ad46954345868a06521f5c54916a10d6654281b5154205fc1f5835916a2213c596880d16a60f5c06685d117ee15c45a18ca91166206c98f8ae9255e200430b877321e603cc1948b6d053a4bba406c3eb06b22d444278b2d07521dcc59c8ca911623d9c6818ad304563f8c0da8aa102fe19dc240931709562c3c57e80cf05fa264a1acc3eb150a06d4550817f101a2d4c066835915a608ac59c8f5f097622cc612881b0c96339c052888715d20e848438800910f2a1459c8f5f116623d481486b51036339c05292a901fe12ec612864b072e237459685a127164f2c5a1435986b2221a406c359161e120459c46c58d265122240c4bb07e319dca2443eb86b212021aec4bb10210d660da81ad154106d64068b4d0b0a20345a683f1036a0d743628b3909760fac3dd8b0f118e2b4c3958b2d18d2033c22d8ca911761fbc458822b07aa1edc5a7877502f6488414187a703e62bf42b28359070a219457484d512da3e4a463c1b506ba20345a683eb0f76221e1498b0e901b06cc36243eb86ba0fc436292390cba198c325884f165a333c0da857902fa0ea43ba8ca9116622241f58ad307aa08ac0658a031672291c67a8c7b014a03d412246c58d8a2c3c1f8835d075206d4406897505262b4a406cebd0d8b0fc41ae81b507961eec9aa43eb910e22c21aec35d16a20fac5a681b3036a2a140db8b0f05262b4c46387bd169e2ce41da83f1101a067c0ce805d025a0e5c11c89450d8a034c37a838310da0f74823831f24be2bf2463c3f1150a06dc58783b505262b4c40681b507aa44cc37a86c4901b0e5c4138f6d103623d443592a919ce40a468c83dd056e02943258ffd15d11b161f8822b036a0f541da819f019e0a0c35481e515fa21bc57483a103a63e4c41f8d1087d72d441f881b50eea203456983d504560fac542817d074e0e0414c81b1161e0e2c46e8b2d01823f4c8a280ff02362ba45a192250d8623e442991d9057d0fae1f88b51047225141f58b0f076a26bc7ad819f167201747af80d3070622ca1f5c397101a2b4c36283f1036a0e6c3df8faf169e22cc46e85a30a620fac59648c180ba03441c148879eda414459c4383903623d41c146c587e21b144438ad304562ce40d88b0f071612ec46e8d3327d22cb2443c6c503622c3c59c838b077e414406c88271eda31a447a886b0bba12dc8e083dd169e2c7c35a831f206d203659c880b877e12ec3e3c0d90fc91b162d083f1036a06640dc867587964d521f8c3f10901177643588f31af60f722ddcfd51b61152632a83951a6612ec59c43f183620fc4240c481161d0fc61f88abb036a1eec148867515a50fc655d83f1052a2c3a1f8ca8515762d4436288a711fa22347af8b3887d712bc2618548836b2d4c0da8ad31ed22ce21c1c007072e4aa40c68d4701e200c48b842f187861dbc0bd8f6d1ece0bc43fd422987320a7464780fc836b2d4c1f8822915d206d455d838d052a16ec58741b584522ba41f58383101a06d2114c3eb0452177455d43f196a60fc455d83eb0bbb0a540d88b0e8b9f0a74197917287e32d445a983eb04522ba41c8838304560f1c80088f31a8e202c596422984520fae1f58b0f09020fc457483eb07072c3c1c1832127462bf21f8c3eb161e0fc4240c29515750fc61f88a8487d72a142408b5107d6173c3e385dd1699173e5428ae9071e0f1c7728b4f23fa2bf41cf93488b770f1c92b8ee50b9d0fae542848116a20e7c1e3859107de0d0c55d83eb0f8e1f145a68b4f0b6616ec5964813903223cc7338d1889031b149988abb04c62514240480d878e164411588c720022cb44588ca890170f1c1158d7d2002192c96a46c5836e2d3233ac39f26ad177665e8b388b9f2d3c8fe8afc8b7714d42988b1f23262d0a2d9cdc7195112060038cbd07261a3432a88f311fa45447b687ed01524bfc6f184811efd152658f8ce116851206078880887e308ac9d18f9315fa02941f68b0f07df0d040ca43ed87864af498092ba8707098c1da829515764e8c1158afd01ba2ba47c980a507064af45424383852a2aec13193a315fa03745748229874e074c688822b23ae3e4c08c834705c20b6c1b6829f054217cc8f48b8913b503762c8876f076a05ec1c2829b25ce4ac447186750cee21ac0998f6d0ff6378c04a80dd101608a21aec58f167107860d78aa0836b06d45a6418b800e1af402e8f99216e23f407881050fda04f467390d1102503f6413890519224bfc37a812d1e5d002e202927a800f001c4a7891f0015001e4ae8007129e0f5c1f7893d01fa3fb4067905281fb253c25d893c80f318744f5400b92a624b407e894f02f20fc41f7800b149a160403c818b14de1db443288b11b620fb4520418b80f21b5c4a7800b125a29342c0818b145a16cc7038a4080f3253c005892d149a001c1f78481097601e433d8fed13de033c8af407991be002e003894f00160d743898de70ce601e42408a4280f3001c1eb835d20a61c4c6f390c709be05541c180fd1b5a1edc03c938b0ce6253c149848113be27ec51f8a47069604740f0910a8707001c1ae87131bce19cc0c5894f090228921aec00b1d5a) (ReplayFast.packedGroup 6 0xf741908b0302a2379431ccad90bbf3da459f42738b0621c44468b38812b2cb45a883b70b06168404a833f04e6348c35a91c111e623f464b8f6d1ece22347228de30f3e1f742d1427395362a742dd8b4c812b2cb45a889a913d60e2c1db858316862d4c88e82ef0dfa1bfc8e093e107ba4b9c2ef886b0c723db41788de3037e09cc04a87de96a72bdc57d8add15f216ec91249eb953e2a544f58a9296a31bd438d9451121a1fbc4d48aef169f00e458149a98b065144485888d0b4626a44824b4d953e48945494b2d8b062c2457e88fd111a36c458548878b062a1410d8887165a107c501854d0a9629bc0968b4316662a9c59f8cbb116236c25a1c58307162c3c46e8a9a965b04643a3834b0b061bd44d59451045e241448588f5111a2cb45998b399b622cfa596c3fb02320e9c8e093e10d6a192c866825d016a277c58fc43f02ed221e542821b02fa2a5c58f8925110d2c7e10d8b1f0dea107c5018a6f025a2a5c5848af3161612cc4124a3396122c2c5198ac90966330a58fc58316122bcc58583bd17fa36c2587c3b70b060e2c2d092ff11c6209c18f88f523821ad46914afd961a2c549128ade950b086c5428a4f15f929365268cf695fb2a1494a4ae9853a273a542c3a7150a15cc0928cf7023643142fc8197016a277c57493b1083e49444d24ae98ae62b4e20f8a02950b086c0d4946b14962a845428abb95762d6c5988b3d0b7629aa55dc531161a2d2443e8ae695432d742988b4a950b086c0d48a4b083e280c2a6854b197621ac4588bdf14be27542988cc51619280e1d3811907f6280a537c54d225929ae5769225168d29a65ad86c315d9299e58685311625297e5a4853116b5296e324829694af2c5c59a8b41096631a2527ccf7024a29368fc90c494972a7c2988aa48e7b0dd4693421b8b4203047e9873d04363b047eb86c90daa1cac0758117021a262c3e68421052d146e0a29274843716843e780c10b4235d46bf8fd302de058c39e8117021a1f34039841f252a10842bb817d043649d43b291a30933134424c421b8a3614543868a25052e18c43b585fb04352886332865f052d1f3651080248e7b1cf40d4872b01d11cf67e980c10aee05f42d0806d0e7a06a46ba8117021a1f3c01284650f9a00d438287650ed2468c8bd84988f9b01b482e80c10aee0e9c0be825700561c147e3473d80da16847e98163228a03042bb83a702fa1f340d4905d1aea35fc08b810d0ce24a54012841d08ca03a412b802b0e0a497c5268a4b1f6a1acc1b68285040e1cf45ae8481167929360eb82970cbe35f2525cb17162a2c4c5798cc715bd29267b1945094871b647604a4189a2220e24c8883093924de1d38c27126d28f60159266946b028c93a8467135528ce1e08c228c5f18a43178296945b1c343a78a0c94570f4c6894a2989be1482513c2a9224d287e9b48a1f20912896944898a9447102ca494a21a12a40ca50fc6630cba26aa50ed0e7223e3eea1bcc59b01be0de451f4a13937a198c32e89ab0d660a5a506c98913791ace26f86b2930f007c1bcc4e11d3d02ee1a389cf06f20db408c81d321f64afc12280b501761f44a0e9239010619744c38a110c2a181a4fac22b1f26281c8eb89f49417054483b4a07868e074c041926480730e1401c49df829e277a501c197134b02d44d249ff874e05f411583cd12661f44667923913f7198c377485f8146217a4fcc2a3019527d605a802493e71f4466749ef8456095a4f5c3210d8625024f3c4d90ade2faa4efc1450049276e56b8aa5166223c459e49d589822cc2443cac9077e2c2c06c8ac9162e2c244438b0a939f0e9c85149c9a1f647ac17049c583a63e4c12d8783209926562bc8994938707cc19d93a4936b4d0c9af865b143126c61ad93c2935b0ea40c948b58f1e0c3a23dc8b508f5269e187948693430f3419f94011341269605d80249343217c18b80bb054600924cec57902321b641a59489288a09124ccc0a51f4126564cb83d5075605f43b992d90f6e265466792390d921b543848a471e9a1bb407a82a9289e09124cac3ab0f6e333c9a68a510d9226524cbc7b70f1e0ff49e88995948e1c44a4349918f6e0ff24c6c70b148d2626331865d052d25f633d84aa86230c44823406591760e140324971938a0c3a4b3c38b26224ac24aec38f0319255e4fb909692a7192c8b0494f9f6a4fda4a4c40d0a0d25161d088c8911f05244474943814a03fc9e548af8b463f5445747df8fbe221249ec4c71fc924e62c692e692671ddc812480987420972003c00710110bae00382ea85a3001c16841bd800e06f2007c007001d1f8e00387e28fab001c3ea4885800e2212496cc8b02d20872493c6c327b5248e2b584c71a69247e30e8df8922b02949db42b59d6a0ad207cd12701f24eec1544911895e3382487c39111b90ae615c8f9a91bf0a746474229865a08a2463c1f31956033c84048878cfa12cc8ed41e18b1e0782406c0a50489150e1d4801c83c319ec06c9051105612aa0dac1b5154206bc0f045418a8615043fd8f0905751d1e1a5910c86b30e840e9829d12cd07860f08b4d0b022ce20f0c359169a06d40f04359836a2a840d483588a9308ac9cf86a90ce6033c25543eb909e09847604359836a2a84542835907d615243db87bb169e2c3c59c8f5f11761fbc8238afd052a2aec149936715a5))) (q (ReplayFast.packedGroup 6 0x3db418145fb8976130459444778b4622cc45d88890fde11dc958838515c5179654b819185262a42093c095024e31341e88f9d0b3246cc0c883a702fa16843e985d90c321a1c1158933052e26244e944ef8b0a160454e4303959241445854127824e02542fd84ef0bca0c0a2fdc5a1012a049c8a284cf03221f4c27785fb15a61d1c39183fb035216641d3817d0a9e107c4d289410456494c40081df04be12842fa85eb24d205d422b4941934a0e9c07488830f660dbc05191d70049220e07990f314811d1e20f8a6f140517ee1fd811903520e9c0a78a03134a153c0b4851f0b321ec41b783d51105049e0c880950b321dd42d084ef024e1764181871d0e461eb44c48a37137a28142fd8747099e030412d47478af205f45138457130e02144d2825a86071eac2bc81a90b320e9c20f852124ea137c27089a50e8e250442f4127832202540d485a10fa60c0c0938585157500863ba822b0041289e0608667093527ae1da947c926f29ac84191c08dfb0e9c01289a50df91d1e1d389a5212a1bf608b819689df064494a4303952e27ac5534191812a06440a8827103f20c0a0c8c0950b42064427784d1099e107c7e981630605064638981a90b320e9c0be92a702320fec8a287470dfa053c0b48a03134a153c0c8841d052e08bc44188012071220e07488830146511c4ef41918dfa24dc0c846fd86960464859830283230fec0a7816914062694a15819089df025438984ef083e0c0c0a289a50b321dd41d3817d02c605a40b58fd3083a1bf411583d5070247346a846fd8dfa1ed41b78fcf110746fc12b46fd944e43cc83944ef812a1c4c2cc877502fa13bc2bb80c11fa6058c93a888289df02540d485c90dfa13ba0c8c7130352153c0c88a6f029e05144ef912f212a3fec07480a28dfb37742dd86fd0b0a168c45988f51bee2bf2574c4c1161129762df8a5c950b16045854a5d8b8617041549066860706a438985990eea0e9c0be8a6f0a4249d450184df09c226940cb8117004a4254051860101d21ed41c0828104e20c0a513d113144e1a1a520c22f04b927fe6f3911f100d27ce7188e350d1e38ca4d0c2a724a1250630080e90f6a1a044c48fa08f57053c0a289a514b917962bc8a03029e00641fd81190e3a1c8c4c48a63247208bc3d2944102ee10fc76345d98cba46d44de42738c864ef210dc0f30f65049e0d48599074e05f42bb80c11fa6451408b810d02c6049c1ea92530cfe35c43d886650f59049e7ce85990eea03a43e6812706de086c3d5841f24ea290210dc5d9193e1c74510825c824f1ec43d9924127f103760af8157004902ee35a8940812b0e9c10d80950af2037459a812709b202ec36b90490a022d0432584c107e616042f241278436037459a8b17012a1dcc5a58aa1133a14bc0d48af1164e51ac5548385083e13046548c69052622ec0678adb0fde31549588321160902ee2d0809501ba2d7410d8b35162e2d042c08db111761fbc0d48aa9076a51f457883fb0175037610d809504e603742d0824113e606a43678127024a0edc2c1811b149a091405a89df134227fca28879f0dea19cc93a841d0ba626246b449ff8b06243466087ef135126862c18b3115c62ca454d938f070a0c9c4388d9325ce22346f184a30b4522ae9c78a9281bb086c139858313fe32a41398095115606a4516899d076e160c1d3823911623d9c3cf8a3304c608ac06e8151067e09c41e689a10c421c3c05a8a4f93120972516c5790e2e28b41fe40dd89022a745728af906420372519c4810cf22b3a4ffc481165122ae04a821b04e6168494a8a330352292c52788ab13fe221e5428531110e2cf2542cb371ed22b42455c8ab14af2c042988afa9157160c52b8b3d15da22ac6d84a578b0614c47a48cc1166d293e5988531165528ce2bc8ad293532b949c78b3c91570e143ef48879ed22b5a3eecb01271e2b72139c273097b2a5c255ccbd161509ce10d8b090b0632a44588f671fc609cc579929f019e2c2c33b84aa84e74c5c5854095843602541398b27149e14bc5a5427384e60254542821b0fba06a452784ef097a1bfe8738270897b27ac37e86ff0716160c88e87df0b4612f458e922515c11f7e1db88b1222e22ea3eec58304e6025410d85a1162a2c1c56f8b09072212f42d188b311ea2bf47cd84d90d6a40fc139858304362c2404a8b07097a168c45988f515fa13645428573162a2b7c1c88f9b0d6a14143c0864b074e4a340c78fa1146509ce04a8a8525a209cc5a5852f164d09ce542809525a213bc139833315d113be5a4852f164909ce542821b012a4b4449b85a1099609cc0d4834b0b761bf427786ff95f614bc57a44ef871604642c1911d23821ad4676836d09de14bc25e8b370b463da4458815915a113be58e8b1b09d613bc2598e828dfb2cac2978b188b772a642978a9e84e7025454292d1161a14bc5834095950a086c1d380950ae604949688cf70352046c862819707e651ac35a80a5016a277c13986ff238216ec47e86fd16691bfe59988ab167d16ee1db838b238223fc3f783dd063e111c0bb4273962a2b7c5848b0b072216ec7cd4095843602545af8b35169606a4a35827315e2489447e86fd911a36c45a04273812a086c0d48aa907f6295c5a080d913ea2b6a04aca85043608e40d48887165a0edc5a8809516662a9c577838504e6) (q (ReplayFast.packedGroup 6 0x7c41308adf14f62c2c1c782ff161a3d7c45888b31eda3f8c40d888911ea51ec0c680ff014a4bb4584845b096611c45898f99162a0ea42b8928107e611d43258fdd094e2a5c7d08302894f16846ab87d088e32c2c5848adf01fe2c342c0838f1336237458a42ffa63e206c2ff4261812a16840dc854108e207c425884d90b4205fc2cd8871094e1dcc1d48571143e256c2b382611ebe22cc45d881b0fde3d7401c87dd01fe027c28292810296431c23486cf088e1874117872d05fe05da253c8710a8211c425881f1126e3d7c45888b311763f8c40d87ef1eba00e43ee80ff019e4bb425389a91665129e2c0845b0966129a4d4c3851a462cc419386bd12a2208457b83b71b562cd249bc8710a8211c425884d9251a3d7c45988bb0fde00e467948718a8211c4258809510e22a247af88bb0fde00e49c78a791b562a32438c54108e216040f884b109b2025450f928d151629e44a880390d6a21c496e888d1b6229fa2a0c0950b4206e404a8a7708e212c40f8854115da24dc5778d1d12b71dcc25884d902fe166c2b8856708b211c46f780cf218e256c2fd8fec926f16046918ae31b6222ec3f79047198a2b746d58af08a83025453b838908e216040f884b1143e2bbc69184cb91ba2b8a238c0950b4206e4238912b167a02545408ae5096213642658b3f0a82431c37a8937168229244d4493789b2431c6d5895b15f22ca41d88c55209632a22a0c095096213640f88ae5150211c459e912b09962cfc3b9817f0b3615c42b383a9070a160c5a08def1b56027c57c90c70762315414d861d083e1c7495e886b10da28544c480a510a2150428244cb870a1af44a88821218e2be41db8727168111c604a8a8115ca12c40f885a108e213bc54e84cb126e09844cd8b2901fe3f14654493796820ed41c28b3f270e1e7c3ce86730dea2c3c0968a6f0d16209c436819f007209b457c8947159d132e1da8385133e338c57c812d0642238a238c09515022b940f884b109b2066450f928d198e2cfc57c8d2307620c8459492bd08e23422258c095126e12c44aa84cb1b0222cc45d881b0fde4c7c5fe44cb812a26c42c08937096225542cd8f5f116222cc45d8fe310361fbc98f803916861f745a380cf271e132c5a54955951214c454144b1812a16840dc81f1126e02544d885811af6309c6c088b1116622ec7f1881b0fde4aec7ae931f0072029407f8afb12aa12c42598b2a9b0302547af89b0984f02544d88c2709022bf2613c5810976309c7af4d7b950635ec2408a8c9af7325c54592251faa3d7a49bcb3915ce24dc6b8c53115d9132e25d84ca9a3b12045784937812a26c42c08f5f11623f8c25d8481126e2bc24d8cae515022cdc9c5931f167e206440d8f6710da22cc01c8af9136234745a08d6f8b060edc6cd85a293632b9498f881b10da2cf489589b128f9098696e8261109d355e6f780cf1b9d354652388348997132c8d94d31811a509a2a0c6b50a81349e3e98f9c9a474b7445e92ec9a3b16643db923e943f0ea40a58a1e89631c6c1e7929f02ba4a34067927514de137c20e84b10f9a12b44c4829706ea19cc3244c2791623f8c49b49558296266c3338575109e3b043e6874f0eba431c0bb907922c124de6f780cf0e26379c265c673095907c604a85a103e22c1c56f8a7b161612dc2c085a31166309c40d931f161a51ec07f88f5071e23dc58a89551f361a2c35a856f0a0e132c809807e8fab1f543ff41f196ca02542d08ebd03e224dc689ca9917af14d4552493797ae02540f885a10b3624dc1d4814b252a13642b890e5197e18746f7929f26b21f443c8493799da16042d188b3117624dc3f784d9007232fc3eecdef253e1f745824ced967a14d458d4bd783e22bb429a8ae083e302545eb81f11a2623dc68e85810b4622cc45d881b0fde4c7c01c8cec9a3b2c6c2978b369a272f5c2d08cc70b02168c45988bb0fde06e401c881b263e33b426c928d19e72c0c4b0931111d22c12676c6ff15f5331e54e8b3f27162cdc26c928d15f200e4438888d12c2168c2c18b4083e32a4c57285810b4622c47b381f1192e4c1457841f195c22bbc2cd852f15ce25840a590e515e207c4a454bd794ee2a042c085a311761fbc01c86ff14f12f465eb853517a123de26c857107521b5c4cd90491d8223da661c0bf02493306290814f225d27ee1d4854d09be1e444fd8fdc997f37048634cb7a4f232ae31b8c9f8be208524ecc22b13b1325e3db8dac98ab51f48238a76984f2c4c29a8b068093012484e4a69a10629a2612c8b311761fbc4b34b2d95be2c3453d938b16292bf65968b4a94d329a45a34937903623d457e893715162d2498f8aee98474e2c5ad4bfd961a2d465738b4713d62a7a5a6ca7d163a4c7c5704b43961a2a0c5a3904715f52ce62d0809503712cb65468af127162d7a569c38b07122a2a55dcb4b10662b42535cacb10662c9a526cc7d1609280e1b19072930f06048cc496b8e261d3c65f494189be28823e6c3a90daa25aa09dc13b00f91d1e38989fe88ef0ea4314875b13121e52093ca7115262a7c9c58aa6824b1f3405c8024812b05f41d380950eea16640d4812709b215cc0928d7f19ee046c2b38a4d07e6065c22c80a5016a277c8728d1f083e3de40bb8a030dfa425c18f925106da3fc423b45e585262b3223bc5fb09de17942d184771162) (ReplayFast.packedGroup 6 0x5440bb8047027e427c00f81d30255330e84a8bdc98ab138484a8a1e818b15ec062909b225101267e8804904b130fe1c08a1f27e214824adc77714423962035c56112b5018e03580630439309e0ea8216869f2ff41e3822b07360d3c31a8fb7011a3c3410e802b050207dc035898b1f860a5c4d583810d561d9a5fec3c70456038c1cd90a91a0e186c1a78a851f6a1a0c3818779017e02e44ef81f5011a2f0e0bb883b02492a1668390a90c360d3c1e3834504561f14071839b0f363ed47d9868318561de412c82070d522a125cec1ad004d2e56161879e972716fc8a44b438ac2287a2dac5b5104d2ce61f48026963f0d1407186ff055247347da8767040e3d3a587c22b13de1c0c81981d5272e0092542d389213603141c0801f239a4e623cdc3c704560e6c7e8850b0f3619a2531ceb314b31a4c34e8f269493096c12b8a2106ea1aca41dc181107528ce0e9904d1f2528964d587688a1709742fb825686ab419499342bf86aa0afa0fed3971441057e0fe815f0a15288e115909704ae09742fb86690c7a496250fc55f27520e024d8c025134a028a4d1c67917b1256e26f93a9224e0a5a441c9ab27e2449a2ffc157212a0c1a163cb1314f62bcc58681f192de2b7a0efc391071e2e1a0d2c441086a38a204ac1e11615009e0d281f103be22b401380950b422c544ad8a7b072e2c2454288dc83bf077c0138a6683bf077c16381f085870e5c4d841df8b4202540f881df058603ac4c581b9110617fa0efc02703be12c65648b17161211de260883283bf07c404a85a1058506960ef81f10b42069440487d2834b077c0f885a1034a258459c42c7812a168423b81b883bf077c16343798b36052c51542c78b421f440f887cf0db21dcc1638b390b360f4c86a834b0296433451541df83be0b1c2d087d3012a07c4258822b0b4206e46108def134642aa0efc1f1058e3fec9538a4703be08ac1d080950b420de43328258940703a409249b18b6a2412404c571187d0b1e0f880950b4206e461089b10fa21f4c6f782c70b4220244d8c027159202540f885a105862c5c3e7883314862ba2163cec10dc609841634809812a07c440485a1012a07c43e881b91bde30843e987d1058e32fc38e87230a9a26c44c4822f14c527fe1d08f8c9347166432e866310021eb481c496b8a9a354a49bc15f02ae0492443ca8114ea4144538487182424bb23abc3b107662b1a23aca4b110e2a82160c4670e09069643887ce804f02542d081b9034a07c411583a102960fec2cd8a2b03ba4eb401341a58b4202540f8802712b611d43ab80eb1316220c3e89295109e1bd461081b90c3a107c0d2866514423f8415082c1063e33aa0d2c3fb074224dc0d292c7214e42540ef8eb5052d24de8298125017e280a441c34b12d626ac36e86310ed51d5e2d0809503e2256c0dc81f107f60e842d090c709be17fc075898b252a107420f8a21052e077c20190a7198645822ffd0c709be0d2c52187cf0eca1da436e8613052e13fe075898a88eb168404a81f1004e06e44ad82c307ae37bc3ba814b07f630841d082c70e3a1c8c510929508ea24dc1178ded04ba096405c8a3d163d11d63e987a3131611c2163c3d70eea052c4ff8bf7058e1f4a161c5ff0371009e2d080950372052c0f883fb0b36009c09090e50c3a11d41e98a2b20a6004c00882e5087e29940bb850725820b0c4d14475804e11d42d080950372052c2cd90e50dea07c427f87d1099e17ec075941b0a823cd223ac0950b4207c40dc8def0296166c872861d09fe0e8423a92c71012427444180cc88eb0b946f742c192aa2a843ab945082772cd42598b40804f11d42d084cf058217ec2d08095037207c40a583fb0b3628ac08e80270332143450f8e851d324a54078842d011238e402c813a943f07c404a85a10372052c1fd859b145604741e99053074230841158eb50fa61f444d88089252d26c60a58cbf13fe15342ae87a30e4626243248a62858311d404a85a103e226c440485fb058203ac5508a331e690b062fd85a1012a06e40a58c2103e20e846f783d7189a03340378937258e295c117863d213a42fc160825e901306e41fd8c21215a1f4c3e892711bde0b1c38e872313124b1c84e92c7083e425440442c782960e846f38a6f083e18648798329058e51524d8c47525291c5e89789f704b911d62d0809503e20d2c0dc814b07f6166c23a822b07a628ac829811d242a509a23ac5a1099e168404a81f106f217ec07589b108ea3cd4519854195b619ec5a044758b4202540f88379069606e4953814b07f61f3c36c90cd0a82414c80b841f212a11d438b8989101111d6537847493632aec2978a6a8a8316843e786d906960db4675437986964a9c0dc8c210eea325c3898def0af6379c2a08a470cfe0de408e910c84c31e8c13049a98dce288a4cdc07121c9256e2b784d9037205fc2cd8a2509b204848638fef0c4e438249bcdef17ee03349dd92c714b123de94c808d1d8d21c695392fd11ee10744c444ff89b2048468a834b029613fc86347dd876e0ec45e145ff9bde150696393bb0e26379c0a58747083e1864073909521e6025c40442c7858e429a258cec10dc61b446a844a7973a14c45cc447787a608ac1fd834b0296414c51f811d242a05da23ac4770ecd11c62ba8a6285ff2e4c2988b9484c3262c3d641f1812a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287c01093f10a4204b48e6816321c2049c5e981e68337009c019839b033611d4010419b804e00cc1f787bb036206b427780e30bf6168c45988f506d6092c2cc857b019e409c0cd93f121e115ee013803307de1eec0d885a107d206b427780e30bf6168c45988f506d6092c267859921521e6c3d1939321ca47340968d81104a3bcc580424b8bf6009c01983c704560e6c2d0857b04960eec3f280cf21521e6c8de86c71b8e01da363ca1f19351a165ae8aa51ed62cf227fc3c704560e6c7e88e5927264fda23ac0771b8e51da1f1ca751ed22a021b5caa515261dfc553413f827e2b6a125cb531605085656b80d9167907e656b90511679079e59e8b3715f22a044b78ae4831f011420d413f9682414455440f5898620ca019c02724ee009c1cd8033269606b49aa83cb01d61a14761836a80d726940c792508067009c93b803300d6331c019813f00d64a7c0138335078a168436380f509fe11d207ac335078a18d438d8f0d03aa35ea035c13f011a3b0c019813f004e16841cd83e907c6347499f8215043a00ac0eb81d30c5a01ac07a80eb17aa262c14b841f08921114092849b04964e5a07ac3e307d20e6c2cc8261220a290487980f51b3e20ea09fc033004e04fc0f38cc707360cd41e281fb03f21c6c67941f99af602fc0ea821f232e29220f3cec3027f00cc013813f066a331c10a821d03ae07546498937063104fe59c8033004e0e6c2d0813f03ce417c44382110c562f540fc48878b42009c0198b39027e079c07584d116ca085c61381d3035a06c40b78e0128d64ea42d18a6b0d0a14bc45888b315763db47b388f50ade141444386b520521f843338a628fc32a9c9258b5e83cf079c39186192209079e071839b03ce085c31b866503f34df412c83751c01079e2cc83e30736075c0e9826100d63304882413f804e0f8c59c821d027e184c0198027036206b4a358b650b4622c47b68887116623d440d8a6b01d6262c59c821d042a075c64981d303aa32ac8cb82970f8a138c092852f029e2aec0bb8a6f03ce03fca3d8aee827f166410e80e3196d00ce5ce80e9027e023409f8027073600cc19a8b9d0b42134c6ee88c303f6081410581f91b7225b43e489db0fc21e0c79447e18736096412d822d0fc125b637f8032918737742d084d3004e00cc19a83c50bfe230c38d87290e4e1f24075898914c600cc39387290e362e7456585a109a6315431b45ff8e424e9209fc027073600cc19a83c50b4225b40fd8c99027e087c319863503f236e43e481511aae0964325898900ee24ca0fccb7d0d0d04fe0fc81fb07360cd41e2802b03ae075465885ff1aae2dac1c082970546009423380a304a6192409f899f01d53266873896c98ab03ac5ce86310a6a276a527ca93263e29c24b6c02700660cd42d08215043a075c4b6933f18aa03ac3e48335043a18b410a81d503ae0e6c1e2841f1962293c125825316d604fc0d88c331b35293e64c851f0e42355c5274c99a74a3abc5274c558e4e230a4b6cc931187054418c40339d8600ca342ca91018b2b3c65e8ada8067031404680c516722e7401383e300662b2a162d01319320962019cddd004e0e6c0338ec722d644bc2138217184e441401981d3202631540b4816f14de14bc2818aba818b3b0c06240f592da2902062c02707362ce410a81d71186087431681d307c601ac99f85a1173a107c6c98cb1018a1f2423a8d950ae22854280822d01ea032a062c1b1042a107c658821d07c618b40eb839b0b321eec0628a410d0a44140bb871d0f5a0b1489340c5842a075c10e862d03a601ac0ea802b267e362c06248c39d86230a565cb1915962c6c0f08a9891872ce4461802707c62ce410e821503ae324c80981d30bf60e6c071875b0c5601ac535852f15761404283816314dd115630584549bcb37941264e038ade102c2814e0182d205bc041925102490c06180928096fb08bc8344b6b878a24ca15fc22b21420aa42908561070106262d188b111663d9c40d88510f3206245b58b7d057e1f926f4d0a91a0e0fbc115839b1bd21f247d98bd51f6a3b047e882590dde4f4c1a681f50172081450a89df02ed37a61cd83c72152341c11593d304563edc0fa8a47272e04926f2ce65055136ae0ff8daa809308ac1cd80488f0f1e1c32e8e9e9b9f0a0418c4dc78c963e1264dc7751935352e26c8d4a9b8317ac9974a41a1e629026dcc599236536b626f87d89b571ca418c4da183a6342687d8f928d0b0e6c20e851f220a1a14520ca410d0d13fe36387c91d82199c9be89371a121ca427f85d29b3f02fc05c89df02ee285420f88c29b3715c44c487950c92174a6cac57109b2140c6c9cec30e0e08726c5c7c90eea1664761821d042a18cc0e9824b07024ec46c090e50e0e49042834d8182c61c1c2834cc782a2021c66346c78b3246cc39386c71af724dc68446c783aa4df436390f29a3b00440ea8d1c9aaf0dd411783171aa71c8414b445d89be117268ecf0d042a18b47fc4d0986320c5c15181f9024927260e989c891873b0c4614cf3a1ce230a663c083198d20ee9be80b913be05dc41d930b1d86181a671d0e71d8e0c6241dc0bf024a3b0c10a802b049620ea4e5c9a5031e055e0ab89ca9187230c6554cc782de272c092445d8e4211723f0c1b126f51a163f0863d0cd21eec3424cab9956087209fc39b0362) (q (ReplayFast.packedGroup 6 0x1a0463d47af8f6e4d340e286d726860d941b190410cb60c3c14b87af0c1e1d8a119c2331f4e07fc4b490e68f4f0cfc9a689b488e311c432d86611aa21eb4368897688e315d4a2a8d7908e21b8c34088348a131b4451c8a471e5608cc0ff8a1086ef21642ba87730cfe1a041b98a4714aa174c26d90570f4e0c3428483770fb128e62ba8373046628e24d3c3d50f6e4d344d38a5106ca366c5238233052d366e3db86c92081269e2e38681134d365632d86611471364e330847099f333e41168cf49b1708c442340ab82f602aa17bc26f05ed02ae2c88389076e1dbc47492e710da19dc61a859107120edc47492bd0af61abc43580ab01e23db4003819e90771edc41d4d81871e4d1a6bdc38f1e061afc7e64d2186424e8268ec7852575342625a92029a0f29bc18d8fdc92fb03644be4cf5821e04740124a6b8dda1c5419f86db0ec9265e1a98fc6932304b4931495b90d63f8c2a4483b87aa265c2a592530f6219fc41d46c1a47e1c54376833f0a962644307876885eb136453542278b3212d481c867312b506f61cb86c3263e3ec49674101872e1db414d81010d720adc36087e705ea089c0de4cf38f5a25da672c1d3068e34220e0c325110d06fe0df81c10ff5336633b874093bb1af41c889dc89fb161c27e4cc789ae48448bc4cc583ba009245cc3b7117247c244ac45b0cee225265cc6790e8100761d2801c94b316440bd876f14b232ea65bc5690a091e863d08d64946716441da86f9064a33c491380cf120e243414388570fde079484782f68ac70e5c2b148bd83a63e4c51988bd21f532663808cb898ff4e9c9c74c558cae02b46748edf1b19309e4e28e7b1391305e51c87b498230c844434bfd8b563baa188c6f906211e561d486630bda1e525fccf0f086e38c24e9c3a90cc6274a4fcc22b079a27e25f7c61921ce0a1a5f1c61308ad2f6697f8de3243e0afa5eacd6503690b4607882d097a71af419385fe979305f41d3802097871ef49304bc18e26239a2f3c12d1bc107462f381d0973b160c40c881b10463d9c45988ff248e4cb42d148df8666237a3d0c82d12161e825c8c6df0ed52e263398ce4970735945fd443387421dd43db86d916da1e3c32e8432849712cc12543398f7e0ce2507c231141d2df61c3838517f12dce1ba836705bd2dae5588ce914f52d4e33b8b0a96734a4c45849db83a628cc73d82e08bbb30c45e042f18afe160463f423d90260e2c88e82f1047a34621bfc92506fe276a0d3c38b076e33142ee886d1ece23d40d39450963f19dc8b6434f869e1592565c0cf13712aee25d8b90950b1f14738418b9f3223cc7b692ff0316378a535c5712522003252cc4d510c929261c3838515591e660ae8fac866b0cd43cc4a418716237251ec4df19b1288e1a0930c943f4c1455b4a0f879a42324fdcc83154d276e199836a939f19cc90049c38982303a434d21f10d233d24d8c581182d25fe33e84b710c125b62c0858317b1256e7f1826b88b61292134c26904da09ac73646478c8e11a24a7cb8319d230024a4ca8119d22ada49bca8d015a2b0a323c6470701240e2b88dba91c716046d842699dae09a473b48dba12a26c2461c4d913f522d60c093de910f0eec4bf48838692240a27fc55d09fd216e34f8a5885a70b4c51e483b8f6e22d239ec3a10e7920861e689c28fcb0d1c4e747dd868e4afa3e3c11f12910d762c0835c8f3705145f1470f878a348206dc7c301b51c0e1a5906083bf0e140ef46ef876a1f72345c02703691a163a8885a8cb30f3446d4429879a10a230dc3970d1510ce3db84328bff0e24410457b876a238a27fc54f227d10e672c8dec88630f4c507436b8742304203dc43500f50d3e7b18f48857f03c400341ed8f6e07b2126c5810b0a2f22125c3bf0f8d066e59a86791599062656786791681049e5948659156d032e95386dd052d01a6233945a80932dcc0ef8bee806710e42184027804e0e6c019804926ad018e37c8a788093009c01983c704560e6c2d081ad07de032c19b8151036236ac024895b09de049c6f480cf204e057c3e48bd51d823f4412c81f3273e3edc034925f17ba018c35a80a5039617fc341829919264ae4377864302ee125c07f84af0311057e2cc91b30e4e373a093c33702a236ac0d881ad078e057c38786ff14422ff484b8fd0809300cc01380cb066e05446d581b1078e08ac1cd85a1024e11d4499819b0f92262402486a8833706c419b81ad078e0e6c3e2815f0e36288c5424127804e00cc0658151066e1c9c92f40cb8066009c2d081270196092c1a8819a84970fbc0d683c704560e6c3e48bd51bd21dcc7e8902717ba23941b5814f1f6a156c15f419b8336092c0d6819b204e06c41f783c704560e6c1b58665110613c44728257049a0d3c58f436b878e08ac1cd8fd11cb2253c472419b83620f1c115839b2152341c5fe8fb50c3600d4510870326fa096405c820513be07d45e140cb824e009c01983ef035a0f1c115839b0b420fa40d884cf0bf6066c3e4836b019e012481389570d0a1e0ca3b825701960aa47da8f4f040e3ca21b5c3c7073642a46838fb31f6a2e243818f8509fd066e1f781ad078e08ac1cd87c5150a0124813895728ee142c6f28256824f009c3dd80e3006616840cd8de9024e092e0368fc2824f009c0d69027019e06c42cc80e300660fbc1e3822b0736) (ReplayFast.packedGroup 6 0xd1c2d08f7305da3dc45b242ed8e5e3ce476c8ef505da3d2a7b9c6d11b26196c14b834709a23dc60468de89e9f166c0a583fb145604741a38f4d810e05da7a5cb010dee2c12621c35d052a310a79fc4c316493cd638a865896f70e645bd4b69872e2da2795c4c30b453c7634087232209364e2df85c11b253c367ac86829e1708746f481f5052e00941188eb49e132c0c1ae8af89e0709e40fa941c9de7124c12f4e6d8ca63632178c58305e11d3e7368a3e8dbb1b743a74ee383ea08725b6c7b716d91d3e3a78a4701993af63df8a2299df1534905494da0fe25321bec2870506183c1be474f8dba1b343a78cee9d07076c5234e7b86ea3a0c1be4e67852a2ada316c62d0c660a5a6c4c8f5103636247334e7987a605fc83f8a1105bd37a60fb862d043936266739471158133be5238de699db07dc7b84a238732288a60fc0711cdd2f461189032825313640944bb98b8616fc39a4b958f7622b24d1c1b50b032d8c2c089a3049616145ca8ebc973b11ac164881b11ea399c6748d1915812e560d88027195222cc40d894893472d8c079802705222a3a277ca8f14e213bc2d945818b022d8c4d1880b1651268e0798b631d7a16040d885a113462e545ce89e710e21f240748b6509a239e406c8cec973b009c5ce4bab8caa1d025cece7b1756202c5a08bb91bd12e5675e858116c63abc4048b950a622eaa5cac80b1679268e5b180f3134526a62988a889347166412380e30eea009c1a185a101d22e5426c856f024221c428289a913463fbc5b284d10b8e118c279863719de36246de874b04292e5673d8b95173a2eae4058b36973b16d429881f8972b0a4460f4b69973a3dfa4d1c4d913521eb465291048b033af45b180f30b022a6c0d889e71d5e038c55389a312da2a7c5548a7107822e524d1c67b134516062c08a9b0b06009c525880910e23b8c553458195362aa40d88599048e2a9c779802716ca2f442c08bab0b4622cc26c856f11ea158c5b44ef3804e21c45d5c29117553b8e5478edf96ca2042729c02714f62c546418ab08b6b0e5c2da4de9967e3da45af4c1f983214c460f4d8f957214c455f4c6598ca14c46304bab975a14c45d54b71852a2dc265cc3a30db20c34330865b13564a9c14b834b0c261d9a5b4cb610d1a2da2045cb0901162c525dcc2c32495264647988fd1eda1fb40ce899125512ede32a839519712ece453838297470a4c5b14b7985260a445d34b7589762a725b1cac50d63394c0798de91de62a4456d8b630d620e643458b7516f22dee46f80fc96f349ac5634b758d160e6429181b116ea2de45bbc29d12392d8e3588edf1dc51ac63588b6316ee161456c8aab1d5e16cc5664b7783622dec65e8b7696c72edc5d18bb91b1e3abc2c18b630b662eca779cde91a52394a771cad927ca2b42694c7bf1a513b8634c869f0e8137a67298de919b53b7e291868a9bd337a43454ed7935e35923eac11d02ed175e3ea85d69d3f32a474f88b28207040c0034b7596f649ac5ba483d8dbe0d2c83e82a11baa4b4461d83a31a2a071497e81c3107a1c2431a946c9ca72b5c7158e530d631ac45554ec981e640aa168c05d05a23dfa672c0ff19c93af63458cda9ca7394c56c4eb389823ac2063c331053a0e940be8119048a450c16d93070132031a758c1371049373e1c98f6e81e703cc6e781ad15913abe2ba8a848d630d7456740f381e6373c0d68ade85531ac41544e8d810e3f3a07cc77502fe37d411780f89d170d745724e6f80f244f46f340f3835a3a346e78e6f1d5e3a2c2d08eb1139203ca758ceaf02421b7c69649c9915a04841d08347139103ce1d087d301e53abe7458ead836a3aa62918b0c9d3f206c4ed4e8d835a336a745c1ad004e336a741c1db2871254e6738d19014a254a73dc29114e503ce1eb817f019a2fdc0798617045e0ad2737cdcf1cde06b45898e2b19b539be0d68e6e9ce33d7c2918b369cdf373c58b8cdb0b0639bc7bd890b111a39c45218ca9161139c601383a10b421f3c58a8ddb1ce139de7af8b0a9ce30b0c5864e6f835a06a453d4e6d83460452733ca8b0d1a29ca732c4c1283539661d08dda9577130455d49698aea199c4b44e058146211a116c22d2065373e1498ac50526373c7028e5395ae381c404853115a138161498dcf15ae3814715c0271c0d38161498dcf15ae2b640d38adb155606a453a8c830a622b345688e051c0f14ac0da4e059bde13646918cbe9363160c4d84e01851e2afa6f6c4d9029623dc8634dcf9b9e0a4c5624dcf9b9e1a2c1498de983a6148c8d68ad09bcb0a4c56c4ddd89762cfa6a1c3a1069605fc1e7829d1a8644848938a189bb70d2c36f891d23061dac3b282a12629373e1ed8cda9b8f2d2c6188afa88670f5c2194dbb89762d026d8c0ff1fa536ae1df91ee9b3f0df41424d9b8eda204c2de9363257936562b78dda9aa3050c9bb4cd18c9643aa5fcc0d300ba0e0a0d2ccd1034a2fe2668c42f087610f47154c7b809e105a378d11320c61bc2528c171276a2462522c6630dc226f251cc36f06ea0cec189489d920a209c44e49b58c8642224c2cbef084d0a8e151811123e916c62d8944d148d0bee09b82fb1ac920d641a89850cb619843678a4718f525de5f185d292d30e94a448cd08a1315d4198850928aa365432c4509874a0f543718508906b35e44c28a450dc2))) (q (ReplayFast.packedGroup 6 0x99416c8cb9216230aa16cc59f09c9031e08182d9170e031c4a783db0b421f4ca0c834707aa1dd408c83a307f631342cc93f30a121ec433f90b90aee1eb40cb81db25ea02dc05e8f0327ad031e5c382d9020604640638347129e142423894188a130e1c2c29295011a05dc096857b14ae209419289d4818f14240634b8d868e076c9344b87820606c453346f982060df60d88ab085b30df4550810f036a173c16c437d9542363c08181190746043c1fd83470b9e0df41c386f90aee065c05e814f21651be652b87df069e27545ef437d9542040c2e785a106fa1f245118a6686fb0d1c08c81b118b20df40468177025a1e6c86486f913aa2092525c68d18e5285e14e8c8a9357148c9358bfe92f3306c2918c1c8f67301c2918c088207040c3d9810f149640aa3d9cd8f12f2043c5388295142e0d2c087897902061ecc75789ab28c11ece0818979021e285c3d98b8724e616cc5e34b878206285c525c3c70f8a365a4d5ceaf13562f2c2978bc4942f043c5258979852a285c4bc8a8d170b32f45404a1792f2285c5a58b6d997a2cda4d5d2a70db20e946c9830d0cb626ac317c62f0ecd285e0818979142e16142d98b6d095712ac58b4b6d9d5e2cd465e8b28942f25e42988b5d197a2cf23eac3cd0fa925e614a810312f2285c5c28a1702061ecc4d44a17852a040c50b8b868f670f543db834b0db237644d38b6d0a961ecc88a876a970f25e45864a178206161450b881b1166168c2988523036a26dc23889d4942f0f54a2b8ce901fe2e1c3db834b0db237644d38b6d200a0b842a58b090bee285a5c3c97916d62c4c2388b718a4e06d24bcc7bb1445040e0818979021e2a3a4bcc10314e6040c4bc8b7115722b0c16183c323e62ada5c1cb8318112dc6081894f9572363c291852f069606d44a78ab296d32ae46c78ab114bf148c07181b492f3040c56042ff97aa2c0a065c34b254e1c4c7fd86810cfe291c06592f50ecd040e081810f154e043c081835d1539040e17f810312f22e8465e8b9692f3040c253c35d15010bfe08182ff06962ee45ed8b871732148c2978b71129e2e3217fc10305fe0d7425341d983b2009249dd0e707cd1b7616892fe820725e452f81030b6b2d7c131ccbd167d040e13186dd0b6a0d7432a893b168245445b48de325fe02a40814a5f9772311c1a58a5f0a4614bc14a8c6f129e317a623cbb917b70a541a58bdb0a4614bc623894f06ba318a623c35d18ad310614a8b0a97e70d745854bb981c606d42918a0f966e0d745a449798b4225e43e48a23177216843e48a23141d2f6e1ae8c6092f3506462689789773297c298829518e1297e14a8c6a941f0d7414a8c6492f3161494a8a57011a0eec1a38a5f1322229a4a7d2a70e263fec8698a468fab07cc6204007997a4bfc0038de28e9f3384591472f895e17ec6708b648dbb0d7459b437d988a14c462342f1826e15ea16ccc8117b6148c295926b18a10b5614e92b7023a33d215ac94f189d04760c18a0e821f0f4c087811d0696072415a80df01c233d41708b7305aa08443b3876b0f46081414242d5823a0d2c08782d9056b07241a583d3100e058c1708b73233a0a24141867f040e0c3c3b341c98d9a1b7208ec1a9021e04740d685a122b6037c0468087177238140da852b0a520df208ec10f05e20d1c1d282d5023a0b6440381630392379c340867f142239e417082a11d0507264038163074a3a0497781c9056a07a46768a10856b051c0a083d302fe211c4bc8231056907261d2859d07a649e40e48e7885e30d1c178437d8a4631da178c1ad021e0b6440381470b4204743e9913d01990b6606f80e119ea509a16ac29d02920cc495b8807284e037c67a421f948e367a087c1a92312043a08ec14b0faa2ee2087c11d021e087c0d6810f05e1087e33785a10bf6133c0ffc2c91e6504760ff810f035a047477a834b05e251e48ee8764823b07fc1a5810f0dbe04740da85290a462c740468635043e07641e9817f00560b5480182d90702362c0bb411d8696052c5dc811d1e990bc62d087ce83ff0d1c08783d303fe07a45dc872f05e2506488381211a6e50dc8d4874f03b60df45f98dc716ca168a5f9c02501063b8a1bec20706f92ee61fd837883ff043c0ff82f117e6441c0908ded0e9e38146e385a3095e2ee45b24e05a20e211c01280832531371e5e880a51b8d37b6087812105e20044043840d287a02946e385a3095e002c5b24dc79b1222ca5f9c10f283207fe1a383d30296414c1fd8ded06f2505c08e81ff05c92ee620092eb26561554a32927b02d2022451542ed8a5614a459141ff811205da087c773074a043c14e814906624adc6b690bb046207fc67a8e78821f0bb436c81e9074a043c0648bf30b42043c17684cf0db207a477a81b506962ee4294852316392ee604686351f9e1d9c5dc841a97e7441c5f98121123a1d3c515945906ea3812087c2ed0db20e946c9830d0cb6371c0878b649b8f0bb436c81e9074a0c347858ef5036a15fc2d188b11ece148c6e34f0ba20e2fcc68a874f145612545e88846821f07a477a834b07a605fc04686351e1637a43b3810f0282457277ac34b0b36052c1fd8a2b023a4ca41704ed98b4214ac8b24b6b96d62c22176c1ad0b421f447a781b5068e3b642d085fb099e3ae41764ed9874a15d43c886d11b261e4c32d829703ee) (q (ReplayFast.packedGroup 6 0xa6c1918d7a830b48dc47940bb89762b92047c4bb156d0176155805d0176023c079818481770e640c793ab07320aac02e86b10176023c0c789a30afe03cc0ec81f7036224745538a7105320e5455481791e0907de155805d1346148c04780f3153d06165bc86b081770614047c2d903ee0aac04781190176063c02e89a30a1a09ec15589a30d620a3c75442d983ee0aac02e89a30a46023c08c80bb031e143455c827b8dbe30ec13d41f78362023a063cb4b24d62bea047c2ab00ba0b64155805d0d62063c4d1850d011e031c38a852903ee0a4c1a587b30bd2300a0fbc3990671031e04780bb05560174358818f1346143406385290b421f3c14987b318061b7ca3c40c7853a02ec155818f00ba268c2868399123a148c4bc8c1916f62dba047c08f01760aac02e86b1031e268c28680c70a5207dc09086df0526142469b8c0283ef148c2bf850d0f66306476b8bfe818f34a40c7408f8556017404789a28177063c155805d134603cc35885a103ee04640d892d912e602ec291837d051e031c622437d8a1a26ac4bc41f78556017476481d98556063c1a5805d1346143454285530a963abc3e28f370db21dcc3b2876b0c6244547ab87090cda1734320870f0e69063e155805d01e6063c23889a2831f0aac02e89a30a56063c3588e011625063e0ec818f055601744d186b1036214ac2cf8a89077e139c2bf839316b60ad445341d983b20aac02e89a30d6207dc14783a283ef0aac02e81f683b30aac1a1818f0d6e017435883bf0242268c2bf852b0a5207640ce8f6d1162063c155805d134615fc2d189d523262c8a16fc13714f10b6614886b083ef167c4d1418f8556017404589a2830b0aac02e80f3151d043e2958b008117143476c405d821e0174045818f0c9102ee41e82d880bb043c2d08185181a043c02e80bb0dbe048404581f71a762a5a0fbc18505be1684087805d01760b640fb81b50afe022c54b8ebd06fa22c44598f670bee30c455442df821e017405d81f7036a15fc0458121174e28ec75e837d174a2ce455440bb81760a5416f40bb817606d4045810f07cd02ee087805d01160b7c373868d0faa0a545d78b61281e2e9405d90c48dcf0d1c16f808b00ba048408786e5115a32348d48b730d1a076c150836d07b616843e88a4714e223946ea468d85be0f6c087902c8c932a5c2d8c1b114e10b7e16f808b021e06d4238c52b15490f9e2958bac85bf0174404808b021e168454b8a2305be1f2215ac8f311fa3db43f682b4817b206c05e42b5833a02f67b6876d02f6067c0df82d08117017409082b501161b7c05e81b118764b4413dc58504f6168c0da88b11eda35941f38295155d0f9e0da8d651e122e0a05ec05d0116161405e837d82421b7c2d1827b8bf634dc5b240bd821e168460688b311ea017404586df056a048405e8f350b9e34ec5258c0a817b0ad402e808b03ee06d44588f6d1aca22cc1a581210bee2e0c75e80bd180107de1a5812113ce234431a808d2042147c0bb41d9825a4d944af40bd878e0e647b38f6d20020f9c0fb847081170ad40ec808b052a017415a81d906fa022c2c2827b11e602f40da859f8a562afa05ec347218a02f435a91c119523052045c1b11562022c269c1b5074714ac589437d916209ec14a88b104f63db402e812103b2040c0d882b5011606d46b28c431891022e0d88347017a022a13dcf6d00ba04840ec810304f63d6c09684d31baa15cc1a3812109b202f40bb808d28bd09ee1be81d882070e8c1a38103005645520ecc10f0b4230341a382b500ba048408785a10b3e16c416687c90fa60e6416f81b50c92455408e829d04f64adc0ec46498a562c046b2882711ea2a244538b5a8b63043c2d085b08b3f0ad402e810f0b422afc29581b50372192416fc2df0b3e19ba324c2b50b421f245118ab08bef23d42fb88a7160517de3468b808b63288c0dc459f8eea048426c859905be3fbc276c64b00ee1f62269c1b51aca2aba16fc34702420e6478e847109a646a416f945903b60a845238a5a89a70f5437386d3148e0a5c142901f0c9207d480444719cf61b4c5b942b580ba0ad441e805d068e3234372812116e60ad45c68dd506da06c497e88ad021e16843e885b111c90b669f281b8856b01742c2810f0b420b6460682b485b30b642d142b580ba0d1c37291a902422dcc646836d0542076c40481b50d6e4bf44588f6d1aca0ad432d829703ee4d745828b9515e50ad602e8809036a22c47b68d651166206c1a386e502422dcc646836d0d6e0ad45ca8b6a856b400415a42d98246464c5b241238bf6168a081c34707460a7413d811d256e048c012405d82060174087818f852a2a3a081c05d0206043c0d88a96818f49ac2918c6c80bb11c414a8103018e11c4065805d036a253c14a808f811e2b0a065c119074605f414e83cd129a2322047d26b155d0176238829508e20f6c2d0810f0206031c16c811901961f3c15583fb069604648ce80bd0bf616142d08c690b4622c47b68f5b025a01740bb8087011a020c0c784d3004a3c54742808f09da26fc88d450997f630147598c0888e3040c23881b503623aa2045c585011511c637c80c70b42043c08182d9069616140d8808b017b0fec08c83a3217215dc0cb80b7017a277c85942d9869604642bc92d9048a1b643818d6729122dcc1b682a10bee) (ReplayFast.packedGroup 6 0x3d6c01c947d07ba04b45578abf063e1c5418c81f319b502de14a803f151e161402e8aad14921d1c1ef811b0aee05f43e38ac10ee60eac0e18245157e02dc6b1834f271e0c9c0da8aaf10d64b9c97684d90f36050c7b68673156e13fc6ca806d0e0a08cc8288aaa8f8f0a5401f8a8f04da161402e8a491dc2168a1efc295007e2a3c55c8585076a0f7c561808f00ba2ab445988bb11ea1fbc912947d15821f1c55f43df8b0a09b4047c08f0b4509b61da858500ba292445888bb0fbe3db47b387ef155e067c1ef92b1063e09b47228aaa8fab14c459e4079a5ee01e23e3c9a719b51ece1ea871522f91cd670190bd21c1141e1e183bf185112ee257850709761cd2151c9fb1535050e0a182a28f33491c33989468823241441384108e8f00fc815473599c2319a387cb4917a62d1a384c53118451b8640c881b0dc2519a381ccbd156d0d8614d83611ac91b9e1e0897e8dc33db47b388ce8dbf39144094649800e3caa283c4c30976315a003c8b11eda4bfc459881b0726515ca3880a901e23db40bd876f078606fc003414d867e05340bb41278306049a259cbbb0a522efa237cf6d1ece10466e692fe85b30c8417841ff87aa40e414686f503ca21ba04ec12b03023aea03cc33f28020f346a88024807f06b401f40498192012201fc03f19b50126730852b191100fe04e8079009200fc2d084cf0bf619bc16c89610fa607fa16cc6df01c239bc01f40e78dce1b6c6f34079809200fc2ce809d00ba16842b884cf0bf60b6403c84090c92039c2088a3f019a379c26e850508de463c5314079813a00fc03c85070966136465f44b3807e027403c84b2882316743ba817f04e6159c26e84db147e10445234507807e37bc259c2ed03690b6602485a1007e133c04e85710a0e0b6406f80e1142a352c28184b324f50b666f782d9100d141e04e803f0092168426785fb0dbe037c0708a150a0e1b843678a47007e379c0668c9300ba0274283846f14c51b7e01f80e79bde307c403407992c21edc03c8bf6809306b404e803f00ba1684024896101ce37ba024ccdb009200fc04e85a100f21b7a373c6db195d1b7e2b7859d1bce395436d87c70c92141c282840b09b6291a324c11102c628aa024c03f00f20122259c4dd087d0e568b08fee86ef2ac45f98b148673103451542d9828e05a493d404985b2336c01f8de7100e027407080df142a012216cc03f1bce02740b1804919b5049e2b7856708ca3652024c6810cfe0ddc2e983650a0e415c2058a46807f06b41ca809d007e06d40d4833900ba01242cd814b21ca1bd416c86491a1a2ba41db9451120a3d9c47a8781024e12cc55a8ae314fe05e498893731b3519261ca809d007e06d40d483390b36052c87286f505b2506c7298b08867302742b8803f036a13642cd814b21ca187437a81a9072a0b642c1805d0dbe1b9c965929f0c920ebc1e9935915d21e742828a4906721be64b189048dcf166c0a590e502fe13642b887730e0a187465f806d013e11a450a85cd12061cb415180248dbf136494685fb292a1b7a1cac1ad0dcd039e1ca835d09b232fc03680e725ba119404b8cfb276d1b9e04e803f036a0e5466d464982964b2c1d79452872b13641e99053197e01b406f864886bb13642cd814b21ca18740bf8773046e118c2e992dd292632fc3ec92cb06c60c3216cc1ad06b907de2958a88807f06a40d6803f0bf615fc0fb85a3072a22cc36f881b02922dac95d868d28361bd416c8cda8d1b24dc59a403f835200fa24cca8d14ee29ec6b18a88807f06b401f835d074612042958b3c86bb2c5c13dc295158500fe0d6803f19b502261498ada807f168404e857f0d1a06b436f814905460cfc01f827b145615541ae80891562120455b408987260a545858bf31ebe2c5404488b286bb01746dd8b1716fa2d0456185a306ba22cc5af808990361b5c7bf80ff21c100fe2b780130022047c2068d9502ee157401f808909311b7e5828af909022bca346c1ad072b0e542bf868d0b4636ec0ec8e768d1b22c445d8f670fde30c401c8b16872b01741ca83bd0e0202eca294649942a4baa2f4c3530ed102760d4809c82bf19dc0c4415589762b3a04ec09d0bd20df404ec15500ba17dc0d68def02be14c4324809d162519260d68def00ba1924589415f84f617dc0aa8def00ba057c079809d263e206c436853115ae0ecc147835ba8fa2afa0afc27b0bee05546f7805d0c920e240a583e7263e207440d885310da00e40af83dd06b636043468b0082bf0c7c193815f160119260d689b7075a1922346c72705b102760a581ad07ae325c38989fd0e8e0eb4863809d0de235545a1464987ae223c7fd8713013a2d0c86345f78a4606d2284cab9052a2c320aac50902aa17a60d68b0c8a1305541bec2951571055613d815506fa4c7c40d88b3035a39da1bec1ad00ba2b7a1bcc1ad162d055613d815501e64c7c40c881b1ece22cc6b783db1909055613d815502920de41f3931f10323d9ca2886f505b10de629181b50f322a820aac523036a0df42c183e7263e042440c881b0d5e3d9c4598321064e51442d18b010dea14bc257815506f23df42fd84051d190f9e02e829515590df602e837d103621b41ca803916090e5602e8af086fb4c7c578433994e60a3c53a42d98676497a13dc1ad03ef521453d41d998623d8c01c418f815a)))) (q (q (ReplayFast.packedGroup 6 0x27e2121c17f13b108b63868a3c800f08e400341d18556268a07dc0fb0551062e05c822c83130aac35840f587aa231a059c5711b6502c63b98786811f40ec47b404986de355a01fc03703a1000e05980030161005e01f8007011e06c400b8a8f0b0a01246548b9d1165012600380491569005e00b85710312023a024c2430b0a062c07a8049002e15bc0038ac1156609b66708401095e168c459881b11ea12aa121c03f000e2a3a0c5c08f002e15bc0c4c03f000e06240c585cb0369062e1368a8e8313001c00b808f27ca167a07ac00701ea14d455f40f5802e023c9f280490ade001c29481b501c626c407a85a3096e2ada07ac8b30c362b02063d31903150126003808f036229ca003c08f0362031c2c284a7000e01241c985fb0b460b2445988f5173a1e045994049802e15c400380c7094e090c2c2808f0362168426785fb0b4622c44598f67103651c46748b29243e1a342e587bb0091001e07a8007002e100406384a70486161404781b100ba0cd46ee85a31166206c6c49457014a03fc1ca8cfb1a6d03d606384a70726005c003808f01ea0f9c2778cbd0a5606d497680ff02c63dfc40c8f6d1ece378c64892471e92033c37a867303124d0457c44ef894e023c1cf8007002e10045a082911ebe2b6c459881b28ae51c407f80a51a6e0e543c1935681eb031c00b856f0486023c59e8cbd05223d7c5ae8ad71162172c3dd88351eda03d40da44a789de023c0d884a689df023c0d884ef1516090c00b808f036215c42e587bb0a5e168455d84cf009301240da452f811e005c2b887bb249e196c617808f000e06c41488a75069a3dc2277c4ef011e031c0d88b8489df023c182c1b11519090e0638243002e001c2c28335060912ae4a98562860b005c04793e50956038c0da80070f7e031c12181b1167e34147af8b33116222cc2008f6d103636246b29457014a2c0c07f83050dda4ff41ca44ab8486031c00b8007011e4f942da8585066b2044151c4af19c217ea121c08f002e06c49f284a71515001e00b800704860a8c063808f164616142d98b19066a2c9c1f38edf16490f9e2b785cb1c0d0cd665e8b1a8487005c063808f000e4f9459285851dbd03d66b28b00800f090c00380f50a6a2d6a07ac08f069a395c06382a30a6a2d7407a85850c922d72003c017011e4f9419a80c70546161479f85a311623d9c01f8b5f0fc2001a1bbca770efe2a22151c08f036229f412182a286b7397c03f42a3811e06c453e808f054614d40d88a88866b038c29481b48487031c2c282428547023c00b81b127ca2a2a063c017007e0cd4063835b06ee15fc0da8aa71a460a8a1bbcaa7054624444084335802e031c04781b1007e0d6c19a85c50aaa15f45ba84ef0b462a6c45992eb1036373a19ac35b011e005c9f280c7007e2a944b68393155216cc54d852b036a0cd437c92ec86b700fc2d8808e866b160c6818f4915222a540a88334818f031c047803f06b606d40718d1286b714a454c40c7807e2a64063896d04862a9a063c08f007e005c54c93e517ad005e00b808f07b62da400b80c704db1c0c56140c786ee005e04781b100ba00fc047826d002e2a7c54185850b662cac5b68b4b141e2d1c573839f0aea1eec2e581b51ab64d2c57d4017811e06c41368a0f011e09b401f8a9f150616141a885b31656005c0da83e701c62c745a584c306b5005e2c285b31656005c3e283510a522c7431487690e321c44063426d811e06c4136805d095635c438489548957023c52f805d04da12ac297858515fa2e149c5931f0dc22cfa297ce8b15dd12ae02e803f04da2a9c538938b152511ee4718b3c84db023c0d8826d08f626a498f881b11663d7c3ea447b80ba35c21f3c7c5073e005c9a687930cb618a4512426d84da023c0d8808f00ba00fc1f3835108f6148c0da80e30b0a1f1425585a3095e14bc0468fc90c6a3f3c38d8ccd285114be04787c5073e4d4a255c8b111663d9c40d931f151a487c540447b8b0a1f141cf8a770b662b8c00b934d0f26196c3148a250bed0f9e527881b11663d7c54e426d811e06c41f3805d0a5e14c41368c3c87cf023c0d8803f011e01742978523169a16ec0da881901c63d9c593921f16350d6e2d18833000d09b65c5931f103622cc7af8c74849b2fa42ee8be0811f023c1368ab0811f023c1368747049a0f9c1ad858502362c4c29581b519ee0fcc32b84c1102211ec4068b14849b023c1368a66811f09b4558826d011e00fc1ad84ab15d2093445744ab895609b458a44ff8afe16145e6424582e20912255c03f04da1d1c27f84ab152d11ee260847b195113fe4ca8cda87cf09b401f8a9687bf1444678435b84da023c584426d89fe09b41ef8585052a0f9c65483b511761fbc1ad426d852a0f7c02e826d0de6023c55a879b076a161465488b111763db43f78f5b033e00e4958812d019e2abc18f933919b51e6e02e8aac84db13fc1ef858519520f7c14a874719b626541368ac289ff0a540478ab487bf0a541bbc03f151d0d3e72288f2838f1e6457b41c5875607120e1c523153d02de2948b06811f023c1bb808f0e8e070c05b81c70b92299a0e1c08f06ee06d404787470a462c340e183a28467149c58640b7811e2c5c01f84bc811f02dc14a803f151e161404740b7852a02dc561803f151e0ed402e8aad149222c445d8f6d0fde) (q (ReplayFast.packedGroup 6 0x74c7c9810f1a2223940e68eb4838b07141a581c9219a28ac0b18d2c838b1f4c72a80cd1d02234a08ec17f1d6a043e1d081d3195a262468840f38742074c6568a211a21039e1d08331023a0b5414e9155256e331205dd41f152d019600b810f01ce019407980790176077c0e2838b0d1615fc699864b1af2168c45988f523821ad42ce806514ee1ac4656937d2766075c187829709c628ac51f818b108d077e0798338838b071434540f3802e03cc03281a9152503ce03c822b0d1603cc0738065038a02ec577838b27d21dc20e2c0e70afe0194087838b0995043e079806515dd03ce00b807901e6269c03286b081e7039c03c801701e6019400b883b049606d42bf8ae315da29dc65488bb0fde411c56e833b0da903ce03281a9152601e412581b50afe01945718ca911623db47f1824b036a15fc0328d6515ca2b8c2a48adc81cf0a8c0328ade80f301e40328ba280f3019407982a3152e0a8c1334065838a077c0878079111e0194155801701f20e14345857f0b420814291890f0a5e039c3978d330b46192c45984ef10360ec4a3d895d12862bda297ce71281614ba102c10f111e005c345857f1bba168c45d87ef169d01e60328385002e1a2c2bf810f0b4201e4291890f09fe1cbc69982930b46192c56688b309de1b142b7881b11ea1d5c2b193b30e2a052419f831912a613d4102858089ff0a4c56840798556043c00b80f91bc9019608784ff111e01e45408a7900ca3d7a27fc07909770a4c53a41df8546005c0e28079021e0aac07c86ed0df2077c38480170d1615fc2d0870b0ade12ec69984ff0b451c2e00b868b0afe1bca384c0171d521a2a37cc2a300f229ea376c2a30556043c00b8b1501f30f5c3db91e7075220ec5fb870b01f11b160c58097279113fe459864b1036158c4ae855d1229099e564880b1615071619c80798352005c03c84ff004e35fc0da857f038a1b042fd85a311761fbc01c826718d2033c4878af713722b320e2c079004e06d42bf810f038a1be2360c90f153501e612581b50d8a005c29186c11fa6045c54f84ff0a4615fc08786ed135e1c5459b90511b0e2b4406780788d8b005c08781b50d821b142bf86f989fe2a9c6ee82930df22b62376c5230afe0e1416c8afa8d83005c2bf84ff0d821c2429186ec8e1317ec6f2857f154e1be62d188bb0fde00e46348acb16051b062bf84ff070a043c3db899505262a4416c86c1158d1bb64878b2a89ff06a412582a309fe1bb408781c5002e35fc379cb15121e2c22376c24b05463ab2362cdd7002d0b2e23187ac821f005c08786ed0e061be42ce86c50cce0ea442c8ec10d9e186c59e82931ebe2b5c45d8d79148e1fbc16586e08ddb1c0c36286ed002e043c1d48ec110b21b3c345857f070a186c55282d916020a4c56b8a47273d1bb630d86ed002e092c0da857f070a186c5528b3105b20a4c6548b0115ae22c47f186f28e07186c8b186568df3092c0da857f0c36192445888bb1fc61fbc376829300722b5c00b8b010de72cf42a48b308ddb0a8c58946db948e239236ac9d30d19186e1258e0688f735fc00b4339854640aa125c027002d043e00b861b004e06d42958523021e092c6bf8b46821f043c00b861b004e06d4295824b8afe243c598410f8d8a092c30d8017004e06d4291852b07222a245a3847b08e2167417688b309de206c47a83b128f606343c08f9b021e03fc052864b0d6a05240a1833925f10bb62bf82ec88f7148c2958b470afe309429486d50b45092e12581a90d8a1b6c30d8017004e06d42958b3115122b5c1d984ef08f51b8601c8b008db71b1430d8017004e06d4291852b0afe2a2456b8b47076613bc176c5a312220bb2125c017004e06d4291852b0db62d1c6bf824a8db71b1430d8017004e06d436d8017004e06d4125c52b154a2cc456b824b16791b6e291852b154a2a2456b8b4704ce14a436ac4af0e9d1b1615184d3802e009c269461b802e38ac5ad42a3802e186c1f7801707364eac15180170d63009c0da83778a562bb2151c1ad0362186c151839f0f764d5a151c2a3002e0e6c34593ab0c9222cc47a80170736186c9d582ab0d623ebc1bb46b1802e1a2c1cd93ab0a562d6a324c57f0a5627542d142a38546192400b42a38c36005c1cd93ab0d16009c7db834d05461a369cf81f314d90a8e295941905da2a245808b5b05463ac232bc68b002d03e62ce80f88c3706b430d41018772040230dc0170c36009c0da852b07364eac56b461b802e009c0da861b0c93009c0da8c3708e1186e405852b186e2cf230ac615063117de19f8a190ed1140e0bb8d1f0a0517762b993fe8b8b19fc36d89710ec90d860bd83608b77125481942fb85360eec17d45b58e261da2145c6610cb61eb20f6c28b06da08b41b1871303da341c53786d50f2116ce1b2946e8b6325f44158daa8a8b1514252459f91e60ae22c0c143029a406229acca9177914c61a591468a5f22cc45d84ef10361fbc98f803918a5141e7d7890489df0e3c4598d9d117502f605e886c8983143409e44b78982514a1b5c5831d950ab6198836a84cf1db41da858502f60e1463485a304ce22cc45d87e711ea1fbc8e082ad256112ae1c585851dc21b146994127824e365216ac33105a9129e19e87b287cf0e1469041038232040a1cac5c319e50cd61da8506855314342c041818302) (ReplayFast.packedGroup 6 0xe7c1e38065066e06049c081ad0496030433381f318961aa49cf8cc311de5002060c9d506d62a92045c08b0182046c32b81d90313120457c411b89a6030404580c5071e160c00080170cae1c242b886d7271a046c12180fb0a0a03fc7bf85fb1fb1046e579926b152d03160018a7a8117030400b83a901160cfc08d80c50cae148c2408b368237005c19f83a9018a1c22045c6570a56005c06084d3011606242b883b7000208ac1d483cd00ca16843e889d50f223f7443086cf139e2622062c5710dae41243e6865d1432454c0e240c18cae14ac062852b0afe03040a6838f0002005c12582a9048603ec0ef85710dae141407f8f7f02363f62062c1990496005c0ef938d0189030632b82a30afe148c29480c1040a019400b833f0552052408d85a3116222cc7f1881b28f603fc0bb81c30312023463c42a980ca2aa2151c0650332005c32b852316960624062424b80ca2d72102c00300ca005c32b83a90a56148c2948b9f17362e3c19f86d72092198c32e8a1922a618ba0e8c06516bd07360018a8a83930e8c1db8d6309de2d6a0e2c7670c5626220e1c6570afe005c0008065166a15245a0414d800605320cdc003205505360328a8c828718d44c0413b89022b9208dc0651b7500f647a8df6800f1bf400988da8007000c0be8001002e195c0d481b1000e00f409d83b702362a4c8a28925152a1c0446294528237195c01e926b000205f400b81a90362001c09d811b082223d40a19145124a07220a1c4ab15dd04ee56f8a97124a49ac579403d8002005c0d880070cae06a40be806515e22aa48a289250079046e00b81b1000e06a4032899d15e22a4c65e8ae4800f05340d48657000e07640cd811b152a06a432b8007027605340cd847b0236076420888f50391046e00b83a70bba02d408d8573000208ac0a1419b8cae070c32b81d9002e00042918155a7462bea003c14d002e06a432b8ea9000e2a5a0a6c13b0cae15fc0008017035208ac1d3806516be2aa41c88523169615cc0d8811b0bba2c5c05a82d9160a050e1e681430dfa4ae40a6413b8002005c0d4865703621cac062813b002e195c00081a90e5603140aa84811539055600b80010e56195c0d480c50afe17ec0e685a2827706c40d484bc818b15fc0008065162e2aa409d838505b231a45658b048007000c0d886570afe1c0c23d852b16262cc45208b5a8007000c0d880650b42195c045900f06ed0306032852b16b9000e0d88657000602dc1d581a908f6177405280650b421f442959239154a2cf4598864b10d1000e0018656816f019430d8b5c80070aac03285230005000600081ad0182066c05b81550189066e05b8ac8818b0fc456740c1816e019456d40b7818a02dc06082930782005c384868b161629ec295867d0dce218458384af15d2338408e418980ca16841f5411d802e2c54589938d0e1104560328b1681830a4c06040c5835a0002060c06506f2000205bc1a90001010e0e1868a800f49ac1d385dd016a046c5798143134a053421f80b680072b9c5a38b4b1ac62c32000c00100ca2aa4a358a9108ee340c54d890b111a000c549805d03a2148c54f8dd11a9e2a9c53882ed0a5234542008a988007195c032946b00022a445548d03120a23d423b8a9b0a462a7c0018aa7072220cc25784c305722a62001c00100ca2a445548523153e11dc54d8017271a11c2000c00103120efc15582a903a201741d08585000e139c090800324d611dc6818679121645b4416888d025a04d40988de3022a033c02180c11a9e062c419852b0986031408e834302ee10fc49782eb1649047602e83a100ca16843e78ddb05262c4a062ca7916ee2a22060c05d07422bdc5bb864880871adc6e88af68007001c09081d10b0a01940218b5f000614ac2948b5d1b8a2c9a001c065166a23741cb838b0005010e02e80650d6e374401ecb0502763ac2003c05d04720aac15481d10312161401e926b08ee340c33c8905121645b4416812d026a378c29180d1165624fc57d8007169212ac1c18b0d03622a0a01ec1df03a1001e02e80650b42290c76089690da234e40218f2e80070c1408e400180020194062400183363da457286570336001c23580c10bbe148c1c88f690ede0efc2c2817b1a0619e45db8833120a241c4858f6722da1d0426185110a1e23d461a813502620f7c328864d0d36218c7cd80d108c2212c35c83830ffa20143f1887b110a000c1fb860d04de1f9c00082b1055e00f2060c5851a06242c33c916d120a206c7b4876f02f620cc257850f10c6116400b85750cce127405280c112ba2a020cdc06510162d02003c585038a001c5b1890f1599001e2c281c504ce092c0da8065000e0814151819b126a340c8b6890507be04d40d880d1070629fa151c1c50b0a11dc133c065166a243c5784205852604720e2c24b036a161403281c515b62b3465481cd88de22c20e2c61b049606d40e281cd052604749f2820508ee148c5954205a7ca077e0328523169507360328b5d08ee2cc20e2c06516be11dc599411d80ca12c2087c0dd0a4101e61d389a51f4101963ba807900ca01741ea90d501ce0a8c013822b07421684087811d02fe167475a81c483932c0c6fb8af6823b0a8c032807900ba1dd41ea90d50b4227d40dc410f80f2019402e83d504560e8408e806500f2017411583a107aa))) (q (ReplayFast.packedGroup 6 0x3ed4506875d0eb6087205ac4d101d6289c032c00115aa2cbc55188f11675012e01381b500421eac51692750b9215e43e68241036610741fe80650eb600dc075872b0096133c52940658f5628b420e841f0af21f34506822d09c60dd44d28a350df900de36487831ad20a5a010c1b3000201940d48aa3006e2d642c8802116ae2bac5aa86bd16220c9c1c281c3165e194c3a086970ce6343c9cf8afe806f00840008b5715d62d5435e8027036a349c57f895116210086000801700ca1cac0d48aeb16aa2a8c1c28327004200045ac8b3b0b1e36fa010c00116762bac5aa8327165e009c0da817d0b32133c25a8021199e26f486286630cba2d143d686bf20723bc4523824509be02d40584021800205f41d38021053206a45518aeb16aa252c2bc822b004e06d435a85990b1e0ed4193838513d615ec435886d1eda21440cf82bd0576033c06b80d301e200dc00790cb027a089c1b981fe80cb00045888aeb16aa0c9c1c281a915462b5400083b300c9009e0d8800103662c440c480010302009c06280c1019606cc5888aff071604545ac813b0d6a1f7208ac001030206cc01381a915462c441da80c101962bfc09b858b018a04647e98b2f02460684067834b221a05f41ea88011fe1031606281b3023503160c080270182032c0d9877b03520472060c1a9030206cc060811b004e040c08a40c1830206cc0138017020600040d9877b0352030455e8387018903060c081b3016e03020c0c1b30301069e3b68cc68303000457581b1034e005c0c0800115fe0e440d481c51545069e0d380170392000419f81890002009c1e6817d074e08ac6bf8fd312662d140b78525164235f46f48a208393005c0c08001004e06a45978aa31bee162c4798fe3031200042a48b3a838b162c16c41a78002005c0c08b550d7a069c0e1c0010ef61f4c5aa83270d7a0a5455e8d751afe48ca0d3c0010ef61f4c59786531676133c25a93d4830300045ab8181002e069c0d480011546326457f41a7802e066c0138181002e1cac00083b7165e2cec5658894830300040c08b57004e00044ca8b58830306040008b551ac62c420c0c1a900022d5c5888b590302066e0008189852a2af20c0c00116220e14551858b03020b6457f4181804e08ac0be83ab00420f5415281810bba291436d418182fa0eac01082a50bb232b44e98296829b1f0c1fe413ba53a3e6a091c03d104d0476000811b25b22a8c57f926b16b1046e0008b56822b005c000838b018b2a8c5aa8aff0b160c9417840c180022d5c4e48b44816f00042938b54811748945a2407d885a01f2032cccb1675009e01381b300bb000456a4027852606c400081b31621005e0008b1080071c6c8be4001816e030400b865700ba0e8400080030116141c61840038b42019400b805d00020fbc05b877b0f9e031406081a7004e195c1d080031512376c2918a82816f031408a80c1002e0174000822b0cae022c618890510363472045c0c1018a005c02e80010456009c04583d3016e062208ac0c50182005c02e80010456009c04583d3016e195c1f7800300ca16845458a7912d21c047328a7e818b030400b805d00020fbc03285a1022a1dec3e780c5002e0174000822b004e022c1e980b70cae0fbc1d0806515e630c429582c31626376c58641158182005c02e80010456009c04583d3016e195c1f780650b422c545798969077a1c0425b8b08818b005c02e800107de0312060c0c10b42019400b805d00020fbc3bd87cf002e0174013865700ca148c2958b4b1cb22d72060c06516be005c06086d900ca017400083ef0b4225a41a5814d0cae15fc74f8b34818301945af80c1029a0e2400b865700ba000411583ef00ca16844b486491166206c076c7850319030600b805d00020fbc08a40b78742350c6b681490662405407692a28117005c02e800107de066a021c7730302039a00bc11b023a03040218001002e195c013839b0afe022c0d680b71f5e4cc425988b3038614d208ec11b0182195c0218aef27ca0dda08dc08b008604ec56f40c180862b9c2918656816f010c0018a768117010c0328af0808702dc04580c10236048c32b8529002e000408e81ad038a4cc454c81c3008507161318aa6823b195c2bf811d038a0edc4dd84ef0ea5071638481c3160d047639b81c50239048e04580c10236072432b857f002e00040919331035a1b02091c08b0182046c0e486570afe1bcc1db84ef0245072600b81c9035a000459989c3154d072658a81c589022cfa0e1c56f0cae15fc136411b8386046c06086570a5215fc045800300ca2bf4593856f04d9070e04581d08237022c32b857f04ce0742060c6570a52005c04580c1029a046c0e68391038606b400083c70456000c53e8a71181e4004257859e8387000c53d84811501046e32b852300062a0a060c08b039a195c2bf8003121e29fa05bc0c10116000400b811b016e195c2958b5b2662195c0d684708237000c0fb86568183195c29580c10e06022c32b824b02362d6c0e482ec823719240e4824a8183019400184990cad022e045839f00020f1c9bf811b0cae14ac0458001002e009c032824b038603043338fd1035a02944ae88191ece11bc12640c18116195c29580170002092c11583c7035a03020e1c65700062dfc93581ad16cd046e32b852b0116000400b822b004e) (q (ReplayFast.packedGroup 6 0x732255c0170ef6040c2de44a780da44f224bce6d1d5637da246c1cb07ce3e4401c448186c60a2223dc81908ef3db4238d051038911be032846d802e05cc00082ed08c316340e2441181420e0210fc3d5043d0fde0d680e11cde223c69340fb875208ac8e680fb1d8202c45ee43f1846249fc05182831f663ed44da43eb97de417a1efc6991df10f3e0f9942d06ca0d9c645802322ee05a43198caa869f0d3c68c43c1836a1bd49b4404f809e37221d9c6091a99013e4c7804f29190eae723868f1c910ace209942f05650e9e0e9825914364c1c84a43a3917a271408d437b802e07dc1bd81c9021207421bdc06502e61abc0e443798cc233521bbc04522050dce1978c94860b37dc47d888b0ca612d4901845b11fa1fb40bc8f5d09d24972133c397060a099a055c29301550dae33c924b22da477c460890484cf16443b78653072e3364133433d9dda0cf4780869b1df10cf6776833d0d2a3bda19ec6911dd90b761d082a10d9a0b7219cc6650806430a18ad2891c9d0c3e1e88c16861b0d8c8c543058b22501217ad213082a21cc186422f87c221b210dc59506de08ac117821b22650bc621191dd0c32239a0c9c7c303250bb61db917485d70cfc1fe87cd0b8e1c6430a85f685b315b423642c3a2f6201c7f38071225e379a15fc3490ed103363de80cc830b0614453426782f2194c13342bd898e05f215cc1af151d0ac61978a16855f1d0c7a342a58236229c15242a985aa4552152c1b103910a8e2df92ac851f3ffc7864041808232c41bd836900ee192c6ff41fb82f6164492241038236194c10c406b85260172032c1c3002e0194192822c80cb01ac14e81fb0fca040c03241fb802e0a7418f81c9184206e41e78bb5231207ec02e828f039a0e840e98ceb224e455435a8a1101fe42dc08d426d920a242c678881b11ea20b488486dc84cf0e5c6b588bf22a223cc0188f6d037e067415f819e84c7216c53186990d423cea126c58f0339092e954882311fe35aa122c74b0489008e1e88a472479003626c856d0ee6164c518800d05ea159c31f80230f5a295430c8faa8003000443a4245800214f2120c001129508b60008afe844f0004262421980022cba102c0010a6d07fe000853a83ef00045a241df80022a8a0eac00118b507460008aea839b000455e41c980022a1a0e2c0011675070e0008b5482e700045ac416780022c820a1c3c30b220f8448288271922067437a85e680070cec1e681f303864e7c0d48365062a42ec00181431b5e3704536815111dd000e0e184cd273e07140b98dc1082e06a41b281f3079a183c31b93c70eaa26e43a8833d0006054c25383a7073608ac7c981b5037252640e4852502cd072654f93a3169507160e1939f03520d940f9833b125905ce9cf81c303aa096c0f990fd0bd6021c10c416782ce4e8c0b941c3800e070c1b289b9279a255a0e1d39f137207cc115809713ee4e4c84e937b17ba075487e85eb043106a611593c51f41068640a8520821f1c9c08741978b1e16c20c4c723234d06062f590fc82fb15b43e185ac829b1ddc3bc82968277252459441198f7a046408e41238ada053208ec3d5226504664c69254822f074c1d08f9319f24552057c00116222bfc1908aea800f001c3f2829f13e9024e1c5876d11d64af42ff85bd10d621b4326865310364aa408282b10ff6024c05787ff05261f5a08acbf90339043637d88a8817b0ed41c488eb0af602f443540cb8802125c3c18500818b1e8c03487ac816b02d4062404b8366012a062ccd31df61d0c7a140b58d6a1cec66987491df901e624691c88097001c000804a80cb00045888065157901ae0008aeb16220c9c5aa4065851e2b52025c189002d00de0748064800f06c400340218b32200a003c001004206a4003803700da012c03581b316b22a8c9d180b480d708ac1d38027036a05f41ea8ffb204e425c804867f050201e428582710cd215dc363404b8042001c01b80cf035206cc4ca872b00022c445ac8b2f16762f9444a4037800e06a40744007800e012c01b8027036a008437f80b4800f012c0d98027036a00841d385990e2601ac0038163028a26940cb854d018a33047fd40c580022b541498b1080d706cc0d48037004e06d4010806b0e2616644cd814f0a4213549d48bc900022bac56a8b1116ae2a8c57f8b4516761db40bd832105361b0c2c79051104e20bc4288bf5057a36c4597406b8e2616640a8827100e6001a025c0370042009c0da804b00d61c6c05a406b809600dc01381b500d6054405a406b804e06d420f804b006e0e9c93a8a6f00d6065c4e580b5800206a40d98027036a2bac5888b5716b22a8c57f8385223a022c87691c08097012c01b8027036a00841d3817d0eea0f542cc87131ff6107c003867f02a2058c0a28fd314ba19a403c404b835200dc02581b3016903060008ad516b22a8c41b8b3a816b00043e780eb15aa2a8c4f48b3a81170004575808b16ad019607584cf00c901ae08b810d11b5012e01b8027036a00841d385990e26107c025800702d6058c0a289a5032e153c76188db03aa34ba003c52124ea29bc270800680971c4c6dc899f0de2355201bc1a90366009c0da80210f5628b412085c924ea012c4e080b5045600dc89790e7120201ac42f40378af21f34210807300ce0ff40608901006e284a060c57907fa) (ReplayFast.packedGroup 6 0x22c0e1806503be356c11680a7001e03461cf934a801f003c053c0650371003e03281df01160724053822d001e017407881d101aa040c06840d580ca029c116800f00ba03540ef40f1801e0174053822d00ca077c045829d065a4adc1cc82cd05aa0aa49698cb101e23e2c32c40f18b9e05ca06ad25702e503460e181df0f76046c7cc88f3066e3db407a400f80ca077c04581c30392003c0e880d10f76046c7cc847711e5034603281df02e63da40e2400f814e08b414e832d073201940ef81c9001e1eec08d8c8f104e11c2007c1c900ca077c053822d01f2022c12081730f9219e407e91df22da206c06a80d1001e1adc0fb400f865a0f1414e812d06260c5c30f8f7f01fe041c0788d3b001e446486584c081f30cb41cc83970726046c0e687bb02e603f440d8c26814f01940ef808b0386072417380a701f6046c1cf87bb02e600042c8926b1a0619e467881b5120a241c8b6834d1036215c08581d1101207dc07c8393184e073207cc12d1a06241c3f4890510360d340bc8f7f031a03fc052936501f2059c0e686251e0a0ba43a6410b87760e3c14d832305ee07ea07dc1c90116029c0e181790eda0e5c07d81d10d7a3e6447988f911fa3cc442987ed0442088c91d8ce7039a072c052910e81f701940ef80a708f607240538ce7014a12c407cc3410745037e95480ff19ce02941cb88a71f3634640e686b50c9634aa054c26d241d029e0e4808b00ca077c07c811b00ba070c1a680a7117e42dc32a86bd039a06540e840a781f2046c1cb876d00ba0eec0e1817901be029c0e8829b06461af47cc88f311f223f43fd88530fda0aec67381cb014a08fc4f781cc814f0d3408d805d0776070c15583ef039a229c32a88f322a23db405380a901f60674081c58f038903ee07f8241025a04bc0999365001e059c4078533021503e602e83c705ce070c3dd8173000249ac9f58c91036a0744482890b10120d0c1f7881b105a07dc0e692ff072604b4070cf7f01fe4d940a540df8ef61db40e1839b073207340e882a505360c8c35e88f911fe219c429835e80cb08a40e680e101be03e4032935b0daa0fda032c0e101be07240d680170712022c03281c302e6118417686f50dee06d40ae8d1b01f503e602e81ad01f103ee08180e1835a005c0cd81ad002e022c0e1822d0392411c436881b01c20ec406f806501f604340d18141028e06d40a481f70386509c046814b8a66059a0a4c80912ca136408d94150e46109c97584aa828f14b46988166828341ec00b410d874206b400b808b038608b40e4904710d6215407083d70eea0ec406f806502fe37bc40381b5025a051c0b181410df60be414c838105b6077484a40fb835a005c04581c3045a0724823886b10aa038406f81d101f637bc403810d036903ee00b81c3045a0ec40e88bd3023625bc0fb904710da206c0d180fb036a14b40b38f5d01fe34c207dc57102fe259426c8c9b00da027c50a850281c307240d680170712022c23740df867607240d680170712022c032846d068e16743ba81ad002e0cec11683b1011601940cc817f038607240e8829b12de2f4c0ba81f7023615c4823886b10da215440d885101be14340a58def09b225941ae871d0e46071465f84cf02e2159c48c85050dea0864383842d04e6274435a82f91eba12d41f3816513e5037e00b819b03a208b400b81c307622f4c823886b10aa06d49b5812d100e1bec43781e5023625bc0fb83d701be3eec03540df8ae2174400b806b0b3a05fc06f80e10486274c07d82a7148d040e0a4817308c207440e481ad002e0e24045806503860dec6b183c105d902be3d19437148d022e0ac81ad02a60d3c0ac81c9002e0e240458173020602bc2308dbf0389040e1d080f900ba040c08d81d31a2220fc4f7410382fe0f4c1d0822b1d6a0d2c3b986d921aa433451f822b0742074c4e98c2b1a2103e6149801681e70e248e08d190d6a192c6968ceb01fe466c39e408b845a005c1d8838901f2046c07984ab0bfe16f41ee92bd0d6a192c43680a5103623d495480ff279614c404540f38236005c18f80af052622f402e80a501e6040c8a840f9886603e20a9c351002e05641a7833f00d626e40f98c4b02a50d460d68158869f07340ac8229835a08a217dcc31036908a614a801682b3056410c81df05f606e40ef822902e60f0c0ac8219039201741e38ee504ce046a114c1590432077c11482fb83c20712114c1590432077c0e4805d04520d443df899305bb071462a81cc8453005c114889105ba08b40e282950b1e15240e642dd802e08a4436882707120ed46b281b5136e046c0e28d6b0072163c18282b48453206c47a8ce91bee073441d811a82b3056411487bf037103ce07981d305b908a60dc815901c606d41e5835103be072411489a71326046c0e693ab1b2e19541b381d1068a07dc53585c5045a3afc14286f503ca0bea1a2d31f1f62249a114c15900ba0a4461b81cc82b3077c0e4824102e606e40ac805d06d6046c7ca84b082b306e40b981df03920f1c1a78eaf068a046c0e68397114e08a4479815904590d3e0dc835102e6077c0e484b32702046c1a793310caa0732259c1b902e608b40e481d1071e0f1c1a881df0966264c9a881cd038a0e7c33b8bab023512ce0e8838f078e1f140ac811b11e64cc415281cc86d72edc1b544b18522))))) (q (q (q (ReplayFast.packedGroup 6 0x28cc549415f90de0c8c589414995e62c041938adc825714140bb87830d9604b40af817303362c4c58a8af326322c5a07bc001028217f402890a5005639ac0a380210116106c039802509ba49bc2b3408b8c4201cc24a848309222f4400081670049008601585fd00a2081c8738203028e05242218621039e01cc0ca808b000242940a085ad02c205dc0c691bf0256027407b8463227a0084341418d8c42073c0bb8443214a05042d6827f00e6285427a818d227a00841f84161805617f402882071cd6439c0a381f3029209e413f808b03c600040a090a5088616b40db81af032a01cc0f283f3025a44f428b89df031a159c0c5825d07e2116480e87bd02c2068c495819b1529068e5848b0b162a2fb453d419b876a24ac5818a7917a62c020b0caef15ca29dc5f68ae2811700ac2fe80511cd618840e7820321ce0654103814703e6052413f82791a2e0b4c0bb8cd704fe09e42218073000242942d68161227a277c1f890330116106a0b0c1af00e6030c0c6801f0a2e05820cac1b30001063673590a50282124c619856682e700045778af1028629da0afca97154a29c45498aa70dde2f4a0a4c44304c5051e8738443040e057c14082630c4244940a391bf0922057c13b827d0056014473582030bfa18840e7815902e615540a4818d03c609440fe418d853e0b4c92841738922120c015856709be288466682d302ed059e2158141130d057e0a391bf040600ac0288e6b0c4217f4761815f02ca059c24181730e0a03a42cd8d1b0ace25040f141738c4244920b3c5fd21ce051c8df815f02ca110c31091251d861884039919119de452c24e852108c6354a0b2c56b0001057e761862100e6406a0acc5170a3a1f620a3c14709ea054c0158051022205267358073004a027c00081410acd051e1018621039e05dc01580511cd618840a98073034605240a341538ad200020a5c251060d051e28291c5028d052626c9124828f402427941418c4201cc500412f96162c5c58f8a968237057c2a04115842a2a92086c1a508ae02ba085c4bf015d041e08383df17f9041e35086971ddd01ae2b68000802f3ae48928282800f0fd40574001801e005c0358001052a001c0e64103804e06d2068c56f072e206c47a8563031a34642ae8cd0815f03ec05780d081fb135c27e40d181a2075207dc1b7001d03e626c8f8681e30a54435886d1eda03e2057cfc1015e08e47be40b7845e23aa057c0b7164e059c0d983d502ce02bc2a18ab2815f29f407880fb10da2c94559822b015e2b847c981d3014a27c47b240af82ce00e405740fb94fa2c9407888f520521ad468c864b125e2acc54c8b1b01f23db443585b912ce0c7c6a28ae081f3163c1da81151b0d037e1978358816f02dc07d8a7d01f203f4081881910d623cc14a88eb164a2acc18f8ce7255240a405282b701bd040e7e08f6d1ece24ea07ecfc10b220edc0b380fd10d63db47b38d87033a324492380cf025a1bd4339934115ea0c445918dc31ef903f67e08167052a23ac55983a91b86199c9d1822b04b2074c61c40b7816e29f407dc1b302cd02de05b8b25052a03ec57a8ab300063f0207dc3b7052a2c64559865322a216f4052831f0642037e45e8ae0816f059c06f80b701f32a64078c1af02cd02de59180b715ea3f049d180f0816f2c8c0b38311016d03c62c883b7079a173c0f980f901e221ac7b68f6726ba0674648837523a903e6193829517e103d607a8f450e7e3d5207ac7450e763d1a078d2b1271e0e1c5f840e78b220f0c7b68f6725fe1e74a3f812d0dea37840da40e1879a00d486a80e681bf06cc53e87c30e6e1dec7be89ad01be20647b393051635037e7ae8c5d164a2b843ac8b2281ab356499e8d9081a306dc58340c78a9a525a060c593073902de0d98a7c815f2bd454c877b1f824e8c0f9939f1372000c5938681063a0ceca168cab14da288404181d7212e096a054cdfd04ca13cca4640a7882e340420a408b880e02ba032caf3161a2c5453d8d6115bd01761ea922c806f21cc2fc8a0509e6118c20b400f8362000612081c90116070c03281df016e08b406082ab006e0e5c0078173000202a2007c0a70796029c0608399001e304a01bc0c1016e0174053800f00ca022c0e4811b006e1664123821905ba07240458065001e029c05b80c10cea00de08d88ad03ee077c11683bb038605cc00085910f3a2414485881b105a4bfc0638393039a213c1f78036818f04b41a180e0818302dc116805d014e01940ef808b038607240e8838f12de07dc06380c10235031e0e4808b00ca003c053805d016e070c0ef822d03a2031c98c867502e5031e0e681c3045a07444b781f709b20e3c0ef80c702364c640b983cb0b321ec40e881c302361af44b781f7064647fc64180ff0e6a0862063c1d1045a077c0e180c18ae2172c0b9800101820f1c8fe40b780ba1434053800f00ca077c04581c3039209047ce817301aa074406380d102350176053800f00ca077c04581c3036a01740b980df03a2277408d839f03be05cc9a580b681bf05cc6b980b7a4d608b202ec1b5001e01940ef808b039201740e880d5045a02dc6b281f7104e22b440d88f501be046a06ac0a7001e35ca02ec1b5014e003c03281df0116070c0e48d5b045a035408d8f9911e63db419b83cb038a414402e934b06ce48f434083ce81ab) (q (ReplayFast.packedGroup 6 0x66c0f580611c820b9c07790a11c8d01fe03f8631031a09f4016807f042617c42f685d51c42392c01d808109d620e443f824307fd09f60168633015d06e60168633015e00b403f917b042617c42f585ed0baa3834707827d1c2100b603f85ef0bd618c40c68f1f0c6217bc2f8821300fe06348bd8e2f1d6e00b4659883921ba04e473a418d87d216ac3e987d1146e06340dc428b8b56000213ec03b0551090e319848880ff17c413e82130bde090c03f82090bd617b431985d5054a0a2c1538e33055332cc275883910fe0ffc140c28100010a9e05782a59e2238a47668cb3106220e434490dd08a63c4c88f81391ce50a7e38291dc85232c4c1498ad6851702bc71b428188d609f431982811b8216fc21381b313ed0a062f8846b099a001c2f785eb0bda16fca418427131e4c0c1ad8ab884fb18cc0ea810b165218cc13e84af0bde17ac24d81d5014a00040d98a810d3e454213ec63303aa17b413e80010c762cfa13ec0010c66075408584af161609f4599856d0f2a09fe14a8ab484fb17bc2f585ed0b7e126c59f8ec1146e519421341678dca059a13cc05700f909de63d8e1d0b7e09061208019084d09ce3dc8f9c84db16ac086425d8f864d0a128d09923ba1ed2123c4110acd090e03f9475007638a2120c5c1081611a211fc389070e29ca11ac2351e2a07447174235825602bc71c42318a96153490c422fa0ea23aa116c7f5117908a660f89e51cdd089e1c481b08447034441342218ad20c04a4642199c12072c72e42159c7e075c71742079cb6075c72e4203a12a09620ffc7a3099106ae0d5800083fb164c11b41f1808a105c2df905e832f018417990f6831f004420c418781ce21aa029c0530049043e3dc884e803f005400f84e1021d032e22e8378810b10043b980cb024e1404231808512ed04be0008593036a063c0008597152e065c58a8595162e2c2c90f8905030e04bc586854b0aaa158a0cbc187000204bc58681970b2606d45858595162e165c54b87c30cee1e843d38af2830f00042c981b5162608cc58980010b2606d42ab8197030e073c2639054830f02940008593036a2c4c1198b130002165c54b8595162e0f0c2c981b523e2241440d81970aaa073c97580ff0242009c56f8a7b071e061a0cbcb0900022c2c22d8595162e165c54b857d0cee12d4449921e825f00042cb8a970b2a2c5c5858d770002165c54b81970606165458b812f025a164c0da8b0b0cee1e84579833f004e29ec40d931f15be10a4466842a832f00045858595162e165c54b882d1216487a097c0010b2a165c097418f804e29ea06ecb71000203740d98a7a823b065c58540dd80021ee47ce8af303fa15b42738737031e0474353828b01ba1b8c0f8411d80021ee40c7884f156204740ff418f80021ee4584818f17ee047454b80951591063e00087b91f3a2bcc0fe856d09ce1cdc353820301ba3f7437183a915be063c55842038d4e1c8c000878b131225d455881ff85222b220fec0010f7215b42ca878d02ce0f243c88adf14f60d8c1d487b11562149c0da8f9d05162bcc0c78b0883f7011405341f78ad2193a0f6cf4503ae3c820f1c42d044d077e21681fe815f10dc05741d7886a02ba0eac4b9015d074621e80ae839f14b405741cd8a4a02ba0e5c441015d072621d80ae838b189405741c387760d8200bd007002d06c619292f2822f0d1c08b410f8b32043a0d6c3b505ad06960718d268347038c178400d8f720032025c3db0095066e02f83b2831b112416141898b9a0e520b3c2d9000105862cc8188803b0074000415f8eb200020a5c39705a105265878ff08163199c058400b8022002a0a3c14d0d5903de82d94830219038e00081b300022f0c071814719b603dc6e18a2e81ef038c0008149028e260c1b7836317862f043de80f70b321c4c3ba8cdb02960b140af84cd0219057e0c08716829702a43788d84829300044c183710f7a03dc2cc871302ea113c2da88a30a9a157426c8354828f18d400087bd0e261d8c3b4814717862f0407b86f102d607b20a3c00113060dc45e18bc10f7a16642b484d920c60c52095c42f015d044e256853f095103de07b8000820f463487240f797862f043de80e30e260afc6f8888319b503767ee89ed0f1902a626c899b21ca0514093408f8e1a28a2045c4c7000100ae3238566804318842fe8051040e39ac01590e70886023c1318073028e0004852814100423b0c034841b011618fc14b842b08d2117439080a10da649d40a581e28117022c2b34069a14a10ac054829708c6261c01282350b7601a2054c45d0e42419493a846501b9023e01086210d0e023c00081410bfa0144852802b1cd600847618147040618840398463251210ac27087050a2e0494666917f07a203aa047c001028217f402890a51cd60084310807308361a1c944808b89b210aa010c1470056014473590e7088617f4010808b0836023c18d84db000242940a085ad09e21ee47c3408f8056014473581470042022c31080730002050404782530192044c054842a811f00040a085fd00a2429401590e7088616b40a380210116106c0f982030c42073c039820703ca03dc11880a30c7e10ac14b8107011e50da083c231014618fc2ae927f07aa407c028801f086217f400090a50836065409581631bc228d437a81070292057c56f8af115da) (ReplayFast.packedGroup 6 0x18da08ac7750f5a02a2075c64b045901a60c5815a809b4e4423c404980da4022023d03905961c1200fc295030d003e0e381510092003c0d78593003e011c0db87cb0e36107420f80eb1aaa14849b28635011a157c2b0826d06ee16bc2fc80e900d1011e19b833f0f95007e19d8db9038e1074343864521e61c9c00783d1003e01243e0859302a216cc9b2819509f2011c02681ea801f045400781a4822b012400787ce809300040db8cdb0676071c0a88001027e04541f280c10d0a3e7407585930b5a08c439487210aa615442a78048827f071c2248114809318cc31680491ad203ac09f811714d2046c7a8413f84aa094c184813e822b3e7448980eb000206bc148811b1e821d1439f81151ea23d4c1988171044219c208ac0e91e0e39f43a58114819743040654215842a072c0578f18838f05440e3815121ce085c873929b0dfe08f60168fb8806f043401b8239847236f40e58c9c847307440e48ca0842f0cec18c41f389fe2c32022c04505e907ae12f8cda838f05d467141b3872e351c4798fe308b612d433b858d094906b662a8ac282330f0c13340e795f62b741a28b02803b007407d8b08803b09ac54d801d032a29fc0738ae302322ccc0af8b3106222bdc2e785e4823309ac54d801d0b22065453f8389035a2bdc88e8d1902321a4c973411982322cc40738ae304d62a6c00e819514fe06b457b834b047a2ad41c4911d25f6206407941ad82322cc400e819514fe09ac54d80e715c60ccc0d6914706fe227456641ad832a29fc1358a9b003a046459880e715c60ccc55a86df2841046600e819514fe09ac54d80e715c60c4457b85cf01be508200ecb350232039c57183d1003a2ccc0ca8a7f052a037c55a4119966a065453f80e715c609ac54d8af702322cc41928887036a06b4599801d07aa17920d6c19514fe0e241358a9b256221b41da800128260f845954119832a29fc0738ae304d62a6c000815f01c62ccc0da82950b1604dc55a8293110e06b4566831f01fe443408c40e78002039c0d98a7e81cf09ac54d80fb16120ed40e3800117a62ccc0738b2b02da149c4b78b35036a09cc57b40e78002071c1358a9b01f62c241da8bd3166627ac43580e7166a00340da8d5b15ee282413f41c781f62c2459881c716660aac1358a9b0002012c53f81eb166a0c740718af7036a50245958295242e2ad20f5c26b038e2ccc1558b09009629fc59880010f862a6c0f589b304762cac37a80db036a4d7c6f9833f15ed07ae1358a9b16120a4c566832115ee4e8c13f41c7966207ac59a80fb161209fc584826b15360f0c1c8817b000208e40d98a7f0526024c9c38acd0642071a0f5c26b1536000418e80e303662bdc0da8a7f182206dc584413fa73600b410b40bd800202f418f81af03d62aa45789311104e04fc0f980d504e206d20f5c29501be2b0a05ec38b07ba17fc05e886d0d862bc446f83a104f502f60008b4b02f20e2c1ee886d07c206d413d8239035e2aa42c580930179076e00081db000206cc5468b5f04862c1411f81ea84870ed41c580010aca246c43683e1169508fe00081b3151a21f406f8af083d72d7c000873703662a340c381af155221f457881eb160a05441988aa910fa2bc414e88131eda322c09f41eb90fa0ed4192891b03d62d020edc1af155106ae24e849b24ea118c313418780022afc01181b501f62ac40c381b314e608fc0ed8ab903562b0c3dc8ac122f24e2c47f8aad0fde31348238aae83b72afc01181b501f62ac400081b314e608fc0ed8ac304862024556938f10d63d9c50f4243957e008c0da80fb156200040d98a73047e076c5618ac102860ae20edc001001a267c5608aaf07c224c20c3c001004606d40ed8ab9157e03ec5588187158250340d981af14e62a3c0a183e1158621b47ce8565155d076e55f80fb1562061c560940d004606d4000917911ea06cc53981db15863e7455782138762246a0edc001076e246c9c58aaf155a06bc54785cf113a2aaa0c3c0fb004606d455f819514e6061c55c8001156206ac5618f9d155e25bc55683a512ea336a0d5c001035e2a3c0b68311155a2abc14985cf1555061e5588001115a2ab40d7800d151e2b0c0a5c187271d008e01180fb1561008e55f800107b6084c55681ab158250340a5826b151e162c1da8243155e06cc1988a730a4e0ad455c902902421ad465b91a916e6136c0ed802319b5052e561814b04d62a3a0a5cabf2452242c4168905103606ac56088b9076e1bdc2c48213122e00040d98a73033a052c67841ab84262ab455f81ab155e1adc2938ab884d706bc00041ab957e084c5568243151e09ac5619229121a1fbc0d5904714e506ae12181ab151d09ae1eb801c84872afc00081c1036629ca109cabf00020c9c0d98213155e1bec14d91fb0571084e5398abf000206bc547858b076a2f4c6b18ac1158615b42ca87b91f2e16b433984af13d621ac7f181cf01162ad41358ab684172be406c8ac6816f2a040718b3d12360c9405b8b3683d7163c05e41b984562874141419b89ee46e2015c2470055065e1058284831b15ac86f402d8b7e18cc82f863321ce00b464f407f9c9602bc790403ba12e402424f402d80fe06e40168209042617c42f585ed0c6618c48c682810075020630581968077170c2ea80af1c3e388c70c8e43007613ac1ff88770d12))) (q (ReplayFast.packedGroup 6 0x2a2a03bc01d008e02840ca82a70cde01dc5448a8b15020a4c24b8a7510fa02941158f9314ed01de05082a7008e0ed40ca8077167a2cfc43e80b715ca313457c4077803a011c0f084b50b1e0a9c33780a100a6192c13e807716b62b641ea847501da06c479485eb03021a347f88b03019e0c9411740ed84fa03e203bc4b508b6163c1c483b502f609f445f8d1924ba0c146ae80ff1322135415a83f3089e0aac032872700ed011e050826b01f6192c0ca827d01da011c54b8a7115522a7400e82a708b612d41328aa71aba22fc1f980ff00ca2a7c0d882b2808f09ac07d8a97008e03b4050826b0c9606545528a7115520a9c5538ce1117e2a7c08482131526313454a404784fa011c0508035037a09a411c87d9021909a613e8ec7089d011e07680a104d603ec26c82e3008e071c1348a97153e2a94553821315290b8e13584d9153e03b405080fb0c96065413e81b104ca2aa41538a9714e20ace5528aa7117e0d1410980ff1526251454a42658cde0a9c5e782951761011e06384df09b21574050805304d6192c0ca8515083a28841bc90c1008e444422380b506022d9c3fa8be6808f03ec06380a109be0de43e584d91442430428a85170ac2157c2a6805304d6192c0ca827d02ee03fc13280b50bd64ff40238cda82c305840744269854e2aa2132cb67117e2f9a0d8c9cd094201ac12940ed81f609ac54b80a104d606540768aa514e22a9c54e83890b1a4c1414a81b1052624240c38a9515221fac3338549003903b61db8797014209ac07d864b032a09f43bd87cb04a615440b293e10cde23fc3f7838b154a29c4149856517a62a4454a82ad15250286071827d02fa014c13580fb032a02845538a8b16be2c541c48de5052a2b0411593a31606099440c886b007203b457742659ece487c59f40a181c6192c0509151117e346447988ff1eda3d9c3f78219152e24a458b836b014508667b380e305260a541048aa9041f4c1454e42099ece3db4052839702f21db41da81bf01462b0c05e88bd160a00e457840a380622f62050c64b01c629c453d8a8d05260a541c58a7514e64e8c53c911d27c101de53480e718fa0ec4387406589b20c1a029c27d01420594129805300ca1d840de406580a600d40508175021a08e424181fd24260044213805302ea043401a80a1047217d413e87d909be0c6c24a86210431014e13e80a102ca094c0b5817102ea09ac07d841d00a6043406084830bea1254202841f116a053401281830fb21c1426f82970636190405180e920720d4c3e5405382ea05ac20e827d014205941298171063e03ec0ca8761041e0cec1a3864b00ee17ac0a692ed0e0e107c02983791442007c032405382ca09f426f89a10ace11941328052818304343b9827d083a101420f837908e636b2058c27d286902861a9817102ea09ac07d81950182028413e806b04a61e243c182a5043e10742fa841b237e0a9c3b9864b00ee02c4336863d0c82039400e818719b60a2417e82e303ce31545388a89151a29ec5198a788163192c03b85f50836004c13e806b04a6262426f80b0814305d40b580c104fa01ac129878902e21e0c152821f0ee609ac07d864b032a043420e85eb06760d1c107820900ee09a42b3863f04ca11a433680a104ad09a63258077054e3ffc13e806b04a61e243c182a5043e1dcc26f84e10c5a26243208c3f075e0f6414380cf003a079c0c3889518aa2a3210fc06b056604340dec613027d03060ba827d1726030409f8239021a50bc07cc15301f103065c9816b02ea030408685f5083e0534334863f037a087c0a982bb08121ccc382421f8cde0e842fa86690c824ad20dec175018204342fa86690c8243f4337817104d63a24152841b01ca06f424092b4837b05d4060810d02e23a2415291bf001e50a2060cb9302d605c413580fb032a17ac0c0866906760d1c10485cd1d120a9413480c10e5a087c0de42698f96087c15281bd803a03a40f381bd096a09a20decad114ea2b140de8ad88627032404c8f6484db09f4279400184da00020a5c14b00010c2649e8000816f02dc000418d831a000212ec25d000107ee0fd800083ef07dc0004307a26e00020fec1fd0001043e08780008283050400043019fbe000217cd20700010bde69e8000818f031c00040a7814e0002027c04f00010306060800085eb352400041a3834600020c9c19300010bc690b800081b7036c00042e99b860002006c00d000103360668000857b0af400042e78672000210dc21b00010b766d2800082fb05f4000414382860002091c12300010b6692a800085a7150c00042d192460002166ca3100010b2e7d58000858b25d400042c39242000215fcd3500010aee6f0800085730f9400042b7863a0002154c98f00010a9e6858000854b5234000429ba1fe0002141cd5f00010a06904800084ff2824000427d8b260002139c595000109c63dc800084cf165c000425f8f86000212ac7bd0001094e2d68000848716a4000423f8b4e0002118c5a50001017602e80008433086434c86a103a238f210cc21904623b4c7938da71c6108c634b81cb1c6908b689282219d720a1a10bc0010b260f943aa810683d700042b5860f1be23d6434341b78b7e10620d9ca8f13ae2a4a0d7c01d167a2a245ad81b316b90696033913c8317042c00e415b850a129c141413f805a) (q (ReplayFast.packedGroup 6 0x2663528080810f439c0dc408380d63f7203bc03720b5017e0e7829080a709f44ef85190169014602f8816808f09f42a792750c8607fc129403b81a62c2a01bc083010e023403b805300a2001c145816f00ca05d413580fb22223b1c3b4803b109e049c01b80468077109c2e385bf1d8e44443b49417007619ac09280e9109229a40f6403b82ca00ec092898519b501de0468083010e05a47638427057606da029c045000e02344b5826880a3138413440479dd21d2c78c403783ae0abc77f4007800e02342664007806e05bc0468087014e00740c5804502de019404680071e2206f434e8f0e806f05bc0468087014e01940ba818b003a011c00380371dcd011e046804508d6042c32981bb000e3c4201bc27d02fa03ec046846b0376071c0418087008a2c54581832115de0fec0c58f11162a0c84577846b0592074c1d08202800f06540468007150611ac0dd8045006e032455c835b015a08441034037811a071c57d8195008a011c12d803726f5011e106821103a62b9c023832101f62c32023c1d71dd500de04c819515060114189825915ce0e6c1d48b0d0d762d22007c15120ee003a015c63916bd00860a9827d008e00840b78163023e439430e802b006a06f411c80370e0a0434120804e805700840b1827d21ca187408f812102de05c402382b902a601140ca841f142a060c015810d0b5e101c0a680c50e0a1f2c23382c30d060ea400e8187067a44ac25a8c551e522a22015c1830c3a054c8c782a9090e1dcc16085d28043011c26c830700a210248c784d9060e014420482a50bf2054c13e841d088e107c0a680210c4e147c399817709e6119c532802514a2055c153935880430a9426c83070bf2014420e814d088e10240238153057209f40228195057605ac4ef818309e6119c04d85d3052e1b4c35580212226098a010c27d1eea00ac1d6802104b5014626c8307054a011c13e8035037a07ec0fb8239002600440f784f2808f136413e804725da0a941838035037a1034054861d20be00da023c2b909b2054c13e816f02c6048408890e5008e4b742008085090e0432023c16304fa439430e816f008a00d40de8239021a07f42058463052e04547da8262808b09f405080770162011426c92dd29260a9401a81bd0fb205bc11c404584fa01dc0b28253008e028402980fb032a01043b982a70cce196c02280c1030e030c028812d083a18b49b280cb09be107c05a8cf5003e0b1a061cc41030d030602280a10379014658f8295162d0116028827d00ee059412980410f120304022866704d603ec033905f1d8e030c180909707d6336a060c05100821dcc03b8053021a08e4909815906ed01460208077011a0302020c04100a617ac2fa810d02de05a42df936520bd010603b80fb04fa059412980a10f96010413080510f52031c13580e500ee02fc008865f0162186418d86870d660d940a440c780ee09f40b2825304c21dd4058831b09be138c063405180ee03ec13e816504a602843e5804104c21dd4058826b00ba4b8c074836d0d662884061898700a2108409240c380ee09f42ae8483089e184c0864051808201dc05f80fb04fa059412980a10f960984971836f06c60c0402882568083030c03b866b1f7e118c32080ed00ee09f40b28253002203ec05087cb1b7206541d681090f4a0104363410980ba336a076c0fb04fa01dc0b2825301421f2c3ba8463130e36e43208195075a03b45a180f987aa336a061c0fb04fa01dc0b2825301421f2c3ba80b100a609ac325819507f606240f480ed0186006407c82a31f7e109c08480e920721464046817701fe061c14a8a7b117e2c52093c01f1625042633586411f7e03ec66d827d00ee059412980a11eea0a2207cc0191442058409240c380ee02c40f480fb04fa059412980a10f9606241fd80250186108451040c380ee02c40f483fb004a03ec13e816504a602843e5877501da15740ca80c30602107c90940ed80ee09f4063c0b50142009420f8269037a484c08640b582ca060c7cf40b184fa01dc0b282530142014c07d85f30f061f2c3ba80b5218219c486c86e907f60e8426f80b102c6053c16d81dd024a00942398601048d02d607d827d00ee059412980a10f061f2c3ba85f309b202a439190bd07f621c40948127037a019c01b4077814209f403b81b1016a0ae203bc01d032a192c07d80a1008e01dc0638623016e014c5858a7b03c2163c22d8c551592061c11580ed054e0f540c08b15032e36e46b58af307762642076c27d162e19dc52c88d50d45031e07d8077016e02840298f29162502de00e84b516150086010821c816b1e0c337847501d901de05080530c96065413e801d00ee02dc03582530f0602d45448a8d150212d485a88a0816b02dc05080fb00ee011c14a8187016a2d7459e93050522243406393a30fde1b8457640b5816e028407d8077003a0a540c3865d071209f403582530f06011c0298195018e02d407c81bd0c5a4d9426f80ff1eba206440d8cbb10da27ac57840f9825a058c0a882a503ce163c58f857b064a2c1205acf29016a12d437a8b41225608ea063c6631012014c13e806b04a61e0c32e8789014233ac0e982a105c20a5c0b7841d043d02de05080fb00ee00740238053032a09f43e5866f035e0ae406381db036232ec40c886b11e64e3c6fb8aef13b6) (ReplayFast.packedGroup 6 0x2613e8103036a04bc93582950012016e53993a314f1002613e806119e2033c110812f00b621ac0308cf1019e15f41e18c91121620b40ce800904fa06d4474831f04e603548a0400984fa06d4139823f04623ce40a086a10d3e0a1c00488ed01dd0186097805b10d623a418f827d036a49ac1e186f500c220b448591f3248e2e2457c406184fa06d41e1857d27c5016e13e81b524d60f0c2be8f6d1ece36440ce91f3248e3244067812d15f219cc37a8eb91f4d01660968059047e001202cc08b138d015e0718057058a0f541b3801680af03ec66d405586a61daa028c0631519013e1f18a7080970364564401984fa05941298035000a085428b847d0032159a017c45b1b3100a61df8cca801314447a3400580ee001411a805700123cb40e88e3e8013072c0e48e38800b00140048019042a00d40634019996a072c6ef4009800a085400c802f0a2206d413e90e50506332403c8009005221cc00890e7225e012c1d58e3e8097072c7628e631dba178c1248454805300bc28880f5005100be72681cb1e8d00a6873802903963b7404c8f44805338fc72580c11c4900160028011201900160148005015e520c13e850d22f6384c0de8035003200bc3af875121ca49d453785b71c9a389c177873700c2014430588430556433c42e8e170656012c04e402f815e520c0de850d196a1cdc3098035003201fc275820511361a2426690e702ca013c712870500c23932014c1bd003244c4643847d234a00d48bd9195290609f408381fd040232d467f8d8319be3372002c4cd037a45ec73a80191c5e01643098db7006a059487394831da2143402787051e4601841798843108a432c86e813d000a04e200ccd411a7e00a474c8019011600bc74e8613201a06f488894830022386c13e804f046e02bc6438e96805f00a474c80190116075c0e58e971c3600dc29c401980b639fc00c8e1b005e3a740148e9900aa114474b824502ea3a4a02dc01902de386a00cc02f1d3a00a474c8075003101560178e9d03ae072c74b81f11c3500be0148e9908921332014c08100aa00a40178e97095e015e805948300220ae464340558052072474e4029805e3a5c09480290a72386a014c46b025200bc74b840105ee015474e82730aae05942578eb91d22016c02b8e51093a00a403e87f30fee1a2444b85e103c619ec2788ea280af00bc74b8dfd0215015601784451d2d00be0958055010204a401783f3095e0bdc14d8be304e6050461688ed1d2239a47518275094608b45674055889a00ba019c1a5021900be3508e9c8033386c0e582430032350469f80331d4e1c142868e1b08863a5c017808b0276027c734805711b209e473f87f9113e05c40ef874b1d2500660198ea70c3a386c2218e97005e022c3118d3f1a823ae42158e9100320154302807b11b23a9473f86a7033601cc09d873701d2159a085c69b1d4100ce2248e9d0e7e112c2218e970c06176c8f688cb113e00cc7488eb90a1a077a019ce1b0e7e00ca039ce9d1d2e176c017807302163a4209dd04324de3a8c3478ea0825309f417b4127a2da2a5a08fc165052e2884247411582b213ea085c60500b647b443c807c8183144406040e984e64462029c0e9023e09f4029410995e604dc54b40ed85be29c2074c27d00ca1034029c053015103961459483042903160a98562818709ac54b40b182ca1272053c27d0341024654e8a95152e2aa41138a70804303ec0104081810212d400e4081895e024407d80b704d60a9c0ca8b4115022a74040825f003a0a4c14a80ab159e2cf455b83252256010c57c4081895e024407d80b700d602040da829324d603ec05b8295159e2be49d18ab68123007407d8195096a024459f8a81168204641358a9c812312d405b8b3f0ca64f8447988fd11fe3db43f687ef014e2be40488b3d01c609ac0da8d651539029e05b819502760a4c0018ace812337ec05b408f9cce2c2a040c27d04a500fe0b28619051d004e0fc8aa480130024009812b015e38ca009c28b001202bc7234009802600fc06180910102023c8738edb02ca00240e88f2508fa031407780a709f606d42888e9a814f182c004850d04fa159c28b8e9b05e6018442190cb114a2ea46518e8723463cf2047c081002600fc06180090c26520c805918d0022321c0fe804f0e0d020601f8f170c26463474a94830a1a439c767801302ca030c004813f0e6e013c38280ef01021a9478d875b1e3d013e13e808f08c618c414b4013807e030c0488009002613340e88f108027372c13e80b1014e004c008842703de16fc20984f3009d030e6e98da90bde2382048c03f1c5a38ec2f7861301220fe420b40918c2617bc65380092906402c87382e50022388c707841903fa11f42428e33042e382c67e80911082390201fc009039638b465381c91c6600fc72191a31c2a032c0b2847d018a439c0778e230186143413e85670a2e22dc70c40cb8bf2298420b80130022372c0f7826c807f07247198ca7001200fc07780c79102031430e91dd0162109c00880a6818b059423e829e807f07247198ca700121a9401f816508fa439c71180c30a1a09f42b3851701823862061c1b509f6144470c403f8e8a329c00490131c3e368c273803f1c2a372c13e80b081831ce404c40b184ee1f6a056c425084616fc0c740a187124b9a04dc3890af5)))) (q (q (ReplayFast.packedGroup 6 0x2be1fd8a81009e3dac58f822b019e04b4063828b008a27fc5038124811f003c14988491521018e007829500972a3c55b8187122e3dac58f8195260a057c06b80d314e624141c18ac0807f2a4c9d18adc807709ac007827b1552003c1ed80591696009c0ca8a8d00761dcc174884f1d82199c1d48b5d006e2d041498adb00960934096828b015e02944bd831f064a0c9c0bb8b0505aa2bc201dc195151a2aa40078b5f15fa2d04018c3a112b20a4c0788adb0b7208ac0e9831f01d60962013c1b5004e018c135800f00622a7454f8a71260a0a544828a8f0526206c54892bb263e02947e58a928063018c01d826b036a003c9358031166e2bec14a8f6915724e8c5684031801e0f6c02c81b508d6023c061803f0062013a061d26b001e11ac06180310b9e2be2061c0c514f1023e004800f07b6023c540849914ee4c1415e89051a4a2a2a047c009001e11ac0188ae50a4e4e2c59e82bd167d00c61c4817b0ede4c147b5890501a630d40184063801200ec045800f07b609ac02c81b515522d2c5a08103151a0a4c56d804b1aca0934582812d05622bf4293817d16b9012e413881b25764c7c14a80a515e23f2c561403b80762d2c0e681b48077012c0da85890cee0754007930512121fac252845f0a8e00ec482876f07b609ac02c846b00c60e2461a8031039a2a7a018c389260a241440d80d7052a2c7c95d8f7f026200c42eb4063836a040c0e68a828097003c01a826b036a2a7459b803f009651fc6188af900c6009c5404063967a003c1ed808f055a0ba4572938b167d012e54e81b5120a242c40d882d02062a0498f82951aca2b9455b80e115f100fe1498ace80774c1433b89090fd6044a007c26b018603ec03181b5001e2c5c065803b16262a5c95580cf28fe2c2c02583cd00b2242c4168d59025a022c75c8527161a100401f8a390519032e07d803b00c606d40e78b128077002407d800f162e00ec17b80d9161500ee13580fb04be2c540078b17152e2d4c03181b501f6003c58b892922da477c9238135120a23d40818a7b00762eca031c0c301f6003c58b826b152e2c2c33b8f6901d22b247d680fb0196003c09487cb01de030c07d826b152e003c58b80cb16163da456493a31562173c56f838d243e241440d931f00c62c32074c12d02ba049a065c1c70185003e06180cb038e030c07d80cb1f3a09c458a8727032a29ec04f800f1659032e0da80c301f60adc58981cf0196022c1538b1501d203be0ca8a7a81d3027c0e740cb836a030c07d82b704662c4a062c5cf009d030e07d80c315e6032c58b80e901160314045803701c606f41458018818b2c2c2c781b5020629ec0e68b0d018a2c543d781671626356c56f40c5877604dc6ac88291132209c47a80c52052135435a8513039e1bd458982551b0903a657983bb01962c5c0b282a7057e065458a8b1314f603a40da8527026e35641118b0c81d3065453d80cb162e0a9c58a8165057e2c4c57983bb006e008458682c722122c2c2c783471321032e00480fb15e60ef44948b0b0b1a19dc06580e9057a09ac0ca8b15152e29ec3cf8b1f23be0614482813300760e0a074c0cb01f62bcc58586770b1a0ef4494826b152e036412f879f163e477c58a8905026600ec0ca8a7b030a0e0a06cc26b152e0356002812d163d032e13580fb1616163457983bd0cee1e5c3cf890b105a241440d8a9701760c0c97f81b5025a06540638a7b0f96032c16383a50516011416180af014a51c46f58ab081970a2c01040c782520012060c1d50a8a144a05ec2b7151a02f45af40a3a496028a03ac17900e902ce1a480f280e70a54039406380c604a2057c1650355027e0458ce0813b110c065400b8116002a04cc25f26bd024e045824e812301ac1fe408980d6174203fc06b1b6901f6138830a80f7097c3c7407984be4d3203bc1530a0101d6082810080e705ec0494063811602ca030c3a1074d016602c83c3076a2c5a02cca97076e2aa2004c0fb025e0164004827d020606d413382730ab22a9455482950122358c5478a93055a064202cc00904fa040c1338a710012099c139812f153a2aa4982890510360164553815f15260a5498f8a8f05e22a7a02cc00904ce09cc554812f153a008e982890511ea40a435a8d190c96229c1db93870365002601180590ede09cc004833502f609f408181b50a9604bc08d9247120a242c4168de30f420f8c8b6829504160e240968135186a0a4c66d8acf047e034c17583830055008e02c82730012046c923890b105a241440d812f04fa040c0da8de30f420f8c0fc829504160e246b1802305262b1408b91cb06e501661398009011204ba004c009076a04ba004c12f00c209f41398009036a018c02c8b5d00e62c146b28df3110e209c03a8af080e709f413981b50a9602f45af825f0f9a0bc40918b4b0b8e17dc31481cc80b3016400e8063001209cc5a0806104fa06d42be855903822c141568af112b627aa02cc063001209cc030838904fa06d42be855900e601dc5ae81c1160a0ab457889eb064e21b404d881b00b101de13e8273036a152c2aa938d17d62d7c57880bd1be62c12039c27d020609cc00481b50ab615645a580731f062c142938d65110e2d744138075863e057c40d88f501e62d7a039cb4b15fa149c1748b5c80c70024139827a80c309f40818273151a) (q (ReplayFast.packedGroup 6 0x230c257864b0099005e0528195001e005495e800a802b0c9c1358a9280272b4c000801d07ba4af4436803d1515003e00080c9014a0f6c00e83af001e0b4c008865322a2002a008c26b154d003e1358058801709ac538400590d63d9c1074001801e0004009800505a2007a002c00f0002004c00280e3003d001600480010026003c1ed80f904a1000600480130eea002c00b81a3037a001400d8011207613ec28b87b506c60dbc1b88037000246c408a8ef28023004400a80370022004c00581a30032001200ac00b20b6039407b4011802e002c0568009002e002c8d8801b002600140118015002202fc20780a7009e1ed4186848b0089008e00b800b0036004c0d181bd2426098c00580130516001200dc0130016001400b87a9225e004400d8419010e418a00dc013001644bc0d1800500ce00660de8000800b001481d8071225e0b2a00bc0090016005c00c81072905006600b8013003209542f440198012004c0058017003206d412883d50045006600487750151005e005801700360094013802105163b1c00c402780164772012c00b0346004a00dc7510479005e005801323ba40ec15480c708160982005c0090026022c16882f70016100400b801b004a1e9448f9279059e1cc426d8076804b002400980252072002c0878195001e0a4c6f2809f14e90096004808b0016100400b801305ee1ea4019802d03d5006e004840105ee0b44045810f00361e8c0128027006216fc2f68df880631bac0908372804f208488940258612454c332831a803700241e884010116262c3da871f061e1c9448f8a210bda0c2200bc00b00260b4404580208017002417b80130eea0594005801b130e146c13084030012006c009800b002e1dd40b289870a361c744c5808b006e18b4086401b8016005c00981b504d6409c9108034802f002c00d801301161dd40b2913d0012261c0a280468017003c009810f05a2022c00b800b04d6009424d82e720da192c18d911310020654020802703690096004801305ee002c3d480bf0172009420f8049005b3ae4115815a801700240098775006202d400b808b087e04340058025005a012a005c08b001602fc022849a8063005c045855d12d60c0433280bf017200c200bc00905ee004c2018405002e014c02790391bce012c50140538012005c202840300261dd405a80318096009200bc009002600c43ba84ed0012100c0098053148e08ac17b87a909be005a029c0310cbe3292027c261248500c62028403011600c40258025024a025c0c6404b8026012c02e80488097002400982f70f4a09840da8035045607d4142403580260b4401a800e80631014201808b002600c42e685c71af2047c05c80250093004c168800f083e06d401ac3db03e6149c14840318012004c17b87a9080a022c30c8687006200d4024806d212e02c201ac0090026101417b87a90c321a1c1158125083e005a018c229147e01a2013c0271692149c5ad402794d22b4c3be88ff0fde00ac0138b50805729c454489eb14ed009e1a2852715d9008e00783db00bd004e1358027001e06540188013153a008c02a8b3d0296012c5724023953a2a041498acf052a2cfc55b8143036a49ac9d18af8802706540188027001e0f6c02c8013006a008c0468092804706540188027001e0f6c02c8013006a4c1448687ef052a008c58f80d5051600ac539804f15164e8c2dc80ed14f206d419089e702e500ae00781950062009c1ed8059002600d40119305121a1fbc14a890b105a241447580d1158200ac9d18b031aca0c840da89e715dd008e5388023154d00d6004800f260a24243f589071132163433b802707b61f2c17b8005006a04b402980d5036a2a9437b80c080270024007805500260bdc14a80730cce061a009c00f00aa4c1448687ef1212235c33b81d500262a940e286a30c964bf4455401380aa004c007805500c62bb4025c2951ba2012a031c1cf036a20240e38a7706222b72009c00f02964c1448687ef121620b42c68013052a067c01c8187019e26e45804031832a2d0400783db151a00c45788aa90b1e0164013803b00aa2d74193809b025a0014013806300e60a2c5ae8021039e06d2039c00902ca022c200896b010a04441834063801e199c13d400580120bdc0024055801205940c9825d0dae01e412f817d06d2196c02a835308fe0264308814680772a345af887d00e62d7419080bd160900c6554800f00762d7c14a8031158500ee00780271ba209ea013c027007609ac03181950142003c01b8e67011f29249828677052a24e44828ab914e60c7c40d808e8143065401b800f01422cdc5728a81271605b459f82e9167902860079305120a243447a87ef01422a0c53b9225271e2a2c1748a8881434c1448687ef120a206c2c6867707120284149831f011e2a7c5688ae7274600e457d408fa63e3dfc54980ff20de2c7a031c195004e00ec1358063001e0fec0578a9d14e2023c33b858d008a0284149831f15223ff45038060815f09ac00780270076018c057829301862b3c42480090076009c135800f07120a4c5678063074201140628c91248e1bd45058af90622447487480cb02be32ec59f88190165032e115804513fe0fec67780b9140e0092062c9051036266495d40c3801e0e2401b93050cee2c7c49c8905025a0c7c40d8f6f02ed) (ReplayFast.packedGroup 6 0x2c5648b1514f6001407181b504aa0adc00082f5001e2b7c008817f07ae03345fb861704361334879863508722e42008c0fb0006000400e8095152d003e0018af307720e5c3b68001003a09ac54b81090176162c0e182d7104e20a411288f510ae01d4967400b800a038c1ea802c800b03ec0018ab1000a29ec003c0030002007462a8b0a800b038c0814003800a000c00383db0016003c5a5837d107607ca007c003032a001c0058a83000a057c573826b153e0f6c000801d01561424149832102aa2b42005c003032a0014135819301b60bc41b281b50016003c0ec8293052a2a3c5578aab067e45ca007c003032a00141788057002a2d02005c003000a0bc40af8001003a29dc5568c5515c90016135800b000a2d74000801d154a0654544829501560a4c0c38ad7001e2bb419093a31601003e0028295030e001c5a389c90005002e0ca800504d6004459e40078012000c0028001000e2cf412f817d02be13345728e67012201ec14081950b8e18a435a8a810bee31f457c4007832a000400e845b04d6002c0018005002e2a945448b5d000e003c0bd858f0ede4c141d48905018a206c444884d0c963d742748d08802f0024135800b00020204273800304be05f40af84cd002e020c17c85f30d6a0064048865d0c5217dc00d8a8d149a2bc200dc001003a116c98286770b1a224a00cc015011a023a00ac001002a007200bc009000600040be84cd02be00741d4808d011e00560d68a8c801709ac00581950022000c009c001054e133402b827101221c444cb401180060014003800f07520b12007c001003a2a940f08ad6801709ac0018005153a2cf40af82b701c62b9457c81b5281206545404007800200745448c55030d000e13581950002001400e8003151629c45448df711e63db400382b701c62f5453c400780062a340018a71000200745458df711e63d9c9258a7515a60a5488e805a8007000400283db003a000c5538aa50ca637dc47988fd11fe3d9c3f687ef000e016455487f122a2092c2de829315220c7c00b821905f5001e000801d00062a9c6fb88ff0fde0014003800b00722a4a005c0050006000400e8aa71bee23f43f68653154a1fc48a8829315220e8405281a905b1000e1da8001003a05e45698005000621ac4368f6d103623d47bf92bb1bee00645ad8b5f017a038c17f400380020a5400288eb00162d6c5608de500062c0c1908aef1f96029495d83ed10322d7c7b680e317a9002e475831f0002001400e86531bee454412588f3014a3db400583211aca06d410c8f61117a2bb2005c001003a194c8a880a51bee23cc1258119052623ac18f8295076a001400580bd04122b1c557825505b222f42e280e6801700047b08b0100062b5a003ca95056e2a92002c26b0e6e007c0ca800514e2006c009800b1d1e001c9d18a7718fe29e2003c195000a29c40098011055a001a002c01b07b6004402c83890042003c00283dc801f0084009800b0e6e003c00a40218036004c00587370002007418880ab052a0c9c0c38fcb007d006e39b83db032a00445468295030e002c02c8aa900360ea4009822b1f42095c32581d315e227ac193886b10da3f8c40d88891eba4c7c07f8b4b000200745468aa91682163c684854907e62c1403288870369006e000801d151a2d7c01d824b13c62bc407f831f1b41004e009801100161cdc000801d052a061c149819115b60c440558ac7064e045c56240199ece3db43b781bf0145004e0ca84ba8023002c39b8195000200740088a710026006c007c295001d004e39b8195002229c4000801d14ee00ac1c2832710da23d46a38a8b002629d41ea82d3003d004e0ca8029150100460058737052a061c00883a904fe0b4c13882c506de0be435a80130526095c563848d1589004e39b8295030e0044169836f00163e4a008c737052a061c0058011154e004c00c81b5189a2c0c823886d103633947ae40198e6e0a540c3877503822c0c1568de4802700446f2801115de2a9c4f5886d10364c7c5a48f5d01fe1cdc14a818715de0c9c3ba87370002000c5818475110e06d41528065013a0082008c7370002007414a8187001637dc47f87ef1bf60a4c0088013002e21f40018adc802f00040018a9480270a4c548887d1589004606f8fcb158d003e7e58186801700040ca80c9014a007400b8013001e002c1c492bd25760c9441188ff1a8e004400c826b0086064200cc26b1529002e0ca800a802700040ca80c9002e0e8400c8013053a0cc4983909d137212ea009c019076a00040ca80c9002e0e84052801d14f20c940098007058a006e53a81e11501001e0ca8a79064a000454680510b2249ac64882ed036a241c1ab885728220794003860680330ed400081950192005c9c989f7014a00741c492bd25760a4c18f83251032207c4118f67111623fc6a3801900c2192c6c68af8803300040ca80c908ea0c7c1d0939313ee0a74983909513c200640018ad88033010c56d87431921005e00081950192029400b83b500320e2495e92bb05260c94193881915ba2b147b38799000609fc5784019802e0ed400081950192029453b83270026006453c827f151a0a4c9d18a748033002439b8195014a005c1da8a77064e004c3b9806b033200ac436888910d63db400080c9003a359463f81b5151a09c415382cd00fe))) (q (ReplayFast.packedGroup 3 0xc1388b0b14f6003c04480071561003e0018a7b152e000c06e8b0d02ce2b7c000801d18aa356c558827f15e5002e00180dd161a059c56f807d05ba2a5c1e88d5b15e5002607f824a800b000c07d8b1701c6004c08180fb000629ec000801d162a194c0078b0d000a0d1456f400581f6000c0058ac901c606d415b8001003a001454b810902390016007800301f60adc579800b15920ee453d8b15072e000400e86530eda00140718255019a01bc0048bf70c2e19cc1eb817f036a000c58684d71592000400e81790eea02dc5858df521e60ca422d858717ea03f4321829910ce09bc27282431da9003e00480fb0006) (q (ReplayFast.packedGroup 2 0x6d42c38001003a2c4c0038b150eda116c05b810314f605e41cb8d6b1aba069c47983f3161a219426a8009060d002e000801d00062c4c0038b150eda2c2c22d80b7032a29ec6b58d5d11e6092c1f981790002007422d800301fe019458684e910ca09ac2c78a96800f000c06e8b0d000e00340da40078016) (ReplayFast.packedGroup 1 0x301f609ac54b8b0b000a1644000801d0cee487c48487eb005d001607d800500062c5c0018b0b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41090 : (runProg 6 (evenMask 217) (s41090,get4 s41090 0) p41090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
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
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h56 h64 h72 h76 h80 h84 h99 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41090 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,Z4450,Z988,Z988⟩,⟨Z1749,Z5453,Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R Z6707 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3641,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1193,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1193,Z1193⟩,⟨Z1954,Z5842,Z1954,Z1954⟩,⟨Z2831,Z7207,Z2831,Z2831⟩⟩,⟨⟨Z465,Z3880,Z465,Z465⟩,⟨Z1393,(R (R Z4846 u8 8) u72 72),Z1393,Z1393⟩,⟨(R Z2183 u108 108),(R Z6168 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,Z7723,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4183,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z5136,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2384 45),(R Z6445 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,Z4510,Z1042,Z1042⟩,⟨(R u99 Z1811 99),Z5514,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6805 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3730,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1287 93),(R (R Z4778 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z6006,Z1976,Z1976⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7391 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z3998 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1414,(R (R Z4863 u8 8) u72 72),Z1414,Z1414⟩,⟨(R Z2238 u108 108),Z6242,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3041,(R Z7767 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z750,(R Z4223 u103 103),Z750,Z750⟩,⟨(R u93 Z1531 93),Z5192,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z6540,Z2435,Z2435⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z4619,Z1105,Z1105⟩,⟨(R u44 Z1838 44),Z5652,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2714 113),Z6874,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z293,Z3773,Z293,Z293⟩,⟨Z1335,(R (R Z4811 u8 8) u72 72),Z1335,Z1335⟩,⟨(R u56 Z2044 56),Z6038,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2964,Z7544,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4022 u8 8) u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u84 Z1450 84),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2304 45),(R Z6292 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3061,(R Z7839 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4342,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),Z5255,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z6610,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),Z4691,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1894,(R Z5725 u103 103),Z1894,Z1894⟩,⟨Z2777,(R Z7015 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z343,Z3850,Z343,Z343⟩,⟨Z1357,(R (R Z4828 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z6102,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2989,(R Z7629 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z564,Z4123,Z564,Z564⟩,⟨(R u29 Z1483 29),Z5058,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),(R Z6400 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3096⟩,⟨⟨Z929,Z4394,Z929,Z929⟩,⟨Z1639,Z5300,Z1639,Z1639⟩,⟨(R u49 Z2528 49),(R Z6672 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1024 84),Z4466,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1753,Z5458,Z1753,Z1753⟩,⟨(R u49 Z2588 49),Z6723,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3672,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1198 u88 88),(R (R Z4765 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1961,Z5954,Z1961,Z1961⟩,⟨(R (R Z2837 u103 103) u120 120),Z7285,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z478,Z3884,Z478,Z478⟩,⟨Z1401,(R (R Z4850 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2187,Z6190,Z2187,Z2187⟩,⟨Z3023,Z7730,Z3023,Z3023⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4195,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1503 29),Z5150,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),Z6502,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,Z4543,Z1065,Z1065⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5541,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2662,Z6840,Z2662,Z2662⟩⟩,⟨⟨Z264,Z3738,Z264,Z264⟩,⟨Z1304,(R (R Z4783 u8 8) u72 72),Z1304,Z1304⟩,⟨(R Z2000 u35 35),Z6014,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R u113 Z2927 113),Z7490,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z505,(R (R Z4005 u8 8) u72 72),Z505,Z505⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R (R Z4868 u8 8) u72 72) u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u44 Z2247 44),Z6256,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3045,Z7805,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4234,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1535 93),Z5213,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2476 80),Z6552,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z4639 u103 103),Z1114,Z1114⟩,⟨(R u99 Z1850 99),Z5661,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2731,(R Z6880 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z297 u72 72),Z3794,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1343,(R (R Z4815 u8 8) u72 72),Z1343,Z1343⟩,⟨(R (R Z2077 u103 103) u120 120),Z6058,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2973,(R Z7565 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4027 u8 8) u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u84 Z1454 84),(R (R Z4887 u8 8) u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6370,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u44 Z3068 44),Z7844,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4359,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5260 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),Z6620,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1154 24),Z4726,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5735,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2781 u120 120),(R Z7067 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3857,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1363,(R (R Z4832 u8 8) u72 72),Z1363,Z1363⟩,⟨Z2145,Z6118,Z2145,Z2145⟩,⟨Z2993,(R Z7696 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4135,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1487 93),Z5071,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z6418,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3103 u108 108)⟩,⟨⟨Z954,Z4414,Z954,Z954⟩,⟨(R u80 Z1651 80),Z5311,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2532 49),Z6680,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3422,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1031 84),Z4478,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1758,Z5474,Z1758,Z1758⟩,⟨(R u113 Z2603 113),Z6745,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3682,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4770 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1967,Z5974,Z1967,Z1967⟩,⟨(R u56 Z2843 56),(R Z7331 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z3979 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1406,(R (R Z4854 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u44 Z2199 44),Z6210,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3030,Z7743,Z3030,Z3030⟩⟩,⟨⟨(R u80 Z712 80),Z4203,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1507 29),(R Z5157 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z6522,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R Z4559 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R Z5559 u103 103),Z1830,Z1830⟩,⟨(R u84 Z2669 84),Z6857,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z271 u8 8),Z3758,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1317,(R (R Z4802 u8 8) u72 72),Z1317,Z1317⟩,⟨Z2031,Z6022,Z2031,Z2031⟩,⟨(R u113 Z2939 113),Z7520,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z525,(R (R Z4010 u8 8) u72 72),Z525,Z525⟩,⟨(R u76 Z1442 76),(R (R Z4873 u8 8) u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2254 44),Z6272,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3049,Z7810,Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4247,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1554 29),Z5221,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),Z6560,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,Z4662,Z1139,Z1139⟩,⟨Z1857,Z5690,Z1857,Z1857⟩,⟨(R u56 Z2745 56),(R Z6931 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z314,Z3803,Z314,Z314⟩,⟨Z1349,(R (R Z4819 u8 8) u72 72),Z1349,Z1349⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6080,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2979,(R Z7596 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4038 u8 8) u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u76 Z1458 76),(R (R Z4892 u8 8) u72 72),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2316 109),Z6380,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3080,(R Z7850 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R Z907 u20 20),Z4370,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1592 93),(R Z5269 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),Z6654,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3618,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1161,(R (R Z4751 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1940,Z5750,Z1940,Z1940⟩,⟨(R Z2786 u120 120),(R Z7127 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,(R (R Z4837 u8 8) u72 72),Z1376,Z1376⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨Z2997,Z7709,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4147,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1491 93),Z5096,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z6430,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z960 u20 20),Z4422,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5433,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6690,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4502,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1762 u97 97),Z5492,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6774,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R Z4774 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1972,Z5990,Z1972,Z1972⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7376 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z3990 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1410,(R (R Z4859 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2231,Z6222,Z2231,Z2231⟩,⟨Z3034,(R Z7758 u64 64),Z3034,Z3034⟩⟩,⟨⟨Z724,Z4215,Z724,Z724⟩,⟨(R u93 Z1527 93),Z5176,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),(R Z6532 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z4594,Z1095,Z1095⟩,⟨Z1834,Z5588,Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z6862 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨Z1327,(R (R Z4806 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u56 Z2036 56),(R Z6028 u64 64),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2953,Z7540,Z2953,Z2953⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4015 u8 8) u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1446,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1446,Z1446⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6280,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3054,(R Z7817 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4318,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1564 29),Z5234,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R Z6567 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3581,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),Z4670,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z5710,Z1871,Z1871⟩,⟨Z2754,(R Z6991 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z320,Z3830,Z320,Z320⟩,⟨Z1353,(R (R Z4824 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u109 Z2110 109),Z6090,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2985,(R Z7611 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z555,(R (R Z4045 u8 8) u72 72),Z555,Z555⟩,⟨(R u29 Z1472 29),(R (R Z4897 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),Z6390,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3087⟩,⟨⟨(R u84 Z923 84),Z4382,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1604,(R Z5291 u103 103),Z1604,Z1604⟩,⟨(R u49 Z2524 49),Z6662,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3319⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3633,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1187,(R (R Z4756 u8 8) u72 72),Z1187,Z1187⟩,⟨(R Z1948 u46 46),Z5773,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2796 56),(R Z7151 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1383,Z1383⟩,⟨Z2179,Z6156,Z2179,Z2179⟩,⟨Z3006,Z7719,Z3006,Z3006⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4162,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),Z5108,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),Z6438,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z970 84),Z4435,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1734,Z5442,Z1734,Z1734⟩,⟨(R u113 Z2556 113),(R Z6698 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1017 84),Z4458,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1750,Z5454,Z1750,Z1750⟩,⟨(R u49 Z2577 49),(R Z6708 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3665,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1195 u88 88),(R (R Z4761 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1956,Z5850,Z1956,Z1956⟩,⟨(R (R Z2834 u103 103) u120 120),Z7249,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z466,Z3881,Z466,Z466⟩,⟨Z1394,(R (R Z4847 u8 8) u72 72),Z1394,Z1394⟩,⟨(R Z2184 u108 108),Z6178,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3020,Z7725,Z3020,Z3020⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4186,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,Z5137,Z1500,Z1500⟩,⟨(R u45 Z2385 45),(R Z6446 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),Z4519,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z5521,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2628,Z6813,Z2628,Z2628⟩⟩,⟨⟨Z244,Z3732,Z244,Z244⟩,⟨(R u93 Z1292 93),(R (R Z4779 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1987,Z6008,Z1987,Z1987⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7394 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z502,(R (R Z3999 u8 8) u72 72),Z502,Z502⟩,⟨Z1417,(R (R Z4865 u8 8) u72 72),Z1417,Z1417⟩,⟨(R u44 Z2243 44),Z6244,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3042,(R Z7768 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z755 80),Z4226,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1532 93),Z5208,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6546,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1107 24),(R Z4623 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u99 Z1845 99),(R Z5655 u103 103),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2719 113),Z6875,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3774,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1337,(R (R Z4812 u8 8) u72 72),Z1337,Z1337⟩,⟨(R u56 Z2047 56),Z6046,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2965,(R Z7545 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4023 u8 8) u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u76 Z1451 76),(R (R Z4883 u8 8) u72 72),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2305 45),Z6350,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u44 Z3062 44),Z7840,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4347,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),Z5257,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),Z6612,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z4706,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R Z5726 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,(R Z7026 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z347 u72 72),Z3854,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1358,(R (R Z4829 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z6106,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2990,Z7630,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4130,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1484 93),Z5059,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6408,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3099 u108 108)⟩,⟨⟨Z934,Z4402,Z934,Z934⟩,⟨(R u80 Z1642 80),Z5302,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2529 49),Z6674,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1025 84),Z4467,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1755,Z5463,Z1755,Z1755⟩,⟨(R u49 Z2590 49),Z6726,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3675,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1199 u88 88),(R (R Z4766 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,Z5958,Z1962,Z1962⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7291 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z483 u12 12),Z3885,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1402,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1402,Z1402⟩,⟨(R Z2188 u108 108),Z6194,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3026,(R Z7731 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4198,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1504 29),Z5154,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z6512,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z4547,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z5543 u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u84 Z2663 84),Z6842,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z265,Z3739,Z265,Z265⟩,⟨Z1307,(R (R Z4799 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2001,Z6016,Z2001,Z2001⟩,⟨(R u113 Z2928 113),Z7493,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z510,(R (R Z4006 u8 8) u72 72),Z510,Z510⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z4869 u8 8) u72 72),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u44 Z2248 44),Z6262,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3046,Z7806,Z3046,Z3046⟩⟩,⟨⟨(R u80 Z807 80),Z4242,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1536 93),Z5215,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2481 80),Z6554,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,(R Z4643 u103 103),Z1127,Z1127⟩,⟨(R u99 Z1851 99),Z5666,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2734,(R Z6882 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z298,Z3797,Z298,Z298⟩,⟨Z1344,(R (R Z4816 u8 8) u72 72),Z1344,Z1344⟩,⟨(R (R Z2078 u72 72) u103 103),Z6062,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2975,(R Z7587 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4029 u8 8) u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u76 Z1455 76),(R (R Z4888 u8 8) u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2313 109),Z6371,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 Z3072 44),Z7846,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z883,Z4362,Z883,Z883⟩,⟨(R u93 Z1583 93),Z5261,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2514 113),Z6624,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1155 24),Z4727,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1924,Z5736,Z1924,Z1924⟩,⟨(R Z2782 u120 120),Z7087,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3860,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1368,(R (R Z4833 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u44 Z2150 44),Z6126,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2994,Z7706,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4139,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1488 93),Z5072,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6420,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3104 u108 108)⟩,⟨⟨(R Z957 u20 20),Z4415,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1654 u88 88),Z5422,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),Z6682,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3424,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1035 84),Z4479,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1759 u97 97),Z5478,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6747 u64 64),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3684,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4771 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1968,Z5978,Z1968,Z1968⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7352 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z491,(R (R Z3982 u8 8) u72 72),Z491,Z491⟩,⟨Z1407,(R (R Z4856 u8 8) u72 72),Z1407,Z1407⟩,⟨(R Z2215 u35 35),Z6212,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3031,Z7744,Z3031,Z3031⟩⟩,⟨⟨Z714,Z4206,Z714,Z714⟩,⟨(R u29 Z1508 29),(R Z5165 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z6525,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z4583,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,(R Z5560 u103 103),Z1831,Z1831⟩,⟨(R u84 Z2670 84),Z6858,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z273 u8 8),Z3759,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1321,(R (R Z4803 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2032,Z6024,Z2032,Z2032⟩,⟨Z2942,(R Z7521 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z529,(R (R Z4011 u8 8) u72 72),Z529,Z529⟩,⟨Z1443,(R (R Z4874 u8 8) u72 72),Z1443,Z1443⟩,⟨(R u44 Z2256 44),Z6274,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3050,(R Z7811 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4250,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1555 29),Z5226,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),Z6562,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3261⟩⟩,⟨⟨⟨Z87,Z3566,Z87,Z87⟩,⟨Z1140,Z4663,Z1140,Z1140⟩,⟨Z1860,Z5691,Z1860,Z1860⟩,⟨(R u56 Z2748 56),Z6951,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z315,Z3823,Z315,Z315⟩,⟨Z1350,(R (R Z4820 u8 8) u72 72),Z1350,Z1350⟩,⟨(R (R Z2082 u72 72) u120 120),Z6082,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2982,Z7606,Z2982,Z2982⟩⟩,⟨⟨Z550,(R (R Z4039 u8 8) u72 72),Z550,Z550⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z4893 u8 8) u72 72),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2317 109),Z6382,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3082,(R Z7851 u64 64),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z920 84),Z4374,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1593 93),Z5270,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6656,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3619,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1164,(R (R Z4753 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1943,Z5752,Z1943,Z1943⟩,⟨Z2787,Z7129,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R (R Z4838 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2170,Z6148,Z2170,Z2170⟩,⟨Z2998,Z7710,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z605 76),Z4151,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1492 93),Z5100,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z6432,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u84 Z967 84),Z4423,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1712,Z5434,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6692,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1039 84),Z4503,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1763 u97 97),Z5493,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2614 113),(R Z6778 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3725,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R (R Z4775 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z5992,Z1973,Z1973⟩,⟨(R u56 Z2852 56),Z7383,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z3991 u8 8) u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1411,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1411,Z1411⟩,⟨(R u99 Z2232 99),Z6226,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3035,Z7760,Z3035,Z3035⟩⟩,⟨⟨(R Z746 u16 16),Z4218,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),Z5177,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z6537,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1096 24),Z4599,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u44 Z1835 44),Z5606,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2705,Z6869,Z2705,Z2705⟩⟩,⟨⟨Z290,Z3764,Z290,Z290⟩,⟨Z1329,(R (R Z4807 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u56 Z2038 56),Z6030,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2958,Z7541,Z2958,Z2958⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4017 u8 8) u72 72) u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6284,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u44 Z3055 44),Z7833,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4322,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z5237,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),(R Z6568 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3582,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),Z4671,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1873 45),Z5712,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2768,Z6993,Z2768,Z2768⟩⟩,⟨⟨(R Z321 u8 8),Z3843,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1354,(R (R Z4825 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u109 Z2115 109),Z6094,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2986,Z7618,Z2986,Z2986⟩⟩,⟨⟨Z556,(R (R Z4046 u8 8) u72 72),Z556,Z556⟩,⟨(R u29 Z1473 29),(R (R Z4901 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z6394,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3089⟩,⟨⟨(R u84 Z924 84),Z4383,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1606,Z5292,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z6664,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3320⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3635,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1190,(R (R Z4757 u8 8) u72 72),Z1190,Z1190⟩,⟨(R Z1950 u46 46),Z5776,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2797 56),Z7165,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z452 65),Z3877,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1386,(R (R Z4842 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2180,Z6158,Z2180,Z2180⟩,⟨Z3009,Z7720,Z3009,Z3009⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4163,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z5114,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2381,Z6440,Z2381,Z2381⟩,Z3158⟩,⟨⟨(R u84 Z971 84),(R Z4439 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R Z6700 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1018 84),Z4462,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1751,Z5455,Z1751,Z1751⟩,⟨(R u49 Z2579 49),(R Z6710 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3670,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1196 u88 88),(R (R Z4762 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,Z5851,Z1957,Z1957⟩,⟨(R Z2835 u120 120),(R Z7271 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z476,Z3882,Z476,Z476⟩,⟨Z1395,(R (R Z4848 u8 8) u72 72),Z1395,Z1395⟩,⟨(R Z2185 u108 108),Z6182,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3021,(R Z7726 u64 64),Z3021,Z3021⟩⟩,⟨⟨Z671,Z4187,Z671,Z671⟩,⟨(R u29 Z1501 29),Z5141,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R Z6448 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3196⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3460,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u29 Z1056 29),(R Z4523 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z5522,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u56 Z2645 56),(R Z6817 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u93 Z1293 93),(R (R Z4781 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1998 u35 35),Z6010,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u49 Z2895 49),(R Z7396 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z503,(R (R Z4002 u8 8) u72 72),Z503,Z503⟩,⟨Z1420,(R (R Z4866 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u44 Z2244 44),Z6252,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3043,Z7803,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z758 80),Z4227,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1533 93),Z5210,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2470 80),Z6548,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1108 24),(R Z4627 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u99 Z1847 99),Z5656,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2720 113),Z6876,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3787,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1341,(R (R Z4813 u8 8) u72 72),Z1341,Z1341⟩,⟨(R Z2052 u8 8),Z6048,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2967,(R Z7556 u64 64),Z2967,Z2967⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4025 u8 8) u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1452,(R (R Z4884 u8 8) u72 72),Z1452,Z1452⟩,⟨(R u45 Z2306 45),Z6358,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u44 Z3066 44),(R Z7841 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4350,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z5258,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6614,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1149 24),Z4722,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z1906 109),(R Z5729 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z7029,Z2779,Z2779⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3855,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1359,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1359,Z1359⟩,⟨(R Z2133 u97 97),Z6108,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2991,(R Z7631 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z593 76),Z4131,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1485 93),Z5063,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6410,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3101 u108 108)⟩,⟨⟨Z936,Z4410,Z936,Z936⟩,⟨(R u80 Z1644 80),Z5306,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2530 49),Z6676,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1029 84),Z4471,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1756,Z5464,Z1756,Z1756⟩,⟨(R Z2600 u35 35),Z6734,(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3677,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1200,(R (R Z4767 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1963,Z5962,Z1963,Z1963⟩,⟨(R Z2839 u103 103),Z7312,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z486 76),Z3886,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1403,(R (R Z4852 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2189,Z6196,Z2189,Z2189⟩,⟨Z3028,(R Z7732 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4199,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1505 29),Z5155,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2396 45),Z6514,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z4551,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z5544,Z1818,Z1818⟩,⟨(R u84 Z2664 84),Z6843,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z267,Z3741,Z267,Z267⟩,⟨Z1311,(R (R Z4800 u8 8) u72 72),Z1311,Z1311⟩,⟨(R Z2002 u35 35),Z6018,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u113 Z2933 113),(R Z7500 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,(R (R Z4007 u8 8) u72 72),Z512,Z512⟩,⟨Z1440,(R (R Z4870 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u44 Z2250 44),Z6264,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3047,(R Z7807 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4243,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1552,Z5219,Z1552,Z1552⟩,⟨(R Z2482 u108 108),Z6556,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R Z4647 u103 103),Z1128,Z1128⟩,⟨(R u99 Z1854 99),Z5669,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u56 Z2736 56),(R Z6883 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z299 u72 72),Z3799,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1347,(R (R Z4817 u8 8) u72 72),Z1347,Z1347⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6070,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2976,Z7589,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4030 u8 8) u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u84 (R u76 Z1456 76) 84),(R (R Z4889 u8 8) u72 72),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2314 109),Z6372,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3074 u64 64),(R Z7848 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4366,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1590 93),Z5262,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z6626 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3313⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3615,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1158 24),Z4730,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1936,Z5737,Z1936,Z1936⟩,⟨(R Z2783 u120 120),Z7099,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z3861,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1369,(R (R Z4835 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u44 Z2151 44),Z6130,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2995,Z7707,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z599 76),Z4142,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1489 93),Z5093,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6426,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z958 u20 20),Z4418,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5424,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),Z6684,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4486,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1760 u97 97),Z5479,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2605 113),Z6759,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3688,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4772 u8 8) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1969,Z5980,Z1969,Z1969⟩,⟨(R u56 Z2846 56),Z7357,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z495,(R (R Z3983 u8 8) u72 72),Z495,Z495⟩,⟨Z1408,(R (R Z4857 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u99 Z2229 99),Z6214,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3032,(R Z7747 u64 64),Z3032,Z3032⟩⟩,⟨⟨Z715,Z4207,Z715,Z715⟩,⟨(R u29 Z1509 29),(R Z5169 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),Z6528,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),Z4587,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1832 44),Z5574,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2674 84),Z6859,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z281,Z3761,Z281,Z281⟩,⟨Z1322,(R (R Z4804 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u56 Z2033 56),(R Z6026 u64 64),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2946,Z7523,Z2946,Z2946⟩⟩,⟨⟨Z530,(R (R Z4013 u8 8) u72 72),Z530,Z530⟩,⟨(R u84 Z1444 84),(R (R Z4875 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2259 44),Z6276,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3051,(R Z7814 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z819 80),Z4251,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1556 29),(R Z5227 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),Z6564,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3263⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨Z1141,Z4666,Z1141,Z1141⟩,⟨Z1863,Z5695,Z1863,Z1863⟩,⟨(R u56 Z2749 56),(R Z6958 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z317,Z3826,Z317,Z317⟩,⟨Z1351,(R (R Z4821 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2083,Z6084,Z2083,Z2083⟩,⟨Z2983,Z7607,Z2983,Z2983⟩⟩,⟨⟨Z551,(R (R Z4042 u8 8) u72 72),Z551,Z551⟩,⟨(R u29 Z1468 29),(R (R Z4895 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6384,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3083,(R Z7852 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u84 Z921 84),Z4379,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1594 93),Z5275,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z6658,Z2522,Z2522⟩,Z3317⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨Z1167,(R (R Z4754 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z1945 u46 46),(R Z5765 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2789 56),(R Z7136 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R (R Z4839 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2171,Z6150,Z2171,Z2171⟩,⟨Z2999,(R Z7711 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4155,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1493 93),Z5103,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z6434,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u84 Z968 84),Z4427,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1723,Z5436,Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z6694,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4506,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u99 Z1799 99),Z5498,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6798,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3726,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5998,Z1974,Z1974⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7387 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z3994 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1412,(R (R Z4861 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u99 Z2233 99),(R Z6231 u64 64),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3037,Z7761,Z3037,Z3037⟩⟩,⟨⟨(R Z747 u16 16),Z4219,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),Z5190,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2424 109),Z6538,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z61,Z3498,Z61,Z61⟩,⟨(R u24 Z1099 24),Z4615,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u44 Z1836 44),Z5614,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2708 113),Z6870,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z3767,Z291,Z291⟩,⟨Z1330,(R (R Z4808 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2041,Z6034,Z2041,Z2041⟩,⟨Z2959,Z7542,Z2959,Z2959⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4019 u8 8) u72 72) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u84 Z1448 84),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6288,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3056,Z7834,Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4338 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5238,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z6606,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3585,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),Z4683,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1879 45),Z5714,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2769,Z7010,Z2769,Z2769⟩⟩,⟨⟨(R Z323 u8 8),Z3847,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1355,(R (R Z4826 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u109 Z2116 109),(R Z6098 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2987,(R Z7622 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z557,(R (R Z4047 u8 8) u72 72),Z557,Z557⟩,⟨(R u29 Z1476 29),(R (R Z4902 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),(R Z6397 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3091⟩,⟨⟨Z926,Z4386,Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),Z5295,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6668,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3321⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3637,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1191,(R (R Z4758 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1951,Z5788,Z1951,Z1951⟩,⟨Z2807,(R Z7169 u64 64),Z2807,Z2807⟩⟩,⟨⟨Z455,Z3878,Z455,Z455⟩,⟨Z1388,(R (R Z4843 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2181,Z6162,Z2181,Z2181⟩,⟨Z3012,Z7721,Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4167,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z5126,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z6442,Z2382,Z2382⟩,(R Z3180 u64 64)⟩,⟨⟨Z979,Z4442,Z979,Z979⟩,⟨Z1736,Z5445,Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z6702,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3382,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1019 84),Z4463,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1752,Z5457,Z1752,Z1752⟩,⟨(R u49 Z2586 49),(R Z6712 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3671,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1197 u88 88),(R (R Z4763 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,Z5861,Z1960,Z1960⟩,⟨(R (R Z2836 u103 103) u120 120),Z7278,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z477,Z3883,Z477,Z477⟩,⟨Z1400,(R (R Z4849 u8 8) u72 72),Z1400,Z1400⟩,⟨(R Z2186 u108 108),Z6184,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3022,(R Z7729 u64 64),Z3022,Z3022⟩⟩,⟨⟨(R Z692 u16 16),Z4194,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1502 29),Z5146,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2393 45),Z6494,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3198⟩⟩,⟨⟨⟨Z35,Z3462,Z35,Z35⟩,⟨(R u29 Z1057 29),Z4531,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z5524 u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R Z2652 u20 20),(R Z6838 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z255,Z3735,Z255,Z255⟩,⟨(R u93 Z1299 93),(R (R Z4782 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1999 u35 35),Z6012,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u113 Z2921 113),(R Z7397 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z504,(R (R Z4003 u8 8) u72 72),Z504,Z504⟩,⟨Z1426,(R (R Z4867 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u44 Z2245 44),Z6254,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3044,Z7804,Z3044,Z3044⟩⟩,⟨⟨Z776,Z4231,Z776,Z776⟩,⟨(R u93 Z1534 93),Z5211,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2471 80),Z6550,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1111 24),(R Z4638 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u99 Z1848 99),Z5660,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2726 113),(R Z6877 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3793,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1342,(R (R Z4814 u8 8) u72 72),Z1342,Z1342⟩,⟨Z2067,Z6050,Z2067,Z2067⟩,⟨Z2970,Z7559,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4026 u8 8) u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z4886 u8 8) u72 72),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2310 45),Z6362,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3067,(R Z7842 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4358,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z5259,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6616,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3306⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3596,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1151 24),Z4723,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z1917 109),(R Z5730 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,(R Z7035 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3856,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,(R (R Z4831 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨Z2992,Z7689,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z594 76),Z4134,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1486 93),Z5070,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6412,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3102 u108 108)⟩,⟨⟨Z953,Z4411,Z953,Z953⟩,⟨(R u80 Z1648 80),Z5310,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2531 49),Z6678,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3329⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1030 84),Z4474,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1757,Z5466,Z1757,Z1757⟩,⟨(R u113 Z2602 113),Z6743,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z3680,Z194,Z194⟩,⟨(R u24 Z1203 24),(R (R Z4769 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1966,Z5966,Z1966,Z1966⟩,⟨(R u56 Z2841 56),(R Z7319 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z3978 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1404,(R (R Z4853 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u44 Z2193 44),Z6202,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3029,Z7742,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z708 80),Z4202,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),Z5156,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),Z6520,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z4555,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1829 44),Z5548,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2668,(R Z6847 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R Z270 u8 8),Z3756,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1316,(R (R Z4801 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨(R u113 Z2934 113),Z7514,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z524,(R (R Z4009 u8 8) u72 72),Z524,Z524⟩,⟨(R u84 Z1441 84),(R (R Z4871 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2253 44),Z6270,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3048,Z7808,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4246,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1553,Z5220,Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z6558,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1131,Z4651,Z1131,Z1131⟩,⟨Z1856,Z5679,Z1856,Z1856⟩,⟨Z2742,Z6903,Z2742,Z2742⟩⟩,⟨⟨Z300,Z3800,Z300,Z300⟩,⟨Z1348,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1348,Z1348⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6078,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2978,Z7592,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4031 u8 8) u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u84 Z1457 84),(R (R Z4891 u8 8) u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2315 109),Z6378,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3079,Z7849,Z3079,Z3079⟩⟩,⟨⟨(R Z906 u20 20),Z4367,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1591 93),Z5267,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),(R Z6628 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,Z4731,Z1160,Z1160⟩,⟨Z1937,Z5741,Z1937,Z1937⟩,⟨(R Z2784 u120 120),(R Z7106 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨Z1370,(R (R Z4836 u8 8) u72 72),Z1370,Z1370⟩,⟨(R u44 Z2152 44),Z6138,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2996,Z7708,Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4143,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1490 93),Z5095,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6428,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z959 u20 20),Z4419,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5432,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6688 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4494,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1761 u97 97),(R Z5487 u103 103),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2612 113),(R Z6763 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3691,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R Z4773 u8 8) u72 72),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z1971,Z5986,Z1971,Z1971⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7361 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z3989 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1409,(R (R Z4858 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u99 Z2230 99),Z6218,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3033,Z7754,Z3033,Z3033⟩⟩,⟨⟨Z722,Z4211,Z722,Z722⟩,⟨(R u29 Z1510 29),(R Z5170 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2412 109),(R Z6530 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1091,(R Z4591 u103 103),Z1091,Z1091⟩,⟨(R u44 Z1833 44),Z5585,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2675 u120 120),Z6860,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z282,Z3762,Z282,Z282⟩,⟨Z1323,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1323,Z1323⟩,⟨Z2035,(R Z6027 u64 64),Z2035,Z2035⟩,⟨Z2949,(R Z7530 u64 64),Z2949,Z2949⟩⟩,⟨⟨Z531,(R (R Z4014 u8 8) u72 72),Z531,Z531⟩,⟨(R u76 Z1445 76),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6278,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3052,(R Z7816 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4314,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1557 29),Z5233,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),(R Z6566 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),Z4667,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1870 u108 108),(R Z5709 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2750 56),(R Z6970 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z318,Z3829,Z318,Z318⟩,⟨Z1352,(R (R Z4823 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z6086,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2984,Z7608,Z2984,Z2984⟩⟩,⟨⟨Z554,(R (R Z4043 u8 8) u72 72),Z554,Z554⟩,⟨(R u29 Z1469 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6386,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3085⟩,⟨⟨(R u84 Z922 84),Z4381,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1595 93),(R Z5289 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2523 49),Z6660,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3318⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3632,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1186,(R (R Z4755 u8 8) u72 72),Z1186,Z1186⟩,⟨(R Z1946 u46 46),Z5771,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 Z2795 56),Z7148,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R (R Z4840 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2172,Z6154,Z2172,Z2172⟩,⟨Z3005,Z7718,Z3005,Z3005⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4159 u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1494 93),(R Z5107 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),Z6436,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z969 84),Z4430,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1733,Z5441,Z1733,Z1733⟩,⟨(R u113 Z2555 113),Z6696,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4507,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u99 Z1800 99),Z5506,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2616 113),Z6801,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3729,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R (R Z4777 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z6000,Z1975,Z1975⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7390,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z3995 u8 8) u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1413,(R (R Z4862 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u99 Z2235 99),(R Z6232 u64 64),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3038,(R Z7762 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R Z748 u16 16),(R Z4222 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1530 93),Z5191,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2433 u103 103),Z6539,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,Z4618,Z1101,Z1101⟩,⟨Z1837,Z5616,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z6873 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3769,Z292,Z292⟩,⟨Z1332,(R (R Z4810 u8 8) u72 72),Z1332,Z1332⟩,⟨(R u56 Z2042 56),Z6035,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2962,Z7543,Z2962,Z2962⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4021 u8 8) u72 72),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u76 Z1449 76),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2303 45),(R Z6290 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u44 Z3060 44),Z7835,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4341,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),Z5241,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z6608,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3586,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,Z4687,Z1146,Z1146⟩,⟨(R u45 Z1886 45),Z5715,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2770,Z7011,Z2770,Z2770⟩⟩,⟨⟨Z340,Z3849,Z340,Z340⟩,⟨Z1356,(R (R Z4827 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u109 Z2121 109),(R Z6100 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2988,Z7625,Z2988,Z2988⟩⟩,⟨⟨Z558,Z4122,Z558,Z558⟩,⟨(R u29 Z1477 29),(R (R Z4903 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z6398 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3093⟩,⟨⟨Z927,(R Z4391 u103 103),Z927,Z927⟩,⟨(R u80 Z1638 80),Z5297,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2527 49),(R Z6670 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3323⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3639,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1192,(R (R Z4759 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1953,(R Z5827 u103 103),Z1953,Z1953⟩,⟨Z2828,(R Z7187 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨Z1390,(R (R Z4844 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2182,(R Z6166 u64 64),Z2182,Z2182⟩,⟨Z3017,(R Z7722 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4179,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),Z5135,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z6444,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z980,Z4447,Z980,Z980⟩,⟨Z1737,Z5447,Z1737,Z1737⟩,⟨Z2575,(R Z6706 u64 64),Z2575,Z2575⟩,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41090 ok41090)
