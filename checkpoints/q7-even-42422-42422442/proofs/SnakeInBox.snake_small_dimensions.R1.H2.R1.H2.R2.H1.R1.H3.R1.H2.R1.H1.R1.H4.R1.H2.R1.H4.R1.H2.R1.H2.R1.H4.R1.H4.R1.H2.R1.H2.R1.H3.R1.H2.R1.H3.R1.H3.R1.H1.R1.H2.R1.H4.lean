import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s19741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954875282731991116) (lf 57349) (lf 57349)) (node (lf 135802102669479) (lf 1130537660177088582) (lf 135802102669479) (lf 135802102669479)) (lf 843877) (lf 3244303)) (node (node (lf 13490004101) (lf 138552156323916) (lf 13490004101) (lf 13490004101)) (node (lf 97926681115943860034904130) (lf 9076861010750892507148) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1117020816129425608) (lf 3285391)) (node (node (lf 14429905047) (lf 140746616168456) (lf 14429905047) (lf 14429905047)) (node (lf 15772262603) (lf 8781587035567761784900) (lf 15772262603) (lf 15772262603)) (lf 112434676557187077582389332) (lf 954862087988478004)) (node (node (lf 7046733833) (lf 1044925283906158628) (lf 7046733833) (lf 7046733833)) (lf 1098995421161226388) (lf 141303956185273) (lf 117660831187030))) (node (node (node (lf 7158066364012550996100) (lf 17047076990) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416639157) (lf 1062977065811017832) (lf 12416639157) (lf 12416639157)) (lf 1892515) (lf 3227941)) (node (node (lf 1171471) (lf 139652339056726) (lf 1171471) (lf 1171471)) (node (lf 56630151012359) (lf 7674728322658879438870) (lf 56630151012359) (lf 56630151012359)) (lf 139104127639725) (lf 3416479)) (node (node (lf 1279055281468424212) (lf 1062934733606715404) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 114912724033677) (lf 9076861048134287851600) (lf 114912724033677) (lf 114912724033677)) (lf 9298276040563618513108) (lf 14362001475)) (node (node (lf 846771849111306380) (lf 1044926383417786406) (lf 846771849111306380) (lf 846771849111306380)) (lf 999917328870719638) (lf 1711436586065690684) (lf 13690830876))) (node (node (node (lf 11074183301) (lf 12080382004) (lf 11074183301) (lf 11074183301)) (node (lf 2056383) (lf 1130538762775740532) (lf 2056383) (lf 2056383)) (lf 16443580645) (lf 3260741)) (node (node (lf 1712269) (lf 9371909876321398472788) (lf 1712269) (lf 1712269)) (node (lf 57729259987013) (lf 8707800041680603316260) (lf 57729259987013) (lf 57729259987013)) (lf 140203773485231) (lf 109964249595932)) (node (node (lf 125906229502117) (lf 747682760227078164) (lf 125906229502117) (lf 125906229502117)) (lf 1712209) (lf 140204444672231) (lf 954873085252239432)) (node (node (lf 16308936883) (lf 1130531062167699512) (lf 16308936883) (lf 16308936883)) (lf 12765696389844098957338) (lf 9445881521099197104318) (lf 13422362654))) (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (node (lf 4228309023) (lf 1153022668803866632) (lf 4228309023) (lf 4228309023)) (lf 16040927463) (lf 3211609)) (node (node (lf 12147925125) (lf 1130511267736879112) (lf 12147925125) (lf 12147925125)) (node (lf 128106595147973) (lf 7305793459875714990136) (lf 128106595147973) (lf 128106595147973)) (lf 1657385143260479568) (lf 112163273670732)) (node (node (lf 8486322024707295297670) (lf 1130494776001740822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16309215443) (lf 2039929) (lf 116561319460942)) (node (node (lf 6936804533563976614036) (lf 1062957274601717828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14832804045) (lf 3326211) (lf 954862088592457780)))) (node (node (node (node (lf 155655) (lf 1117010366875762774) (lf 155655) (lf 155655)) (node (lf 7010591510958326464662) (lf 1044949473161969744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 843811) (lf 3211543)) (node (node (lf 9597722763) (lf 786510) (lf 9597722763) (lf 9597722763)) (node (lf 97926681115943859833552900) (lf 9076861011850404134926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 136355080093896) (lf 3309941)) (node (node (lf 1515671) (lf 698139315498287116) (lf 1515671) (lf 1515671)) (node (lf 1679437) (lf 9076861041537218084932) (lf 1679437) (lf 1679437)) (lf 136905641320629) (lf 13422362659)) (node (node (lf 7046897673) (lf 1107975678689460260) (lf 7046897673) (lf 7046897673)) (lf 5839151175) (lf 1121531563521933496) (lf 1135043453861691459))) (node (node (node (lf 2483101701) (lf 954875282866208844) (lf 2483101701) (lf 2483101701)) (node (lf 136351858475188) (lf 1099005862830047336) (lf 136351858475188) (lf 136351858475188)) (lf 1990851) (lf 3244331)) (node (node (lf 1216014781350232070) (lf 138555109113976) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 98531217821732469624815622) (lf 8560036937906308562980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 130307497500845) (lf 3539325)) (node (node (lf 10551960982613777399830) (lf 140747891376140) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8117504253868195217548) (lf 1153052362060709992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298262528114529304756) (lf 786499)) (node (node (lf 1062952877763625100) (lf 1130534359494672422) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 9076798001593970114710) (lf 9445872513900345000124) (lf 786460))) (node (node (node (lf 1105927) (lf 7527172400960118521908) (lf 1105927) (lf 1105927)) (node (lf 1400987) (lf 140754334695542) (lf 1400987) (lf 1400987)) (lf 15906676933) (lf 3211591)) (node (node (lf 1543675923) (lf 698134917183275016) (lf 1543675923) (lf 1543675923)) (node (lf 7047028807) (lf 1153049058962374692) (lf 7047028807) (lf 7047028807)) (lf 139654017663150) (lf 112163272884254)) (node (node (lf 1026915284114751620) (lf 936833944576983060) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6510223439) (lf 136905775440055) (lf 1117002671837872200)) (node (node (lf 1482805) (lf 1130534360702631992) (lf 1482805) (lf 1482805)) (lf 2056413) (lf 141304291885304) (lf 786462))) (node (node (node (lf 11208351879) (lf 112163608428616) (lf 11208351879) (lf 11208351879)) (node (lf 17114325175) (lf 9076680864566774104072) (lf 17114325175) (lf 17114325175)) (lf 16577847527) (lf 3391835)) (node (node (lf 954862087049461892) (lf 1130517864806744072) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 128106595147913) (lf 1153035866164822072) (lf 128106595147913) (lf 128106595147913)) (lf 16443662515) (lf 13087637600)) (node (node (lf 7046750245) (lf 1044920335768289302) (lf 7046750245) (lf 7046750245)) (lf 64327135158293) (lf 8121147449) (lf 136352529055822)) (node (node (lf 9002857884217955877012) (lf 1130537660042870852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1826911) (lf 3514795) (lf 13691617356)))) (node (node (node (node (lf 1204357) (lf 13423198280) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651826838) (lf 1071971070926241872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892581) (lf 3440925)) (node (node (lf 42333143932933) (lf 117661971955796) (lf 42333143932933) (lf 42333143932933)) (node (lf 125908377247941) (lf 1153029266679037972) (lf 125908377247941) (lf 125908377247941)) (lf 15906726091) (lf 3309943)) (node (node (lf 12416360585) (lf 828747552983023628) (lf 12416360585) (lf 12416360585)) (node (lf 59928820162573) (lf 1153035867104346182) (lf 59928820162573) (lf 59928820162573)) (lf 139104933028053) (lf 13690830915)) (node (node (lf 11611234443) (lf 828753601303609382) (lf 11611234443) (lf 11611234443)) (lf 7986667543) (lf 1040507) (lf 245788))) (node (node (node (lf 4630683653) (lf 963886880167477332) (lf 4630683653) (lf 4630683653)) (node (lf 1564861) (lf 140754334580840) (lf 1564861) (lf 1564861)) (lf 7047258181) (lf 3424567)) (node (node (lf 9597722761) (lf 9150503904843137646664) (lf 9597722761) (lf 9597722761)) (node (lf 1035945575462789314) (lf 1153022670682914852) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1067481769849749676) (lf 3441023)) (node (node (lf 352291) (lf 882790748645785614) (lf 352291) (lf 352291)) (node (lf 8707854109071898083468) (lf 1153055660998295662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69827109511223) (lf 16912769148)) (node (node (lf 1071952929991475342) (lf 140754334040102) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 8120967255) (lf 14093884496544902529118) (lf 918844280247222300))) (node (node (node (lf 4764803079) (lf 954862083492184116) (lf 4764803079) (lf 4764803079)) (node (lf 1548349) (lf 7305649318299359805448) (lf 1548349) (lf 1548349)) (lf 15369543845) (lf 3391821)) (node (node (lf 7748434236364146507923) (lf 698140414741495816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 44535120437257) (lf 1153055656032239652) (lf 44535120437257) (lf 44535120437257)) (lf 909421) (lf 136352529055774)) (node (node (lf 10847144912192639614982) (lf 1062934734143586324) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 6510223433) (lf 140204310323415) (lf 954875284275494988)) (node (node (lf 64325255864341) (lf 140749837393976) (lf 64325255864341) (lf 64325255864341)) (lf 2056415) (lf 3162371) (lf 136347495546910))) (node (node (node (lf 13356032135) (lf 13422559304) (lf 13356032135) (lf 13356032135)) (node (lf 581699) (lf 1153030365385375752) (lf 581699) (lf 581699)) (lf 16577781927) (lf 3375457)) (node (node (lf 47832447049751) (lf 1130533257969762312) (lf 47832447049751) (lf 47832447049751)) (node (lf 128107132035209) (lf 1153052358839484472) (lf 128107132035209) (lf 128107132035209)) (lf 68727597867123) (lf 109962841055304)) (node (node (lf 3825524745) (lf 1130538756467507222) (lf 3825524745) (lf 3825524745)) (lf 64327135043605) (lf 13872496543863466164280) (lf 139651063988302)) (node (node (lf 65424767508503) (lf 140754334285892) (lf 65424767508503) (lf 65424767508503)) (lf 6510338079) (lf 3227913) (lf 1409120)))) (node (node (node (node (lf 1597575) (lf 14362722390) (lf 1597575) (lf 1597575)) (node (lf 66524279136309) (lf 1107999867945271376) (lf 66524279136309) (lf 66524279136309)) (lf 1876131) (lf 3359007)) (node (node (lf 11610988677) (lf 139652204838996) (lf 11610988677) (lf 11610988677)) (node (lf 8412670170696942895236) (lf 7674584207470803320854) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8389501035) (lf 3187075)) (node (node (lf 253979) (lf 936833944040112140) (lf 253979) (lf 253979)) (node (lf 12249124497688531386380) (lf 1153055658313941062) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 136905641074869) (lf 1597518)) (node (node (lf 130303739125925) (lf 891803996086911014) (lf 130303739125925) (lf 130303739125925)) (lf 135804116164807) (lf 2056427) (lf 1425436))) (node (node (node (lf 13221568645) (lf 112162266251316) (lf 13221568645) (lf 13221568645)) (node (lf 2056381) (lf 1108015261108060268) (lf 2056381) (lf 2056381)) (lf 7852564549) (lf 3547567)) (node (node (lf 14026924169) (lf 1117002666804510792) (lf 14026924169) (lf 14026924169)) (node (lf 1035945575395639430) (lf 7674737337554715590692) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8523735147) (lf 116561319460899)) (node (node (lf 1466531) (lf 1130531059349127182) (lf 1466531) (lf 1466531)) (lf 61028197523471) (lf 113038991888536552793096246) (lf 17046683715)) (node (node (lf 1466419) (lf 1130512370469748792) (lf 1466419) (lf 1466419)) (lf 8120967241) (lf 141304358953151) (lf 138550008840222))) (node (node (node (lf 2617434119) (lf 112162400469046) (lf 2617434119) (lf 2617434119)) (node (lf 12685058221) (lf 7231952413996934955016) (lf 12685058221) (lf 12685058221)) (lf 7449927751) (lf 3457359)) (node (node (lf 46732801187861) (lf 1130494775062216712) (lf 46732801187861) (lf 46732801187861)) (node (lf 5436416009) (lf 1153049059096592422) (lf 5436416009) (lf 5436416009)) (lf 7315726417) (lf 1409059)) (node (node (lf 819750800901554310) (lf 140747891441684) (lf 819750800901554310) (lf 819750800901554310)) (lf 102158438002440724053245970) (lf 9372063017957968363702) (lf 1135019264605519939)) (node (node (lf 101716973625493) (lf 936856485035114564) (lf 101716973625493) (lf 101716973625493)) (lf 1728667) (lf 3227907) (lf 116559910895700))) (node (node (node (lf 1122439) (lf 13690847308) (lf 1122439) (lf 1122439)) (node (lf 1630403) (lf 1153055654153191432) (lf 1630403) (lf 1630403)) (lf 991337) (lf 3514795)) (node (node (lf 12282159251) (lf 1130537656016338952) (lf 12282159251) (lf 12282159251)) (node (lf 1044945627757707400) (lf 8781541999571487998020) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68727597867061) (lf 116561320198228)) (node (node (lf 303113) (lf 1130504672546062372) (lf 303113) (lf 303113)) (lf 134704470204565) (lf 141303956299961) (lf 1135023662652096579)) (node (node (lf 93696104730989123407855638) (lf 1130531063107223622) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6375989279) (lf 3195149) (lf 918844286689706056))))) (node (node (node (node (node (lf 90117) (lf 112161729544268) (lf 90117) (lf 90117)) (node (lf 135802102669463) (lf 1130538759688732742) (lf 135802102669463) (lf 135802102669463)) (lf 942181) (lf 3195157)) (node (node (lf 1646729) (lf 139651667968076) (lf 1646729) (lf 1646729)) (node (lf 97926090784102505085681668) (lf 7674584203072756809742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136355080093924) (lf 3408241)) (node (node (lf 1237141) (lf 140754333794312) (lf 1237141) (lf 1237141)) (node (lf 13758980235) (lf 9002947964452679057476) (lf 13758980235) (lf 13758980235)) (lf 112434528969722038816768052) (lf 1135006070465912884)) (node (node (lf 466953) (lf 1062939682415673380) (lf 466953) (lf 466953)) (lf 9003002017000365523092) (lf 1153058410315284712) (lf 1135024762163740739))) (node (node (node (lf 1089541) (lf 918844286823923784) (lf 1089541) (lf 1089541)) (node (lf 136901614297269) (lf 1130533264412213352) (lf 136901614297269) (lf 136901614297269)) (lf 1990891) (lf 3309861)) (node (node (lf 43432789794827) (lf 16643981408) (lf 43432789794827) (lf 43432789794827)) (node (lf 98531217821735768226848834) (lf 9076861016248450646038) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 130307900154029) (lf 3441021)) (node (node (lf 1279055281468424204) (lf 1071941932861472780) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 130306960629957) (lf 1153055658985029712) (lf 130306960629957) (lf 130306960629957)) (lf 9298276040563618513076) (lf 14362894422)) (node (node (lf 1062952877763674276) (lf 1130531060959739942) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1108007568553951382) (lf 141304224719085) (lf 639004))) (node (node (node (lf 13221666949) (lf 136351522422836) (lf 13221666949) (lf 13221666949)) (node (lf 1466539) (lf 140753863925876) (lf 1466539) (lf 1466539)) (lf 15638241477) (lf 3293509)) (node (node (lf 1712265) (lf 1117009263874277460) (lf 1712265) (lf 1712265)) (node (lf 40136939708425) (lf 9002947946860493013028) (lf 40136939708425) (lf 40136939708425)) (lf 140203773452463) (lf 548894)) (node (node (lf 125905692565637) (lf 1130504671472320532) (lf 125905692565637) (lf 125905692565637)) (lf 53331750412365) (lf 140204444672215) (lf 963880282359513160)) (node (node (lf 12282388627) (lf 1062950677531951160) (lf 12282388627) (lf 12282388627)) (lf 1827037) (lf 9408965512754617893054) (lf 13690830878))) (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (node (lf 8523341879) (lf 7305793433487435923464) (lf 8523341879) (lf 8523341879)) (lf 16577798375) (lf 3277145)) (node (node (lf 14295408773) (lf 891797947497889800) (lf 14295408773) (lf 14295408773)) (node (lf 110514274869385) (lf 7674728341350577111096) (lf 110514274869385) (lf 110514274869385)) (lf 7986913395) (lf 116559775957059)) (node (node (lf 319525) (lf 1130504671606538262) (lf 319525) (lf 319525)) (lf 14430134419) (lf 66528440393833) (lf 117660831105102)) (node (node (lf 9002857885867424759972) (lf 1130533261996294212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16980353237) (lf 3350935) (lf 1135006073687605300)))) (node (node (node (node (lf 548871) (lf 12081020980) (lf 548871) (lf 548871)) (node (lf 9076653869361651925158) (lf 1130531063778312272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 942187) (lf 3277079)) (node (node (lf 7453250302387237781643) (lf 16643981390) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 117111747322053) (lf 7674584206371291693076) (lf 117111747322053) (lf 117111747322053)) (lf 136355080077512) (lf 3342709)) (node (node (lf 12416376969) (lf 738675560435449868) (lf 12416376969) (lf 12416376969)) (node (lf 59928551710733) (lf 1153051260133146692) (lf 59928551710733) (lf 59928551710733)) (lf 139104664576213) (lf 13422362691)) (node (node (lf 1400875) (lf 140748495478820) (lf 1400875) (lf 1400875)) (lf 7986667603) (lf 1153058410315186360) (lf 1144052852273938499))) (node (node (node (lf 4630585349) (lf 116559910174798) (lf 4630585349) (lf 4630585349)) (node (lf 516157) (lf 1130537662458789992) (lf 516157) (lf 516157)) (lf 8929278100447367282850) (lf 3391797)) (node (node (lf 11745222795) (lf 139654620758136) (lf 11745222795) (lf 11745222795)) (node (lf 98531217821735768159698950) (lf 1153012775078117412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139104127393965) (lf 3359103)) (node (node (lf 10551960982613777399822) (lf 747682759824424974) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8707800064226900869260) (lf 1153055660595642472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298276040562678857908) (lf 1597536)) (node (node (lf 131403384938639) (lf 1098969578946330662) (lf 131403384938639) (lf 131403384938639)) (lf 6510272597) (lf 9445872513899808129212) (lf 16643981340))) (node (node (node (lf 1006706695) (lf 7822320306140008218676) (lf 1006706695) (lf 1006706695)) (node (lf 2056363) (lf 6789077433839769534472) (lf 2056363) (lf 2056363)) (lf 15906676901) (lf 3227975)) (node (node (lf 5570207763) (lf 698136016694919176) (lf 5570207763) (lf 5570207763)) (node (lf 4899528713) (lf 9076861023945032040484) (lf 4899528713) (lf 4899528713)) (lf 139654017630382) (lf 13086867486)) (node (node (lf 1026919682161262724) (lf 1130517865612050452) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 53331750395977) (lf 136905775308983) (lf 1135017065582231619)) (node (node (lf 64324987412501) (lf 1130537659237564472) (lf 64324987412501) (lf 64324987412501)) (lf 1810587) (lf 17249059068) (lf 16643981342))) (node (node (node (lf 13355835527) (lf 13422411848) (lf 13355835527) (lf 13355835527)) (node (lf 17114325167) (lf 1153029265873731592) (lf 17114325167) (lf 17114325167)) (lf 16040911047) (lf 3490139)) (node (node (lf 1237015) (lf 1044920334828765192) (lf 1237015) (lf 1237015)) (node (lf 128107132035269) (lf 1153049060304551992) (lf 128107132035269) (lf 128107132035269)) (lf 16309182643) (lf 138551552737404)) (node (node (lf 466983) (lf 1130531059885998102) (lf 466983) (lf 466983)) (lf 7852433477) (lf 8121131113) (lf 138546787237955)) (node (node (lf 9002857885867424645268) (lf 1130538759554515012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510338135) (lf 3383707) (lf 1409102)))) (node (node (node (node (lf 1335429) (lf 13691633740) (lf 1335429) (lf 1335429)) (node (lf 9076653868811560468630) (lf 1130534362313244752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925349) (lf 3473693)) (node (node (lf 1207006482449645572) (lf 14227865684) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 117111747289221) (lf 9076861015148939018260) (lf 117111747289221) (lf 117111747289221)) (lf 16040943819) (lf 3342711)) (node (node (lf 1515657) (lf 882790748511567884) (lf 1515657) (lf 1515657)) (node (lf 59928551661581) (lf 1153049061244076102) (lf 59928551661581) (lf 59928551661581)) (lf 139104933028021) (lf 13691805772)) (node (node (lf 15772000427) (lf 1130504672680280102) (lf 15772000427) (lf 15772000427)) (lf 65426781003847) (lf 2072827) (lf 6442696732))) (node (node (node (lf 4630814725) (lf 139649654702176) (lf 4630814725) (lf 4630814725)) (node (lf 1548467) (lf 1130534364192292972) (lf 1548467) (lf 1548467)) (lf 7852630117) (lf 3277113)) (node (node (lf 1171597) (lf 7896161336625625464904) (lf 1171597) (lf 1171597)) (node (lf 963880284776317062) (lf 7305793448880598712356) (lf 963880284776317062) (lf 963880284776317062)) (lf 1135037413930401964) (lf 3473791)) (node (node (lf 1351843) (lf 1130512367651176462) (lf 1351843) (lf 1351843)) (lf 61028331806791) (lf 66528440148023) (lf 16912449603)) (node (node (lf 1071961176664260750) (lf 882806692436803640) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 8120885321) (lf 14093884496544902398014) (lf 1409054))) (node (node (node (lf 1543626759) (lf 1116991671688233012) (lf 1543626759) (lf 1543626759)) (node (lf 4094074909) (lf 7674584199774221926408) (lf 4094074909) (lf 4094074909)) (lf 1892455) (lf 3457357)) (node (node (lf 1220629) (lf 738675560167014408) (lf 1220629) (lf 1220629)) (node (lf 7047028805) (lf 8560118003799113007142) (lf 7047028805) (lf 7047028805)) (lf 7449944145) (lf 139651063988254)) (node (node (lf 100617059360903) (lf 1130533258775068692) (lf 100617059360903) (lf 100617059360903)) (lf 14027432137) (lf 140204310192311) (lf 112161125564492)) (node (node (lf 64324987297813) (lf 140754334187576) (lf 64324987297813) (lf 64324987297813)) (lf 1826971) (lf 3187075) (lf 1425580))) (node (node (node (lf 7305658333200028598407) (lf 136352864600136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 614467) (lf 1153035862943596552) (lf 614467) (lf 614467)) (lf 15503777959) (lf 3408225)) (node (node (lf 10256777031044682629126) (lf 1071941932593037320) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1044949476249747652) (lf 1153055657374416952) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 68727329415253) (lf 112163273687116)) (node (node (lf 7046897703) (lf 140754333909014) (lf 7046897703) (lf 7046897703)) (lf 117112149942421) (lf 141303956300021) (lf 963886881576763476)) (node (node (lf 65424633159703) (lf 936857584546742342) (lf 65424633159703) (lf 65424633159703)) (lf 8523604055) (lf 3260681) (lf 16644407416)))) (node (node (node (node (lf 1204363) (lf 1425504) (lf 1204363) (lf 1204363)) (node (lf 8120639543) (lf 1130538760359821392) (lf 8120639543) (lf 8120639543)) (lf 1925351) (lf 3408159)) (node (node (lf 13758472325) (lf 14362083414) (lf 13758472325) (lf 13758472325)) (node (lf 8412670172895966150788) (lf 9076536757075279380502) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68726792478797) (lf 3219847)) (node (node (lf 1269907) (lf 1130517865075179532) (lf 1269907) (lf 1269907)) (node (lf 130305886871749) (lf 8707908152260916215888) (lf 130305886871749) (lf 130305886871749)) (lf 139104664461525) (lf 14227767331)) (node (node (lf 130304812884133) (lf 1130512369261789222) (lf 130304812884133) (lf 130304812884133)) (lf 135804653068487) (lf 2072701) (lf 12080021532))) (node (node (node (lf 10000375941) (lf 12080234548) (lf 10000375941) (lf 10000375941)) (node (lf 1564851) (lf 1130538762238869612) (lf 1564851) (lf 1564851)) (lf 7852564517) (lf 3178821)) (node (node (lf 1712271) (lf 1117004865827618892) (lf 1712271) (lf 1712271)) (node (lf 1646665) (lf 9076689887159191650340) (lf 1646665) (lf 1646665)) (lf 8523735143) (lf 1335324)) (node (node (lf 1351717) (lf 1062934733740933134) (lf 1351717) (lf 1351717)) (lf 100949364644900102929465414) (lf 140204444672243) (lf 17047249022)) (node (node (lf 3691421747) (lf 936849887965347896) (lf 3691421747) (lf 3691421747)) (lf 12691900407449786155080) (lf 9445881521099734106334) (lf 1425438))) (node (node (node (lf 4764917767) (lf 12214452278) (lf 4764917767) (lf 4764917767)) (node (lf 16980091061) (lf 7305739390291907379208) (lf 16980091061) (lf 16980091061)) (lf 7449927719) (lf 3277139)) (node (node (lf 10182981059645083369476) (lf 828747552714588168) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729796874249) (lf 9076861025044543668262) (lf 57729796874249) (lf 57729796874249)) (lf 893033) (lf 1409187)) (node (node (lf 1035927981531652258) (lf 140754333892628) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14430150867) (lf 9372063017957968232630) (lf 1144026463994478659)) (node (node (lf 134702591025317) (lf 1130517868833275972) (lf 134702591025317) (lf 134702591025317)) (lf 2056395) (lf 3260675) (lf 117659422523478))) (node (node (node (lf 13490004103) (lf 116561923440716) (lf 13490004103) (lf 13490004103)) (node (lf 1663171) (lf 7674584201973245181964) (lf 1663171) (lf 1663171)) (lf 860233) (lf 3162467)) (node (node (lf 14429642899) (lf 1107970729612066824) (lf 14429642899) (lf 14429642899)) (node (lf 1044949476249747592) (lf 9002902928456405270596) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 66528305913909) (lf 138550143057987)) (node (node (lf 860197) (lf 882795697320525860) (lf 860197) (lf 860197)) (lf 1098999269653364932) (lf 136905775456441) (lf 1135023667417153620)) (node (node (lf 101717107957927) (lf 1062958374113345606) (lf 101717107957927) (lf 101717107957927)) (lf 8523603999) (lf 3244301) (lf 109962706141256))))) (node (node (node (node (node (lf 155653) (lf 1117004869317623884) (lf 155653) (lf 155653)) (node (lf 100617327796375) (lf 140750776918086) (lf 100617327796375) (lf 100617327796375)) (lf 827459) (lf 3277077)) (node (node (lf 1006739467) (lf 14227767374) (lf 1006739467) (lf 1006739467)) (node (lf 97926681079912863791333380) (lf 1153022669206519822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108541542600) (lf 3457393)) (node (node (lf 10134659209) (lf 698136016963354636) (lf 10134659209) (lf 10134659209)) (node (lf 15772246155) (lf 9076734940747651481668) (lf 15772246155) (lf 15772246155)) (lf 139104933028083) (lf 12214362166)) (node (node (lf 860217) (lf 1071946881670430756) (lf 860217) (lf 860217)) (lf 1098999269653250196) (lf 9445854497302812360888) (lf 1144031966183538774))) (node (node (node (lf 872488965) (lf 109962840358984) (lf 872488965) (lf 872488965)) (node (lf 16711622839) (lf 1071984265065775208) (lf 16711622839) (lf 16711622839)) (lf 1925315) (lf 3326245)) (node (node (lf 43432789794823) (lf 16912449632) (lf 43432789794823) (lf 43432789794823)) (node (lf 98530627489893313900199942) (lf 6789149506826970382372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104127590605) (lf 3473789)) (node (node (lf 10551816850382935736334) (lf 1130534357749841932) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 130305886822541) (lf 8781713156148537688168) (lf 130305886822541) (lf 130305886822541)) (lf 9298276040563618382004) (lf 786467)) (node (node (lf 1062944631225090188) (lf 1062940781927301158) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1108003719927611542) (lf 9445872513900345131228) (lf 14227767324))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (node (lf 1466523) (lf 140754334679156) (lf 1466523) (lf 1466523)) (lf 15638241445) (lf 3342661)) (node (node (lf 114358739894408) (lf 1135023662652194900) (lf 114358739894408) (lf 114358739894408)) (node (lf 5436416071) (lf 9076734923155465437220) (lf 5436416071) (lf 5436416071)) (lf 139654017663206) (lf 1597470)) (node (node (lf 810742502000967812) (lf 1130511268542185492) (lf 810742502000967812) (lf 810742502000967812)) (lf 5436465229) (lf 140204444672183) (lf 963880284506996808)) (node (node (lf 16308953267) (lf 1130533261190987832) (lf 16308953267) (lf 16308953267)) (lf 1810643) (lf 141304359002361) (lf 639006))) (node (node (node (lf 13355786375) (lf 139650191573046) (lf 13355786375) (lf 13355786375)) (node (lf 8523341855) (lf 7674728314962298044424) (lf 8523341855) (lf 8523341855)) (lf 15638257863) (lf 3293529)) (node (node (lf 14295670933) (lf 1130512367248523272) (lf 14295670933) (lf 14295670933)) (node (lf 128107132035271) (lf 1153029269094957112) (lf 128107132035271) (lf 128107132035271)) (lf 7852679251) (lf 117660831809622)) (node (node (lf 3825524773) (lf 1130511268676403222) (lf 3825524773) (lf 3825524773)) (lf 1744981) (lf 8121147509) (lf 13087014990)) (node (node (lf 9002857885867424759956) (lf 1071964473856475204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16980353229) (lf 3449251) (lf 12215222326)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12215238710) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653869361651925142) (lf 1062963871671484496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 942147) (lf 3375389)) (node (node (lf 1155085) (lf 16912449614) (lf 1155085) (lf 1155085)) (node (lf 125908377215173) (lf 1153022669609173012) (lf 125908377215173) (lf 125908377215173)) (lf 7449976939) (lf 3252619)) (node (node (lf 1220745) (lf 747682759690207244) (lf 1220745) (lf 1220745)) (node (lf 59928820162629) (lf 8560226107782356140102) (lf 59928820162629) (lf 59928820162629)) (lf 139104664576181) (lf 13423370312)) (node (node (lf 1342130965958639626) (lf 140748495216676) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 7986667591) (lf 1153058410180968632) (lf 1144052856904466556))) (node (node (node (lf 1409392645) (lf 117659421818958) (lf 1409392645) (lf 1409392645)) (node (lf 1007679) (lf 1108013062084804712) (lf 1007679) (lf 1007679)) (lf 1876069) (lf 3424565)) (node (node (lf 11745222791) (lf 139654889193596) (lf 11745222791) (lf 11745222791)) (node (lf 127008023060679) (lf 7674674287159932289060) (lf 127008023060679) (lf 127008023060679)) (lf 1135037413930598604) (lf 3383707)) (node (node (lf 303139) (lf 1130494775464869902) (lf 303139) (lf 303139)) (node (lf 8707854109071898132620) (lf 9076870070726705397868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023543) (lf 16643981347)) (node (node (lf 855780147877691534) (lf 140748629696550) (lf 855780147877691534) (lf 855780147877691534)) (lf 8120885333) (lf 9335178535360133824700) (lf 16912449564))) (node (node (node (lf 1543577607) (lf 9150503893848021368884) (lf 1543577607) (lf 1543577607)) (node (lf 2056347) (lf 1153003977105915912) (lf 2056347) (lf 2056347)) (lf 16443547845) (lf 3260743)) (node (node (lf 14161191059) (lf 698139315229851656) (lf 14161191059) (lf 14161191059)) (node (lf 5436416069) (lf 1153051257985663012) (lf 5436416069) (lf 5436416069)) (lf 7449976937) (lf 117660831105054)) (node (node (lf 8412526040113556504708) (lf 1044920335634071572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5436448841) (lf 140204310421719) (lf 1144024269602144328)) (node (node (lf 31339638464533) (lf 1130538758749208632) (lf 31339638464533) (lf 31339638464533)) (lf 1827027) (lf 17249059064) (lf 16912449566))) (node (node (node (lf 11208417415) (lf 116561655005256) (lf 11208417415) (lf 11208417415)) (node (lf 1597507) (lf 7674737322161552801800) (lf 1597507) (lf 1597507)) (lf 16040911015) (lf 3539291)) (node (node (lf 30238650327059) (lf 1130531058946473992) (lf 30238650327059) (lf 30238650327059)) (node (lf 114912455598217) (lf 9076861034940148318264) (lf 114912455598217) (lf 114912455598217)) (lf 9224480056519836713138) (lf 1425571)) (node (node (lf 319497) (lf 1062934734277804054) (lf 319497) (lf 319497)) (lf 5704818709) (lf 8121131065) (lf 138551552344142)) (node (node (lf 1499191) (lf 140750642962500) (lf 1499191) (lf 1499191)) (lf 6510338127) (lf 3178761) (lf 14228488276)))) (node (node (node (node (lf 1597573) (lf 1425486) (lf 1597573) (lf 1597573)) (node (lf 1515577) (lf 1098992668690514000) (lf 1515577) (lf 1515577)) (lf 1990885) (lf 3490077)) (node (node (lf 11610988683) (lf 136353669906516) (lf 11610988683) (lf 11610988683)) (node (lf 8412670172896167502018) (lf 6789140491931134230550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9224444023324234301610) (lf 3424633)) (node (node (lf 101165137297544) (lf 891797947766325260) (lf 101165137297544) (lf 101165137297544)) (node (lf 12249124497688531386436) (lf 9076861042636729712710) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 136905641205973) (lf 1335374)) (node (node (lf 11745452171) (lf 882796796832153638) (lf 11745452171) (lf 11745452171)) (lf 47834326425623) (lf 2089211) (lf 1409052))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (node (lf 1548459) (lf 1099008061853302892) (lf 1548459) (lf 1548459)) (lf 7315693637) (lf 3359035)) (node (node (lf 14026924173) (lf 9150539933640156676168) (lf 14026924173) (lf 14026924173)) (node (lf 1035937878814244998) (lf 7674728330355460833316) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1135037413527748780) (lf 3506559)) (node (node (lf 1368227) (lf 1130517865209397262) (lf 1368227) (lf 1368227)) (lf 44535523106831) (lf 69826975031351) (lf 16913031292)) (node (node (lf 1071961176664227982) (lf 1130511270958104632) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6510256201) (lf 14093884496544365527102) (lf 11543363614))) (node (node (node (lf 2617368583) (lf 1135006070466150452) (lf 2617368583) (lf 2617368583)) (node (lf 8389107765) (lf 1153011673687425032) (lf 8389107765) (lf 8389107765)) (lf 7986815079) (lf 3490125)) (node (node (lf 46731190509587) (lf 1130493675550572552) (lf 46731190509587) (lf 46731190509587)) (node (lf 4899512329) (lf 1153022670817132582) (lf 4899512329) (lf 4899512329)) (lf 909417) (lf 11678351523)) (node (node (lf 127005875364007) (lf 1130534358286712852) (lf 127005875364007) (lf 127005875364007)) (lf 14027423944) (lf 135805189939383) (lf 112163273048140)) (node (node (lf 93091568025198314593337380) (lf 891820488761327684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1728715) (lf 3195139) (lf 109962841129032))) (node (node (node (lf 1122313) (lf 138551887888456) (lf 1122313) (lf 1122313)) (node (lf 680003) (lf 1153049057083326472) (lf 680003) (lf 680003)) (lf 1908841) (lf 3473761)) (node (node (lf 10256777044238822162438) (lf 1130534357481406472) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 936859236700815496) (lf 7674737355146901635140) (lf 936859236700815496) (lf 936859236700815496)) (lf 68727329415221) (lf 13087653966)) (node (node (lf 7046750217) (lf 747687708499165220) (lf 7046750217) (lf 7046750217)) (lf 121510330671253) (lf 136905775554793) (lf 116561319559252)) (node (node (lf 93694038668630720082395158) (lf 1130517868967493702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6376054815) (lf 3326217) (lf 16912842876)))) (node (node (node (node (lf 1597579) (lf 16644423800) (lf 1597579) (lf 1597579)) (node (lf 8120639541) (lf 140751448006736) (lf 8120639541) (lf 8120639541)) (lf 1990887) (lf 3440927)) (node (node (lf 13758734477) (lf 136353804124246) (lf 13758734477) (lf 13758734477)) (node (lf 1630279) (lf 1153011674626949142) (lf 1630279) (lf 1630279)) (lf 8389501005) (lf 3375485)) (node (node (lf 1269899) (lf 1044920335097200652) (lf 1269899) (lf 1269899)) (node (lf 112713566560397) (lf 8781695128555888640080) (lf 112713566560397) (lf 112713566560397)) (lf 139104664461493) (lf 14227767363)) (node (node (lf 130303739076749) (lf 936839992360697894) (lf 130303739076749) (lf 130303739076749)) (lf 135804116066455) (lf 14020088513050675347516) (lf 12214255644))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (node (lf 1564843) (lf 1130537662861443182) (lf 1564843) (lf 1564843)) (lf 6778560549) (lf 3195205)) (node (node (lf 1155209) (lf 9150548947436481200212) (lf 1155209) (lf 1155209)) (node (lf 44535120453701) (lf 1153030367264423972) (lf 44535120453701) (lf 44535120453701)) (lf 8523735119) (lf 548892)) (node (node (lf 10773348927598900822020) (lf 1071941932995690510) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 100948774286038799349235726) (lf 136905775538391) (lf 918844288233209928)) (node (node (lf 12282405043) (lf 1130517868027969592) (lf 12282405043) (lf 12282405043)) (lf 1549304248285167688) (lf 9445881521099734106302) (lf 12080021534))) (node (node (node (lf 4765048839) (lf 116560447045686) (lf 4765048839) (lf 4765048839)) (node (lf 16980091053) (lf 7674674271766769500168) (lf 16980091053) (lf 16980091053)) (lf 7986798663) (lf 3293523)) (node (node (lf 12147925139) (lf 1130504670667014152) (lf 12147925139) (lf 12147925139)) (node (lf 7047028745) (lf 1153051258119880742) (lf 7047028745) (lf 7047028745)) (lf 893009) (lf 109962706092099)) (node (node (lf 1035923583015338118) (lf 738675561106538518) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16309199059) (lf 9150697582724241866934) (lf 1144026468625399884)) (node (node (lf 134702591025301) (lf 1044942876092203076) (lf 134702591025301) (lf 134702591025301)) (lf 1663131) (lf 3285391) (lf 12081004596))) (node (node (node (lf 13490004103) (lf 13690994764) (lf 13490004103) (lf 13490004103)) (node (lf 1728707) (lf 1153011673955860492) (lf 1728707) (lf 1728707)) (lf 136904835915977) (lf 3195235)) (node (node (lf 12282159239) (lf 1130538755527983112) (lf 12282159239) (lf 12282159239)) (node (lf 1044949476249731208) (lf 1153030369411907652) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 68727329300565) (lf 12080930868)) (node (node (lf 3825508361) (lf 891802896575283236) (lf 3825508361) (lf 3825508361)) (lf 990909030104334484) (lf 141303956283625) (lf 1144030862041055299)) (node (node (lf 105015777091751) (lf 1130533262130511942) (lf 105015777091751) (lf 105015777091751)) (lf 17114587351) (lf 3162383) (lf 963880282963492936))))) (node (node (node (node (node (lf 548869) (lf 117659287601230) (lf 548869) (lf 548869)) (node (lf 135801968320663) (lf 140754334302278) (lf 135801968320663) (lf 135801968320663)) (lf 843843) (lf 3162391)) (node (node (lf 2885804043) (lf 14362001486) (lf 2885804043) (lf 2885804043)) (node (lf 97926681115941660810297348) (lf 7305793436785970806798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1117020816129425608) (lf 3482023)) (node (node (lf 1237129) (lf 1130481581190922252) (lf 1237129) (lf 1237129)) (node (lf 1053954476615417994) (lf 1153035866970128452) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 136905641320661) (lf 107214598307894)) (node (node (lf 860169) (lf 1098968479434702884) (lf 860169) (lf 860169)) (lf 1761367) (lf 1153058410315284664) (lf 139651063988320))) (node (node (node (lf 1409359877) (lf 963880283097710664) (lf 1409359877) (lf 1409359877)) (node (lf 16711622837) (lf 1130534363923857512) (lf 16711622837) (lf 16711622837)) (lf 1925283) (lf 3162407)) (node (node (lf 1215988393071165446) (lf 17046683744) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 98531217785703672605851654) (lf 7674593222366639472676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104127590573) (lf 3506557)) (node (node (lf 10551960965571011592206) (lf 1098963530625744908) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8707854109071898132676) (lf 9076861061328427384936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9150688575524852891828) (lf 1335392)) (node (node (lf 1062952877763674252) (lf 1071947981182058534) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1108007568553853078) (lf 9445872513900345131196) (lf 14362001436))) (node (node (node (lf 7231862348606289805445) (lf 139650057355316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2056371) (lf 140753998143606) (lf 2056371) (lf 2056371)) (lf 16443613413) (lf 3162439)) (node (node (lf 1204243) (lf 1135043453861691488) (lf 1204243) (lf 1204243)) (node (lf 44535120453641) (lf 1153035864822644772) (lf 44535120453641) (lf 44535120453641)) (lf 131407344877742) (lf 109964249595934)) (node (node (lf 1026919682631049378) (lf 1130512368053829652) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 53331750412361) (lf 136905775440087) (lf 109964249792584)) (node (node (lf 8929043885775664726162) (lf 1071957876786708536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1810635) (lf 141304291885304) (lf 14227767326))) (node (node (node (lf 10134610055) (lf 1144014369366736950) (lf 10134610055) (lf 10134610055)) (node (lf 12819292335) (lf 8560172030501967134728) (lf 12819292335) (lf 12819292335)) (lf 15638257831) (lf 3359067)) (node (node (lf 117110136283269) (lf 936833943771676680) (lf 117110136283269) (lf 117110136283269)) (node (lf 114912455614601) (lf 1153030368606601272) (lf 114912455614601) (lf 114912455614601)) (lf 16577896691) (lf 11544060000)) (node (node (lf 2617548809) (lf 936833944711200790) (lf 2617548809) (lf 2617548809)) (lf 46734814781461) (lf 8121147497) (lf 136347495546947)) (node (node (lf 9002839869819446395028) (lf 1130534361507938372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 138553297895628) (lf 3482023) (lf 13423181896)))) (node (node (node (node (lf 1106053) (lf 963870387493060662) (lf 1106053) (lf 1106053)) (node (lf 9076626847213796245654) (lf 1130533262801600592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 106994141370981130044981282) (lf 3391773)) (node (node (lf 42333143932939) (lf 17046683726) (lf 42333143932939) (lf 42333143932939)) (node (lf 117111478853765) (lf 7305793440084505690132) (lf 117111478853765) (lf 117111478853765)) (lf 16040960235) (lf 3277175)) (node (node (lf 1515669) (lf 1130494775330652172) (lf 1515669) (lf 1515669)) (node (lf 44535388872717) (lf 8707800060372300988486) (lf 44535388872717) (lf 44535388872717)) (lf 139104933028069) (lf 13691543628)) (node (node (lf 11745468587) (lf 140754334023716) (lf 11745468587) (lf 11745468587)) (lf 5839052823) (lf 1024123) (lf 11542970396))) (node (node (node (lf 4630618117) (lf 11677728846) (lf 4630618117) (lf 4630618117)) (node (lf 94905178124558540946620442) (lf 1130538761970434152) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7852597349) (lf 3359031)) (node (node (lf 95667109314694) (lf 918844280381472840) (lf 95667109314694) (lf 95667109314694)) (node (lf 118210990497927) (lf 8560118002699601379364) (lf 118210990497927) (lf 118210990497927)) (lf 1135037413930598572) (lf 3408255)) (node (node (lf 319523) (lf 828747553117241358) (lf 319523) (lf 319523)) (node (lf 8707854107422429315212) (lf 9076897092324469669996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69827109511255) (lf 16643981379)) (node (node (lf 1071961176664260774) (lf 140748629434406) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6510272585) (lf 2089087) (lf 17046683676))) (node (node (node (lf 2617319431) (lf 1116991671688085556) (lf 2617319431) (lf 2617319431)) (node (lf 9224227824150015983770) (lf 7231862342004387381256) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443547813) (lf 3342663)) (node (node (lf 14161436819) (lf 1130484879457419272) (lf 14161436819) (lf 14161436819)) (node (lf 57729796874309) (lf 1153052357497307172) (lf 57729796874309) (lf 57729796874309)) (lf 7449976913) (lf 13087014942)) (node (node (lf 1368103) (lf 1130531059751780372) (lf 1368103) (lf 1368103)) (lf 6510223437) (lf 135805995245751) (lf 112163272900684)) (node (node (lf 64325255864357) (lf 140749837656120) (lf 64325255864357) (lf 64325255864357)) (lf 1827019) (lf 17249042680) (lf 17046683678))) (node (node (node (lf 13355901063) (lf 117661166649416) (lf 13355901063) (lf 13355901063)) (node (lf 565315) (lf 8560181037701221892104) (lf 565315) (lf 565315)) (lf 16577781959) (lf 3318163)) (node (node (lf 30238650327047) (lf 1062934733338279944) (lf 30238650327047) (lf 30238650327047)) (node (lf 128106595131529) (lf 1153051259327840312) (lf 128106595131529) (lf 128106595131529)) (lf 2007157) (lf 1425475)) (node (node (lf 860199) (lf 1130537656955863062) (lf 860199) (lf 860199)) (lf 7852433429) (lf 8121032761) (lf 139646433083459)) (node (node (lf 31339772698647) (lf 140750642700356) (lf 31339772698647) (lf 31339772698647)) (lf 8523620447) (lf 3211529) (lf 14362706006)))) (node (node (node (node (lf 1335431) (lf 14228504660) (lf 1335431) (lf 1335431)) (node (lf 3825655861) (lf 1130537660848177232) (lf 3825655861) (lf 3825655861)) (lf 1876163) (lf 3522845)) (node (node (lf 13758472331) (lf 138552693194836) (lf 13758472331) (lf 13758472331)) (node (lf 8412634141899923931268) (lf 7305649325995941199894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941613) (lf 3449251)) (node (node (lf 237595) (lf 1130512367516958732) (lf 237595) (lf 237595)) (node (lf 12248998395249496195084) (lf 1153051260267364422) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 136905641205941) (lf 639043)) (node (node (lf 15772016811) (lf 1130511269750145062) (lf 15772016811) (lf 15772016811)) (lf 65426780905495) (lf 2056435) (lf 112161729380380))) (node (node (node (lf 11074084997) (lf 109963242962996) (lf 11074084997) (lf 11074084997)) (node (lf 1548443) (lf 1130537662727225452) (lf 1548443) (lf 1548443)) (lf 7315693605) (lf 3350935)) (node (node (lf 1171593) (lf 9298113886230101524552) (lf 1171593) (lf 1171593)) (node (lf 8486466154191170060422) (lf 1153029267752779812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1957999) (lf 13086867491)) (node (node (lf 1400995) (lf 1044920335231418382) (lf 1400995) (lf 1400995)) (lf 61028331806735) (lf 113039213253971786519593046) (lf 17046986878)) (node (node (lf 8781505959233624260750) (lf 891813891691561016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8120967253) (lf 141304358953199) (lf 116559775957022))) (node (node (node (lf 4764852231) (lf 109963377180726) (lf 4764852231) (lf 4764852231)) (node (lf 8389107741) (lf 1153012773199069192) (lf 8389107741) (lf 8389107741)) (lf 7047274567) (lf 3359055)) (node (node (lf 46731190509573) (lf 747682759421771784) (lf 46731190509573) (lf 46731190509573)) (node (lf 7047094345) (lf 1153030367398641702) (lf 7047094345) (lf 7047094345)) (lf 909393) (lf 13087654060)) (node (node (lf 127005338427527) (lf 1130537656821645332) (lf 127005338427527) (lf 127005338427527)) (lf 1728595) (lf 9372063017957968363734) (lf 1117004870861127756)) (node (node (lf 93091568025198314593337364) (lf 1130512371275055172) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 2056403) (lf 3219847) (lf 11678351438))) (node (node (node (lf 1188989884648439812) (lf 139651399532616) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1614019) (lf 9076861008551869251592) (lf 1614019) (lf 1614019)) (lf 8121032777) (lf 3490145)) (node (node (lf 84023517546408279781031942) (lf 1098963530357309448) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8560226109437932765320) (lf 8560181070686570725444) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68727597867093) (lf 116559910174787)) (node (node (lf 466981) (lf 828752501791981604) (lf 466981) (lf 466981)) (lf 134705007206549) (lf 141303956300009) (lf 1117009268907638868)) (node (node (lf 93696104730989123407855654) (lf 1044943975603830854) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8523604047) (lf 3178765) (lf 17047060606)))) (node (node (node (node (lf 1597587) (lf 16912859260) (lf 1597587) (lf 1597587)) (node (lf 1405189058262908980) (lf 140754334384208) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 1892547) (lf 3490079)) (node (node (lf 918828891447050372) (lf 138552827412566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 47834058006599) (lf 1153022669743390742) (lf 47834058006599) (lf 47834058006599)) (lf 139104127639757) (lf 3391869)) (node (node (lf 1279038238836817932) (lf 1130531059214909452) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 130306155323589) (lf 8781713142954398154832) (lf 130306155323589) (lf 130306155323589)) (lf 139104664330421) (lf 14228676692)) (node (node (lf 130304812884109) (lf 1130517866820010022) (lf 130304812884109) (lf 130304812884109)) (lf 1108007568553951430) (lf 1711436586065756220) (lf 13422362652))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (node (lf 1564827) (lf 1130538762373087342) (lf 1564827) (lf 1564827)) (lf 15906709733) (lf 3227973)) (node (node (lf 14026907785) (lf 9298122900026426048596) (lf 14026907785) (lf 14026907785)) (node (lf 4899528773) (lf 8560226089090658467876) (lf 4899528773) (lf 4899528773)) (lf 69826438291535) (lf 1597468)) (node (node (lf 99517413499013) (lf 1130534357884059662) (lf 99517413499013) (lf 99517413499013)) (lf 100949364644900102929465358) (lf 136905775538359) (lf 109964249645128)) (node (node (lf 12148170899) (lf 1044936279022436408) (lf 12148170899) (lf 12148170899)) (lf 778315) (lf 9445881521099733975230) (lf 12214255646))) (node (node (node (lf 9597689991) (lf 12214599734) (lf 9597689991) (lf 9597689991)) (node (lf 1564735) (lf 8560117987306438590472) (lf 1564735) (lf 1564735)) (lf 6912794663) (lf 3342675)) (node (node (lf 14295408787) (lf 882790748243132424) (lf 14295408787) (lf 14295408787)) (node (lf 114912455614661) (lf 1153055656166457382) (lf 114912455614661) (lf 114912455614661)) (lf 860241) (lf 112161730093132)) (node (node (lf 1035927981061849222) (lf 747682760361295894) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14295916691) (lf 9372063017957162926262) (lf 116553870327875)) (node (node (lf 134702322458773) (lf 1130531062973005892) (lf 134702322458773) (lf 134702322458773)) (lf 9224371956932425629850) (lf 3318163) (lf 918833291573428276))) (node (node (node (lf 1122437) (lf 136353133035596) (lf 1122437) (lf 1122437)) (node (lf 1613893) (lf 1153022669072302092) (lf 1613893) (lf 1613893)) (lf 136904835899593) (lf 3309923)) (node (node (lf 14429642887) (lf 140747891343368) (lf 14429642887) (lf 14429642887)) (node (lf 5302231115) (lf 8560226106682844512324) (lf 5302231115) (lf 5302231115)) (lf 68727329169461) (lf 12080144436)) (node (node (lf 7046897701) (lf 1130512369127571492) (lf 7046897701) (lf 7046897701)) (lf 1098999269653364884) (lf 136905641238713) (lf 1144030866671910996)) (node (node (lf 101717107859607) (lf 1130534361642156102) (lf 101717107859607) (lf 101717107859607)) (lf 193520556818512) (lf 3211535) (lf 112161729396812))))))
set_option maxRecDepth 524288 in
private def p19741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182e17482b48c1304d432c43858a96083a0afc04f14a62afc5cc8ac7020e057a1c0c381078a0e12201c36d00620ef433086650d3619bc31e8691050e100c29c415f95322ae40af8aa7155a07bc22f805b04e20e3c154864d0d02182c07a80c917ad057e55c8a9908ce04d40af81ed0c1129ee2a583a48c13016c138810d017a02dc5458a7b15060e3c064802d01ea1824305869b0d0217543268bd108120aa2600c11314a52e6655f804f14a6044c5cc429984ee0a625cccb99085a020c6004c0781523016300864a98032ab42438bff88ce30025cccb9917fd300e231848297332ab45cc8c0182d62a9a5cccab900b609c409a84671732057c55a81ed071e2fec5eb4bff820e2a625ccc46705de2e625fdc03106da032414380f50c762fe634c8606864b09dc01f832497eb120c244844305e92fce06480f497cb107c2108020864b0c9414b439987320f7a027cabf009e2fe45fb842d1583119c241467d898a14ee29d842a8c8f01445ef464389d2093a027c04f157d177e1708484809f2fe4027452788ba191a027c04f17d6119c5fb42b98d3619f420740e9826a057a027c04f01d22fca142c5df0c8503a65fa804f050a2b142328279158204d40af81ed03062ab45cd8a99072203a45f2428588ca09e42bd8aad02e22a9c09a815f0a960ae2027cbf717ea013c56281dd156a1194560813502be060c0f68aad17362a641c880e8809f077455a802b050a2a9c0278171155a2ff42934ac38bde01da142c465026a2fec0af41dd88ca0b845cc40e9809a09bc01580770bde17b434d86990c7a181c1d38285050e03d4561831306ca0db40638a7b151600ec0ee80e897f708045fd4bfd977601da5fdc18315592fce553817117e52fe60c18bf297eb2ae40c18aad17ea2fde0b68aa68c8f0144138838f0c8e0aa25fac05104e204d42338b9b02be2a640f68201158a08441cb86478c8e193434c86810bda182c03b800501e92fce5638aac97e3123c2584bef8402057a5f6c48f098d2fae21f84828a4f09bc0158287074e0db42938ac303ba2a2a5f4c10f15152b1e2c08ac697cf183c30d4be5956a0b8415a4bbb977618f25f1c02b074d149e0158287074e0d9456184410a4d2f862338b9a97bf09c422e838d05512f76021811497b715dc56343a784de10e41b58286874b0e941e683a6970701c45c14bd986b60e8a5ebc10d15152f561b682868cf709dc33d421188ba0e5c154420f841e08ec1084bd3888215fc2434bd180a6021400646018d1a1802158c27905612f3e340860a83d701ac15a41e783d608cc0f3465980e219625e6c2eb1733110c240452b87920f0c13485be8a4b15145cc44b5826600f40a244158a56105429244b3896a104c2594bcb89f213ec44b414d88a205325e4c37307bd139e27385228abf139c22685228a4f139c293455b8ab610742af46318d2e18c2101c20307412f1e1ae84ec978b04dc0c880209787005c2154bc188be0a9e13882a6977f09c402e82a8977b04d4236842a97771a6c2f74bb98c8e1a642f64b6d88c2120a34ac12d16da04f22f2c5e50d292ede1378284854709c41514bb58d32191a2cec58f0b392ece28f85a897630f841458328975f16541fe85530b7d2eb628d850b08552eae2c983e30a2216b2090c11706de04822d5c3e50b552ea62c985a90b56139c223842a974f04cc01b844f03b6052a2ebc00d0bae17525d2c5950a7616fc1e684ec97470ffc2da8b698d5619c2000c00b00022da25d0c26b0b852e7e2218294973b11142424b9b826a07fc0af4b9984d216f25cbc1c5049d24fe1f0832c8cc709e41728465056d17762ee86630779170e2ca85c28c671a04319468984ee04cc02280208c070b8431240098012000430145df8bbe1a2249ec93f127a0f7a5cac451008a0a5a5c9c66f0c85180e06d860307792e46172862588ca2e322f1c5e30c49022e08e808a96d30ef45b48286971f1a0433142b384f20aca5c6c27905692e1e2358473035d2e0e13c8b868c332e0c30c4b8b896e06ca2f5c5eb0c312e265b3869c970f11cc15a4b8588e2057a32bc65717071ab43384b8181be038c0104b7f831e06ca5bec3e106f92dee13c82b896f32dbc1ff4161826a11cc0b04b778c7e17ee34685fa96cf1ab432b46058d021812301cb670c052dd62c985aa96e71a6c31e465988e6057a2f3c5e70cb117ae2f58b718ce20ffa5b7c69f0ce52db6321866f0c452dae1de8b698c7a2d9e34d86608c2318b434b86108b7b16542de459f89f209542cf4b658c5a1a5c351448b831e06ba244c4890822122a211c41d084613125b1c411082613125b0c5e90d4d2d7e046849716a91a162f3868496bb1aac34e4b5b8d3e2d3a5acc59107ee12f42d84b4f84a62d3a5abc1370272093a5aac18f034d189e31386990c752d4e2c9825d095616b25a8c58f0b3d2d3e2c784f90b3d183e350860e8c571a843154b4d84f609f41ef4b4b81a613bc1bf4b49837a2d1e0c78259049d2d1608b8120968706ec0fc467b889a0a62265c6990c4d1326264841b0995174e2e9867b081d2d061ad837e8d3f1a8434f4b3d8b222cf259fc6ad0c312cf61fc8119097a09942da812b16771ad430fc6790c3d1aae35686aa967302340d347d184b2068a30ac3ed07e21f422f4c5e90c292cde1a483ed07fd2cd61a4834f11752cce24a824907bd) (ReplayFast.packedGroup 6 0x2ffc58a41eb85ca07aa5ffcb9116420c3c5544bf785c20a5a5f7c159030e29da5f4c45900a200941998be197720a9a5e0c15914ee2f045ebc17915952f060ac8a77178e2bb45e0816d15b52f1e0ac818314ed2f060ac8a77030e2c9c22284670296089c2414bb9977201da2e8c5d10bee024a5d1c44f0295056604181588c7b0f0c1d142ab88222e320acc15900ca18f41554b2f84b22d5231ec63d02b12a2604e832a947703945a0433181f60342155cbc1164d056605e8bf717d22b2c01b8a810556052c12c815885572c541558b270592115c5f48acb08a2113c5848b2f174600bc1d3863b176a19645e3415997ee2d540d382ab164e2fa4565803702b205bc56d4159847a090c031815902ba0884106841f01f22f12155cbf706622c545f48acb006e28ec51c8445029609645eb8adb08be01745f082c5164202e405f8a8915022d54242808508c22cb419c80a9105e18041d7864b05552f865f78be117d22b2c2228331162a02f45ff4bd7806e018c5eb4bff866a2a0404285d50d1e2cb25fbcbe9159600dc0618b2109be2c9c5fac44502912e8e593818515d90cc65f08b15066201ec5f48acb006e28ec51c834105e62f5c2228adb02962e8c0b58aec97470cc458482bb17d22b2c5d381d9165e2a4c21c803117b618ec5da8ba317df02dc544433185de0bb41984be9822605dc5764be181862c825edc36d050d2f0626a8bc086630cc45934bd788ce1114074815d02962a9c0a44bd588a2052a5e8c451029118f6032863c979319641c785dd8bba19325e3c10b15452f0655a8b2c8663137c590432b86560f1c1984aa980622aa233cc1ab0cf125f61c7897c8cb3016c32c4bb38a0a10aa201c56908052ebe27183a70a72199c32041a9810a0c3c0d445d580ae301c2ea4a97832e10aa33dc67b152d2dde28c837a966710d4042802f01262ddc5db4abf96c62db255dc46117d52abe1b683bc95530db41414aa58cbe18320d4c0a903520a0a54dc439050d1a8635080a894a7118c2bd848692ff00c41d3497d871a2a6a33fc67f155e05bc55246ad88022eda350c6010bb11a6e1be83d5065119ee1c7839115750de61bc867a8d330194159469780ca19ba347c46109091a3623184848d0f25f44bf83de8d03112414b467f830a05ac554467988da057233bc60500190ade23982b68cdf119415b466d80be2e32335c599166519a613b8abe842309c4108413d8b262eca092c119024904ae08c812a825b04b409e4123822e048a08fc117023d0a061378280850709bc141428984de0a22094c1190251049e08c812682a304bc0a842a984e20aa22d9c5910b6516c62c885b08b3f163c2cf42a584e20a92155c271055516862c785a08b6b16442da463985a6294a30bc6390c2d197633c865c8cab19e433b46378cf219522f0c6370bc117d631b85f48c5319bc31446538d0e194a316c6970c59196e350865a8ca31a84328465f8d5a197a317c6ad0c5d176e34085da8ccf1a04347418d8d1a06322fcc69b0bf1174634c85d0881f19fc20743c18cda0f0232fc6670781197633583c08cb719a41e043598cbe0d62314c65d06b1176e32d8358831b18a40c6400d8bb600322ecc5d9001917462e8800c8bc317840064ba388be017419a82a68bab015c2ea46478596191a0f5c27903d50536099814c973f165c5e34b9d80ba2f022d5c5930b552e6613b8b9e972b119c5ce40d182360342276c59709d916ee2ca85ba8b7f16542df45c18b2a17020aec13502b9056e09a815a860f09ec183414b8266052a0a3c133028d0526099814882b304d40ac429b84ee0a6a24ac599092916a62c985a88b4f164c2d345a58b26169215bc279056d071e09c81c6828b04cc0a245ad8b2616b25c2c25716a10a5e13b8296852b09dc14a420780da081a1cec46f07392d4e0368be0969309a45d7416180e20582563c27717292b161f28b52957f0c8414b422f86b60e7a0d4c22f0c7506960d2823503511a461718b8c809f1a440274ab988de2e32556c0651719013e02781851559294e0188a52956b11ac5c6432588920c92553c26716912a6603185fc83f707ec127469182261a42545c3fd1741081e09a820717092a0e09a820108e2056a2fec1350bf9294e137843117a91966138865886eb0dd45e4428784de0a1a348ca53030e013a0ffc13503fd19661c782a883ff07fc32c466180d62dea2fec47117dd0ad624785b70989013e3308abf0bfa119413c804f057605b415a8a5287330e6c1cc439d84f201bc1ce82b68cc32afc2fe846504f2013c15d8661154d19961f0837e856b019415a466180e20ad231ac3ef174517f655c804f0bfa0b2c60045fd95722afc5568bff009e0afc55a8abf0576110c242452788720dc4281422f8d3217f2079c6ad0c6a08ba027c04f01e60194529807117ed03ce0278abf0a4e044c079460b81920db401880da81e72afc02780f3154e05b452940f38a4e0124036806915722a645298a83071e2fa401380c901e601da293c52700c62a9c0b58aac8c0f10fc5f845d588b20ce415340f38bda1a6430385f50c6e193c2f7869b0baa09c415480f3054a1024051800c8a4f294c556852700da05c4553452795722a645298aad0a4e2b145ed8a5302e22a9c2338bf48a4f07c4293440384de100a0afc2790c15013e0278a53157e057c31ec27908ca)) (q (ReplayFast.packedGroup 6 0x2012484c4dd11cd10de21b813b025a05dc4ba817b03a6236c23688eb17a623da3f0c3dd0796232401c8037006a0cbc26d891d0fc2249c48c890912260f2c1ec837d06da2002493c46105e22a8c49447e19212242c4898237079609141ec892703d20e0c3f046e18dc2004c26d891d08c2247411b8249034e05b40bc8183121a242c48880e9088a051c4acc223090506ae08e80af035605b448646e180261084370895913562ccc26d893715b606ac631c16d13412cce26d8b3313ba01145fbc17913012cce1618808935726ac26d89f6935711ac5c682bb05be26ac05d84db126d26ae4048c6292b31b8426e84db14111b860bc86e08fc70b2c16c89f2839b0c245cc8461046e2f34551857f0a322eac3f189cf039a25624c3c79707960f6463547e3893a1f8a370c6e100ea25d421082370492069c1ee811b07960f6408e8689008211141978183130e31741c1816d132a25044d5831306e220024c3c16d13211b860c1801308c208dc12481a70236047433c80e90dc21a242228b2709062e5411182bb125e26cc404c31316651b8623080e9046e09240d383d307b225dc5a985fd12ba26245fb83a3130e0e442b28225101119ae12283d90bfa31ba009c4210026005411b8249034e0f741e9823f079609141ec866b0dc206bc6368179030e060c2688985144a271c22284670bfa10ac637cc5d09d931b621084d118d91f861b881d30fc131b64798c6d02ee044c4e34c6d91e600dc4c24c6798ce011401c88d298cf237c01b897a8dc3319c268898502f6058c370493d815e24f2633c421006e134463388f298d703641be880098cf05b40c386e1934e289436bc46702b9108611b8249034e1bac21082370492069c08d823f023a319c36f86d7036606bc09a802104ee1b8413b8921130627841878a0d017231a60bc88ee98cf108411b8249034e0f7408d823f079604741978277004204d40d786d695b7047405746eb823604740a48133082e0082210c2370492069c3758adb08420f2c1ee832f18ce1b7c370c0bb12311b7e08d811d0dbe1b84010491992320c4418689129233246418989d898cf092411f81ad0dad108611b8249034e1bac08d811d0d121084632cc6105de25d64ba816302f2235a4bac97502da234a630cc6102f605bc4ba4c619302058c4d04421846e09240d3811d023609dc01084190dd60f741e58297065a047408d82770042109c2108249047e131c05d81ac95b708dc12481a70dd6046c08e89a515b600840998c6095b708dc12481a70dd6269456d8c6182c6260a56dc41702911bae1ee811b0796047409a802104ee105c19786eb12422b6c0a4898295b709dc4f0841708da1b841878a0d02f628840bc848505e223ba375c3cb07ba09dc19786e115b631841e583dd04ee0cbc3708adb082e08dc24e86eb12512b6e20b8277046e0f2c18984db13ba12744f686eb8dd62b6c2d64c6389b62772630c4db12391b5e08d811d0dae317e36a8020827b0f8c12d813c8bbb0e342ee8bde98bb076c0a34c5b84fa09e41d04c598892111c1bd4c578b32315624983de81cf039c28c838098a70fbc2c881170cb531461ad837c989f06540d94c4d84ee09ec193451d8a1a14742154c4b85fa0bd42328b7a9803098c6004c4987aa0f3c1d14c4787de0fc43e74c4584d606d62a183fd0b7d06c60da823d036131062a98c40988709ac2e048b789f213ec45b4c418202083261fc26507f616d260cc0d318312e2e0508b8a987b112c0a34c3b8a8a16fa61cc1bb04320752600c3ef180118c627f8630986f0bfc18c452f87e614ba60fc3f7183d30263548c08984b13e46124c3584aa13fc5a8409581320252619c18f04d606ca618c3f904ca307a04ac095004130be2248298985b14b4075820e98570dfc1ea832c8c6f127417f85a1062b18dc18a4c2985fe0c52613c0e506fd30960dd863096cb053c0fb463184aa2d945a8461d8c621872611c06903651ac629885b30d6215c2068c35f01a130860a980ad0359307e25e85b48a5f14bc2d94c1d84ae125c2d04c1b86b60e8260cc4ef03c90cfe17f833e982f01a40104c15813a069a609c2650b662cec0954c1188de0ac2607c13b03412d965b281d6981b090c0d14c0b89ee2d42604c4f717091ac62f286b0980f14d42d94c018a6216ca5ffc46702b52fbe2378aac8c6f18dc3534bd7889e051a5e3c6a50ca60c625e0c0430d012dae0208144964f11140a3428786da00c45b582869613111401b81488d2f0ba434b45df8886177a066c0cd00412b6e230857d09052a6e1b88a9a8cf301a433c4a7788a22f020acc0f515b605640b68a7695db010458440f597de2c9c0ac8a7701ea2f1c5768bd708da11145b68225044e03a4007814a97ef11042bf8b6c973701b45cd41df8082113c0ef814a97d31144022829a9783011414c4b2d85be19a2590c44305d619a21bcc04306f119a601f8668962b110c5fb4b09888a2b2e0ec814a954711042be8480952710f45db41eb88ca07aa540c0e503c9125618084948cc7119424240f5965a056453b8bc10cc603d4540803d17ad198e0ac8a7702f22b2c02282d5161103d65f78b270046003c0ac8a7702da060c0bc8adb15da2b2c2338b53008a01040748aa316122a4c0f6804d019201dc2f785ed16e62fe407a838717d22c84331838f16292fa60ac8a7717d2) (q (ReplayFast.packedGroup 6 0x47418789dd0d122fda057c04b08aa07fc50480af09ae2892057c04b015e19e406241ff815e012c00984b303fd177e28284ec896710fc13c848f177a11cc1ee83cb048a0f6430485df157614fc19484ed0a0a12b20ffc0af00960f4c1ec8603096607fc2fe83a3189619ba319c183122112ce259804b0c66060c4dd46338966135c310c183138d15fe19484b08967012c473821f89ae23ca057c21f11ae012c47388c9015e1194009827907ba092408d823f07960f6408e816b12ea236c099868915da0ca446f88cd06fa0c3c1b684af035e20a2257c43f048a0f642478abb085615fc2bd84ec843f02bc025811b023a05b40c18975121a26744c88689004a2bb410f899512820c3c5548645021217d44af804d00ed087e4ce82d11329051e4ce8995061e1fe2057c45518c623aa025c04b08aa051c47583d307b205b40c18929134226fc23981ff0c41012e22a81470096092411f89f7043e02ba201c183137d02be22a814711d6012c512891d023a0b2c2ea80af126d051e0258013049208dc21f8147034212cc46486eb0cc6238c4798459023a046c34488df005e092411f848509060aec2ea88cb15b606bc07481ed080618cc47d44038906158424282bb071a2ebc47b84af03be236c20188cc8dd7047408d8689049208fc233846508c610840d78041119a23ec47188df07a60f2c1ec839f06fa0db41c68830896712cc05d804b0faa119c23286ea8fab12cc05d8249009608fc0d98013087e198c0ae86eb82da24344d389990baa24aa331c2e5090912ce08e811b046e09240a381a10d12004c21f82bb0cc61fea1c8c0250056244a0a3c04b049208fc0a3821f817606ca0a3c3910026051c10f835317221fec3ea4391802610fc11b83cb096212cc20d83910b521bac400c58109051bae1c88013028e087c37587d8872302ec1c847d982f2060c4bb44af8afe120a1c8c013087e12c420d8147043e012c124823f036605b40c1815d090615fc4c84147887e0f2c1ec831f05d62f0414a84b10966106c0a38bcc843f012c009843f043e12cc257841b1211087e46f843f049208fc1e583d9043e0e440d7880118ba2bb447b88cd07060dc43ec480191fe168c375c237048a2c9c375804103c90e4611b824508ce120c59386eb01d2144c020822303c9087e21f82370796234c1c88177043d0e462338974843f236c24185810afe16a2025c013091e012c10f843f17e20e44257402980520094485466b898a171461d439188c208dc1e9823f079613141a984810b8a16a42ba85be843f004c025845511d6123c0b68179030626844c089bf026a11b422586eb0cd60054215404b88aa092408d8237023a06843448801043e246448e89dd004a05b40c18929134226fc516846d0cf203a45cd893703da25a4025839100ee17bc2f68b7317f20e9c5f98a2903be2532494c16d030626842fe89be924f1184262491988c2004c2478237049206841e9823f124e24a43f084610026123c2628461002608dc12481a10896123c2e28918925311842258482924f1184009823704920684225848308c2004c24782370492068422583cb0aee15d42d48919895a24261a98484843f1154009848f046e09240d0844b1002047408d86890266237c47584611722238c10f802108560104466848306da158448488d700ba18cc47185dd11f524262b088e301d219e429f88cb11f6015c2ee421f9722238c230844b002a242446b80e90296120c33c8223039215844658057043e18ce2bb88fe843f236c0f688e311f62f7c3268633043d2426471846108960f4c1ec8483121223ec1cf838d0e4524262bd880582d6236a400c11d02361a2415d8ab50ff6238c15f88de8ff70b5416589d488ab004c124811b046e047422a87fb1002201434481a10f2d201615d8ab505ba238c16088de900311540c382d711cd1fee22a82dd0ff51e5e22487968ff7135447945d5810a0ce42ea47e18b7e131222ac11b023a11540c388df0d121f7e0bd88d28f2f0c7c5f84455830e061446488db005e05ec0b788d311ae115431c83a7119a077c47b44558bfa23ec22a83d307b218ec5da84d511e611b45cd88d1074619645bd88e28dc3123c5de466d84ee09e417c462187462dea21bc13f03410a5e18f82968843046c08e8be4828f14441bf402384fe0aec4c38695176d004e21082370492069c1ee83cb00262484011832f13c2051c4778437010227ec310893b0172283418782bd0ff1188606189fb141a0af419a87fa886f004c210814711de10dc0408ab4886f004c210814711de00dc4c18249047e058c0bd89a51442119c0ae82e90cda06ca0a3c013046e09240d38147039b061c510414782f2260c222816d0306051c4d289c308ce25640744023808a00e463489828027108403f82370492069c21080130dc21f84484879700460c4c63388df00861f7c18483cb07b22e640e6837e80471b840098421046e09240d387e112121e5c55a88e30046200463388df0086233421b86210bf6200c05d88ca90070214049480187ba0f2c13f82bf065e1fe23cbc42100261b8411b8249034e1f8448483dd0796200413f8313065e1e5a400c8df05d61f7e26d88ea8f2f0aec21080130dc208dc12481a70fc2242405d88cb10121e5c11b824518ce237c09d8043119a0a3c40080d90fbe07841138803076e) (ReplayFast.packedGroup 6 0x84c1d4839703e6203a09fc4df0176239a037c023049208fc050813f11c601c40d6806f11d6136c0d588ee80df008c09f88e300e201bc11f80a1049206b446b82e9025e234446480850092003c11b8297087e08440d082cf02950ba640288d6859f07241e583d915da076c466837f11ee0dbc064802d0dee036e33b80da852f008c09f88e300e209240078237043f069c108cbf512e906ae26a88f308d62fb20aec31f034d04fe05080c5004606ac46b806d11a20f4c1ec829d074204fc0ae838f049208dc0d387ee82bb0924050823f0366008c03688c9009208443cb88df057e23441c783d307b20a741d087fd02ba181c17c42118492028411f81b3091e008c0ab806d11a20e3c4648049002e003c00c8237079609141ec81a108962ef40a5815d095a147427682b50b510576184831f11be00bc15f88030bee17ec5da863f0d5a0aa209fc02300da23441c783d307b20a741d0813f11e60ce4416413f88da04fc4758bed09b623ba09fc46d07a60f6414e802300da0e84468838f105a23441c783d307b20a741d088c902ba04fc41341ab853a0284011814f00e605ac08488da82bb0a74124823707a60f6416482bf053e23ac46f846109922f345f681a70fb6051e2a1839e827f0bac46f8bed101223ba040c57b1805012e224803905da0a5a014c38f0ee5008e01480c30052004c1ee83cb009604d410f8329027e11b401180811412051c07440818052012c09a821f0046276409f846d0026046c1e983cb07b204740748081089600dc0a5802104f227cc0c289bb0bfa2e6c5d381d9044628644b383a9142a25241c183970ac60dc445e4081804605ec027402389be004c02583dd079600a409a821f065204fc23680e9028e19e40ae8249023608dc08e89dd061e00bc0408279004200dc01a81a11302253421e8023059a1fe2040c937043e277408d811d13ee0af419a874f115e0204010414788da123c1e9823f028d0576025813f08da004c24783dd079600a409a821f06520f4c11f80e909be24740a3c43f157619ac256413f828e04fc50884d5141104fe014804b049208fc0ae8037084204fa0aec0290096051c1ee83cb026a087c1948013049208dc0d0815d035611cc0408b8c83570f741e5832903561ffc108830f121605ec48e421193ba05ec4bd41ab842206ac18780810ff20af416789f68357275419989e482bb046c08e8021082e109425841478052012c124823f08ce04fe0ae80b70365012e0d5823f049206b411b813f03421b54025813f0052087c0a382bb18c20f741e983cb07b218941c8421f8236047413b80390041051e10f8249009608dc09f81a100520f741e983cb07b20ca4630814705d20e461c88998828f31841ee83d307960f6431281470723058c343421f827e087a141c5c50b51012e09f804b043f24340b1890a809708fc12481ab035a0f7410f8237027e0684025802907960e4422a832905060c3c36f80810ff1115611f8249035a0e4408d811d0072008463286f08723046c08e82bd050600e462f428392620cd43eb421f884a08dc124813f0342004c20b83dd079609dc2bf413f809600a41ee8249023608fc1e5811d02661a2401b8329004204fc0d581ad043e1bcc37a830f066a24c210fc90503ff0cd437a41ab816e00a209fc279005224544ea830f016e092411f81ad0de502be09980370041012e4ce802902360f2c1ec811d009605bc0b1816b1412013c4dd81330d1200dc5768ba7004227644a48a1507060dc437c404b849208fc05b81ac8053012c01488e708aa02bc09f811b023a05b40bc899d0c06013a014c1ff043e00a41a281aa8423084448a4029823604740148689072106ae10f80af05062454163804b0966116449181ab018912ce0288be08507115402580af027e07fc18782830612004c21f84d713ca27b42478461098a12b42e28aba8507087c02581ff06121154057813f0026092408d8237023a1a240d0860709ae05e44c2421f83fe0c2422a804b015e04fc0098249023608dc08e88c9061e237c34481a10c0e087a0ffc01308aa012c057813f07ba046c1e5811d03fe0a0c46986890652087c2308133087e12cc24784ad048a0f641a488ff0b460ad42768755085512ce471811d02361a2446f82bd05ea22ba141c1ff015e238c22a804b027e004c124823707a60f6409d81a102ee25d446d813508ce2d4c2fe88d1075223ec1cb86e5095e201c19988f283ff012c05787e300961154057813f023604740ff816d02f22434301890a84230ccc49141ff82f200940258455015e04fc1ee83d307960f64108868700a2060c5dc81fe8423012c22a80af027e084408e811b0d1205b41418998842300940288bb900961154057813f0026060c028811d02361a2401282110966198c3378b9d054e1ab44ca466f87a608fc19983350cde123c2308abb0b0215ec3f0466f87ba09241e9823f07960f6408e81af1279198e08e811b0c071a2414144b380a22ff2141c2f517290846028811d02361a2401289b302da26445618b730bf22edc4018401125e0a9c33c8333138d07fe1ee83d307960f64343897700a225d45a985fd12ba08444c4413f923a23ac50489f703fe0144163802507ba046c1e5811d02f22604099868906520bdc4ee87b10ff21cf40108041027e253442480d900ee2eec14141ff8236)))) (q (q (ReplayFast.packedGroup 6 0x2d1460c8b84856b0fcc60342858a320dfa06dc085005a036a109cb690b6508461e183cd03ff146461341cd8a26169a044c1af0366022460b41ab84b230340f1417f8a86161a0adc4ab0b5504fe2a0853a82130c6c19183de81eb119c24240af88d6131204fc5110b51020618f84ac80df00645e140618166008a024c431176d00a616f8016804f2de42d04017863e2b1a009c013002e01840d5806f00f6008c038801700c201bc225807b0046003c040814b03b607640d5806900da012400c824907a608fc1ec818713ee253448e8969126e009c07a80af013e06cc1d48029145903d604289f7089608dc1e5824507b20ce419a8a251412123c2368bbd09da0ad42d484ad06120c7c04987fb0bf22b0a037c18717ed018600b806100de23ac03d87de815f005c0d5846d01022e6c0c3817913ee24dc4b4898104e20144225807b004624740078025010a052c0ec894d019202a42ff86010bf2175c32585f11006102405780770612277415d8ac68103061c2014017887e05fc099807b0046006400b84630102123c33e8aba810305fc03d806100de0204310806102fe01ec0378081004604fc03881cd02b601a4084833901e907360c189b682b70aec5ca4109830624ba07ac45900c205fc03d806f010218cc012802300922f82040c017087e020200bc01700c205fc03d806f004601b4084813e802f005c11f83d308c2170c07a85cd02fe018403d806f002e119c10940f582fe01ec030806f08ce04fc2c08212802f05fc03d8023001e10fc0a5806100de073407a80170906088c1098249047e01a40d9815a839b10fc0bf807b0046003c0a5801900c201bc0998249047e09141ec820d17d604fc034815b0366123c215850909d904fe0b6813e80f700f403d417f80c225d4233817f11a605dc46d80f511fd05fe030897502f21f64233898b01eb10fc400409f849208fc5418c230bf901f6142852680f7112c0ce814880c302f403c802280bf0dc44154029872e20b2009c07b141a017c15d80f513c2004c4c18033087a00a447782f105ce28844fd845702fe270c085896d0cb219245b98bdb02222542014c09f002700a4007803d002500a603081df00be0aec0148a2100f6283417289fb05e223bc028806112a203d44f0836d00fa11140a581db138604146018a38820b15a42ee407d8ac215d42ee815880c301ec506805f0052288417888ef05ca27ec07a89e1088a0aec11b8245146a2f8c31d8bb50c8e28e42318061029608440f2406180be01ec50682e513f60bc447782bb01ea278451a8be30c762ed43238a390c822e3c1b58aed138615b40b883bd134a0e3c0e64029826603d44f0805f00f6283408d83d307960f6408e818711de0b9c4fd81ff146a0dec1b5806100fa0414010896d18b600a2030c07b141a017c0c388ef03fe03d44f082e713f6115c21881330576046c11b8245023a25440188bdb0c762ed432c896d00c2008420b814b021607920ffc05f00f628340c388ef05ce27ec07a89e108620aec5d389c30ade077c4a8828702e60e341c789a514720736103896c81eb01ec506805f05da23bc17581cc80bf01ec506805f018623ba02fc1871442017c4f080f5001e01ec5068b21049208dc0d3817917ea260a02fc0f50092003c0ff805f00c623bc0c38179030628844c189c3088a0ccc0a5405f934a0e440ff80f504920f4c11f83d900be019403081ad13f625b41d0838f104d07fe0ff82d511dd07fe07a8065057e27ea07ac01300f6030450640af85860a9a03dc07b059e02f4490407b91de01ec04fc179130501ee1678921013e269403d80b1072101ee1678921023a00f408d807b0266008413c89fb013e092411f893b035a07fa03dc07b057a25b203dc0f513f602bc04f80eb05d201ec49d42bd813e2694030839080f7092411f80a1066a01cc0d6807b104903d603288ef013e05b44d240af815e0b6447740af815e019416289fa815f0b3c490803d0266046c08e8689057a008204fc11b023a027c07a88ef00c602bc34482bd84f2278415e89fa81eb027c08d811d058e0b444fd89e100e21a2204fc2cf124200f41a080f5009201a4031807100da24ec47789fb12da0cd404f82f7088a052c2108455004e02744a880e517d1115603b85ed176a0e3c152442191de2784199818313850cce0158aed03b6254451a8bfd15350bde0e688ee813f00f41ee83cb023a027c5e8832681eb0b3c490803d0266046c08e802104f227ec174893b066a1cfc08e811b02660b3c490803d004209e41a089fb12760cd434480bd11de060c4e185fd01ea0ccc5a982f6866709e44fd83d307b20ea44b683970ec50ba616780b312410b3e04682cf12760ccc174839182da23ba199c9a500d2008a174c2cf1276023402f8012815f046c08e80ae859f023416788ef05d20cd44fd806500250ba617480a1011a092411b823f034e06b43eb42e9859e23bc046806300250b3e0508341011a01d4062429787f604aa10fc2570b41084e0b689ac835705b40c389a0827f060c4c8406f8046003c03788cb00d204fc11b8249043e04fc011806f119601ac0348067049208fc21f8213035e06ac47f84630aee120a109c13f004601bc465848f08c202b426342118af6120a00bc01700321184257413f80de232c09f88ea8357234446b88e307a608fc12283d911f6) (ReplayFast.packedGroup 6 0xf1c1bd4623806605944c48adf0c460dac5c982889317074c0868a8c931304b40b281cf15bd261e4b68ad702ca2b9a109c3ef042526161f0837a8d2b00cc1b581cf0d29260e55b817d15c926060278b07164625ec019836b0d2b1a54144497b809e2c8c0e78ae892ef2bbc566816515b925d604e81a492db2af415f8ab691c719cc307869f07e6087c04688e292d306f41108a80927b144c49e496784d616f224ac49f0929203e1298b448ffb0974407412584c204922ebc1970bad09261248013092e08dc0d342e984ca0ba2044c7fd0111039e1378bfa819b14640f080e716ee03341c0495f820229ea3a2c95d0e8a0eac3a041e7844e079a4aec3af076a1dca0dfc0dd037d0af615e83f304862ce24acc80d10421b7c40c46198c320ffa239c473085525461ea83c706fd24f612d85ac8427084c1ff436382660d8a3cbc7970306061c4e04363826e068a0dfc363037d078e220844503c5224622182988a3b096c28e85ac8bd70fc42f58126866321bc1dc889c8137026c01041bf837e0cc23eac8630afe227a33bc449052900d601a86768c3318640944069927a22741db889080cf019c03487d4929b20644a4c57f101925061ff8619025524f61d883ab11291ac63558b3f031e099c358493b91b62f9c2bf48c98a0e2322484c3e3121124861f18bad0b5113ee12b860f0d3e0fcc2d0808d1241036627d80d892232d742d048c581fa054c1074585887e111c2c244e9922213a242ac44f0a45214642888c510a9214627c8850926f0ff42e04931843a228a407c4a70a1e169a3c9c3fd188507e613081f88233045c08c8792896b0f8c1bd414d97ae30f425a814d16d6203a428c4f710a1219e130826510cd056e12e815a89d313a42ff492f84ba14142d4492b8342123c494c44b0959036612980d911b5248e2a18bd88b8715142e148c589f62312490c497034924762a98bd8923313ac1b181c6909321242d349159082228c10c885e83ab06ec0ea491384ce122a488c429003e071a486cb3f0d561ac2482c511158920ce5a28b8501a62412417c2550a4d129646d8b611869027e1f1809e83af129441940d981b2075a252c4bd105d08360e1820c87cb0f94252850f0b4916ae1f285ab0b52127c2528bb29217119421549098a221692482c4ef168123fe0a780a103590d7e1af835d038d23ee2968b6491ef054c0d64205840a06b2479c1c3049d00f60c78b55034600f419248ef8a0e2e7a297cb4f16ba14ba475c4450349239e26785a091c7125c19547ff8ffe0f545d848df8a2a141c2ff462188ce188246dc25301b22d12318c0d90c61234612b860f0d3e2342358c2650d6115fe130857e91af104429148d38d3a167a468c3f316be1682466c263183d18760228bd483f303c41fa81f90c3a04a2465c4410a45184642f82171081075e30881d691931454215466f84ae19bc1f94849834e068c418c03d174520b633f882d02f605e452f482d82ee19fa0f0c27d04ee0dea01dc03d007607822ffc4c10bfd20ae23684c490530fec1328128904f096c28f83e30b590a5e1328296901f0f8419783d50705202619a8a84900f12dc05081b0900b0d6c3ffc28b16f9157662185bd07fa11c42ae47fd826e04d40d745b3967616ca3fdcb6302911fe61ad83e105160dea2b1c56303ed01b63f1806d03591f8e0d981ad08da03a2141c25b0a260a0a278c4f10ba51d4e3a9875500411f861348c3a8b3b12742ce47b187c20c9a337c6170f610a6e1eb83c906f900fe14d8be9007e06822ecc41f084a1312284c25716890d861b0853d0a1219ba0c6c18d0bb11f7e25e88888fb72cf444447d994ea05ec52a47d794ae05bc53a468984ae1a223eac1bd04111bce04686f28d5b095c35647b18d5216723cbc8dd030a23b237cc4630ab11bde12b8b450c2e302236fc3f504ca0ad407886de8deb2b5452b817d15551bce2f483f28de3018c074463384d618ca375c36b15c91b9e18885a08a2f06f428b8aa70b2e1b9a374c3e118551b9e0de8aa704ce166410541e78a3203940f3463389861304319452b8b8a151429585a88dcb2d345d446df967604a236ac3c507aa0cba358cc3f17160a5a356c5a116c20fca344c69f0c1e0fcc2d0808d092e2cba28bc2590282145c0f14687823606fc5a3462984ae18a45a2467d88fe145c2c4462996c22e1203ec4e30ac601f211ac243046a0924314467781ba0082337c1c109d901f603e897e8cd71b9c374842a8cc70fe43b246358a862a2a319c259168e2d5c0e0842a8a770f84145853b06f518a65ab8a97049d188603480e8824b03c4092460385fa0bcc0328b7a8bff130c21545fd86ba0dea2fbc193092917c65c285db81a613bc1c045d7898212522bfc0f10a930fd4094453b87aa0c9a293c49d0b4113ce0728380898f0a2c1c0420b885612cc0aa820a857313cc15c44b38a7e152421544b184c61ac2257c5910c6903d617880f488ab09a4620442187f6304a018c03117b5102613a8628880709d42ed435984ea0d620c6c13103190b0e1fd82c2856b098c15a41cd84b607321f9c25702450e460198a9286670b545f14325888a052a191c04517a10ade03882b6829b01140a6431b84ca2cfc35582e885ef30c45b48b3685d30fec16181290a5a03ac1d142e5869e0ffa167cac7064a0682161c2650b650af612b860f0d3e)) (q (ReplayFast.packedGroup 6 0x111414e80290b32165c1e883c907ae04cc296837b073e0dac1c688b30ee611f421542ab91ba1604481428591c2111401485970b26077c467829b0a4215842ba88fd071a0a1a02ac5990b2612b2014c05500520aec1428a7705c10a261ed83c9065201ec1934285850a0a2402080e506490a1614482bb0912015401482850c3a0b82142c3c907ae0a12144c28900aa00a447682cb13f10a2602a802905ba0b2447240bf817e069a02ac0c3057600a41e483d700aa187453b81ff09120a244fa82c914150a2616b82c513f1015602a82cd057e27d202ac9d7058a276a014c2bb055600a401b806504f2092c1ed813300aa02fc05c808b004205140df8698828b092c11c81450296112c0d34055857601541558029069a0adc15d8055055600a41a6820508d6137c144434d863a092c11c89df06460814563846b013a289c0d3804b06990aae02a831d05ba277c0cec31d033a0c8a014c05511c2081423588f505760c7447684d311d20c8c228824b047200a4063c669034d0156169831d05760b54476806505560c7416a88ed00ca00dc13c81330826052c4d18035059a282a01ac12f039209bc12583db017202fc49c891f011601540108035018e253c1b680da863b04cc222831c882716642cb827908e50ef62ca84c4873713544e440818b32164c26f84db11d20204478439189be276a1bac4d7144d0dce2bc8a30833b08142358a2706e6247c0ce84d114450dce102846b144e092c11c808d034e00a41a6c4d714150cd62bb8902863b16642cb827912150c361898bb686031664057c595015d0b8617088e10596275a170c2bf05aa239215bc2d305ae276a152c5670ade2732144c4d514250a06083896a848b26e402e8992842f267c02e89f4840b16642cb813304ee114421541ef88660dac186828083d710c421789e8804f0d3c24e8026839f0dac21c850283530e3422e853882fb15d4273415f84860812084c5950c6502d61f889408153183c34f8121170901360ed8830806700cc0268a708127091411f8208809f0aec01e868c804b009458882cd15f9013616a8afc80670afc1658a6a804b0a74162804e800700f4231800305761212001c5770af600cc0018a61007a0bbc34640038aee15ec05a8a9f009a000c53f802500ee15dc2bd80b5153e024c573838f009a00cc2ba8af3007a15842f685f3176a2e3c0d58659054a0ef456a845902be2bc41758ae90cf22022001c5770af602d454f809315ce0e3c026803316422ba40848a85066a0a94325864f0c0217d403b8003015104262bb857b00662c84574816d15aa19e426b8af0812715dc2bd803300ea02d454f8bdd162a0c24026803d02122ba459681eb14fe2a14012808500ee17bc2fc8092821315dc23185750af600f401980b505c201d45ee8b15068205f414c89cf13a6042418e81cf06e90426019803d05c215dc2ba857b00ea02d45ee829908c62c540be837307c2273c4e981a90212073e1cd82b0835300f4231832d18221894180853d00dd05f603a8bdd05320f845a082b082bf0d941b7829900862a3205ac5770af6081c0b68ad480c70e3c1de40338aee15ec572857515e600cc53083330c8a17d4015806302da2b5403b804d040e2a7a019c0630af615d42bb8af315ca10e43758463016a2ba40198a7f061e0a0431d8bb502fa06a4573806502bd06a601784d715e206ac56a82070cf22a7c542805b066a06a20d5c45f177d05f61c3869715ce0e3c0838a9e806715dc2bd80630aea2b940be8aef15e601ec5588033074e190430281ab02c62b54103810d153e182c54641ab95e601ec4c58ab082fb15dc2bd80b509ba2ba205ac03d08c60bc424240638af615dc572846305762682027cb07057e2c4201ec1cf0886111423f857b08c615dc027803d13060b5415f899114aa152c0b286f514e201c4074403d809e110c2228577007a05dc55b403d807a018c24e804f039e110c222847f085a15ec2ba84630aee0b3415f8981016a152c37889870c462aac1ce8065017e2ad42098a7d153a0164567802f03de116c144862702a102d615f842d0d2e25b434a8b1880c7073c221843f088a15ec2318577161625dc15f806301d22c5c2a58696809f26940e7403d8722073c221843f088a11fc2bd85750aee013c3fa881f035606940c7803d108a02741188881069a02d405f897a816b12640be80b5170606b2027c391039e110c21f844508fe15ec2ba818302ee1fd440f81ab034a00f4422809d042e2204431834d0a96013c15b80bf1329126657182d514b905f60be899c825b00cc0964413956e0dac5684391839e10fc2bb89090ffa1fb41da87f0839f11fc2bb81cf10ea1ff43f341cf888610fc222847f0af615d42318577134e20dc42b8545082610b41c8887710d62d8c25e8acf039e2cc21c8c8770e161c245728af315de2ac427a849d09320e4431d85d3097613145784857906e14b442b821703762bbc375849d10da21a41f0837b06b621bc0fc87c0934f06ac3f346eb8dd62bca4d2c57b0aee11fc221846313422b924b6c443088a2adc4b682d50d2e29524d0c2bf05aa29845568ae6856f08c4119839d056e08224ceca59057e296a4ccc3f107fe2da41614995949e0afc5284983930629aa0bec2d505962b840be8ab29323264452a816514c1264637a8a6b056e0afc538498987aa) (q (ReplayFast.packedGroup 6 0xa401b89d713f209bc21a844500aa2bb40178947140225fc31d805f1002281a02fc45308c2118c23389ff1406266c24684e3025e174a02ac001030626e2024c9b908ce05c44cd4037863a00d41808a27009a13440044035809a136c004402f8b2e164c0824009800200244eb89fd006e239403d8917005e00d44fc802900560c24024863f0bf6200c05c8932806f00d44fc85990b2a13544ff882b02da266a01ac44b00aa00d4472816d13360d4c5ca403585e203d4244899b02d6281c2c089b8801304cc13c831d0012277c511844b0826268c0b688ed006e019401a814a801304cc02f841308962e0c173800880bf05bc0c380c311b101362cc85930512054400089f5063a03da000c001035207640268a0b00be285c031802900f6112c0c3818502de23a44de899f006e2a640208145143601f44a5406383b20004507804d01ed017e0c3818511d22e9c4de404d80020a242228055088a07640d48001053a00a42cc824b0b2e09041e483d70266283c0f58a13009a10ac23184671436267c10b8063123606bc0b6816b11d226f40588ba715da24d450b894b07060ce402f4063886a018c31d8bb517bd013600a8bf503b2000450781eb1426123422c81a9086a09c4014824b04720f242c983d7034e287c14089bd15da1604026894b0706285c1b8897f0ef61ae41708776850300641258241030605ac474899f016206cc36b41eb8b3211841de41d98b3216540ec892700020a2401581eb09ba288a0f5c001051200ac0ec824b047216540f881eb011a069c14080370ff50a0626c800883e3166412582410b2a1314264846d035907ae33c81eb02de061c05888d883d705bc48741d989ae0004144802b09ba28ca03ec1c900f906a600082890b32164c0ec89df088a06a40ec89df0002276c2cc8595099e249c4f341d980020e420d4c4ad13c505464948a0e81ef136c5054063805e0c32015c5990b2624a2000c02b0052165c2c9800101ee277c476805102a2018c22781df0536253c294836d03b604542ee89c1145e05c410389a280c7054401580f713be0004476829d05f200a41e483d706f628ac1b58333116a18ec3208bb5171e191c0318a2f12d6081c4d1817106e627020a8c02b01ee277c14e800105f200a41e4859307ae15840d4837b145622dc2b6836b0aca212c4e08a2f03b205444a741a9889e0f6a07bc00101ee061c47040f7805600042cb85930f2e03dc082c44f03be076c14d852881ef00ac000829d05f200a42cb83c907ae0dec07b844b030e23e41b5816f0e82236437084d511e903de00084db0013061c4784001805600a4000844f03be0f6c5d38009020a03dc0c28942820b00a4015800103be113c1ed8ba70556002207bc029005600040ef844f07b62e9c0048457053618e41b6863b176a03dc082857313a5041614e85990b2e0f442ca83d7073e27341c68bdf0ee623041518245177a12f44e440f7805200ac00081df089e0f6c0c280098ac2277c4a7836d020e25ac1c78bc908020a1a002c38d00120412000c02b00520f241eb837b0002277c5158005050227042b68439071e0a1c086894e800b0dac21c829d00520f442c983d70222253c01886410c0a2e3c08583a112d60e3c557860b09f222fa000c02908ae07ac00089e901ee19644b7810b0002001207bc0290c922dcc0188957022200160c289ca80030004002802908ae15ac0b7899706d62f22002c001000a041c4b0817312c50016085816f12c100062b5845707ae0f241bd8029000a000432c864d0cce03dc1b5836f13d6251427181a903da07c437889b50822010207bc029179100061eb83c906f607ac002856b005203dc085897112ca0dac1c680010bb903de1eb83c906f600142b5802b0b1206141e8829d07ae0e7c4e689b5071a10ba002c45700522a6410380050cb20a12002c4710de207b41eb829d07a2081c1d08a990a5a15ac1a080290b2a19243268b73179e2e3c153805b05560dac1d3800501ed0aae0c289b4854f081c54c8285830a258a07bc38f11820eec4cc80f682a3277c10089a300ba117c2ca897f0c76132c5da81ab070e156c0f681508403165c2ca8471040215620acc5930b2a172a020c041159503364e2818911e100ae222828505560d4c02a815908fa04cc2cb8599088a10ac00e806f0792005419280cd0b2a1314028802b085a10c422c82710052164c19a84bd09720a9c3b687610d6e192427e82b88863164c4f38a3306d61d4424e877a885b10b42bb8575148910b6520857d149100ae14e83d10b2a0f5c296838d073e00ac3c284bd0ec50566155844507b6120c1a9805508c605642168284885f0dac45e442d89061184268802a85c313c431d415987ae0f241bd83d1053a0e7c51b89e305c205621edc5970b26077c14d8520805700a44f38a33147e00ac21a86470c922dcc1d38031147a077c4aa43358b2616543ae878d0efe12744f1836d06d6254c0ef8a36855702ec06084450d1e090412581b300520aac492890706722092155c285088a1a3c0148b9505560c9e0b689a8855717540b6892c850b030c222828500aa0d4c2448b9511b205ac1554285856e0a1447842b7961202fe1258239017d0a16222829d07a20f241eb88e1086a0a1447c82b70906118c1bd839f11fa0b861b58565071a22f215bc2b7066a23f215bc8f911c2) (ReplayFast.packedGroup 6 0xcaa03ec02f00fa19cc040c60f0d3e0fcc189821e80fb01d405c405584f209f436681470da5012e03a80b1005e09dc339805501ed00be025807d00ea00ac13b80bf005e018c33980cb010100be082802f00ea02bc3ba40cb81960ffa082c04b06a600aa017c0bf00fa01d401780cb07fe03d633980c78c1e1a7c284836f170902fe03a83e9005e0ffc339860f0d3e14245c2836f04f609dc1f48075078600bc1ff86730d3e087c24b860f07e602341978063015f031c3a8404b80fa01d4015827904ee09f45838af500960bcc2bb8b05071a1e041cf83fd0f0e17643b284bd1601012e03a8277160e01f405f80af00960f0c06588e307fd032e13c827d07d60fb41f78763028e1dc205fc075005609e413b827d00c60bcc339857707fe0fa41f583ed073e1d8a057c27900ea09dc57a89d913b6045c2cd858f04da0f9c5a683e907fe19c4339860f0d3e14241f98b85043e00b421980af011e126c185865f019613941c4836908120d643b086b9081e0a842f040af970a14241b7875080fb01d412b827b04ee00bc057807d07e6184c30786170ca619cc35483ff043e0efc1f68497062e02c43d8876918161d8203ec08d015e01d4017802b0b36105c13d842904ee02fc07a81050e9e2ec4290807d0ec1041603a802f015e023405f80f504ee095c1f683ff0ce61a7c10f8c0b092e0cac07bc0630ea103d613b87570ed20cac1f68497019b0ffc5b7821e817f01d4063802e815f01d4017802b017e03340468353018e01d405740cd80ea00bc1f9860f0ce602e2063c257004e149c24e83bf062902fe03a8497043e1a9c32a80b987fe0fc41f686ca815f02bc2cd827707ce02c4031867281630ffc1f886c8815f09ec13b832f0eae02bc06986f70a121d4430b86a9170a13bc0f040af84ee09f41db837d0ea100be03a802b04f209dc01780818eca095c00f8019002a00741a986370ea501f627b8b0280eb01d4015407b8eea00d43aa4075868209e413b802e80c7183c34f85f10a1100be04182f480571d1c017802b07fe0fc4363402b805619ca017c74704f209f41a080630d5e186c39f83430e7a00d4025802f0e820f0c1db839f0e92150c36382e90e99018e1a0825704ee183c34f83f3043e0234373849706561cf2028c05106f5017e5b0821e80ab183c34f850906e22e12028c37d009b13bc0698628809709ec13b8c4d0652125c020c08d0d5900de1b5836d0c5100d613d827704fa0f841bd87b1065213bc24b808d0cdd00be13d827704fa1d141f0837b0f620ca42778497011a19bc360402b8d3e183c13b8b850a1213bc069836f07021d02014c27904ee0b641658af4802f07f40fd4009869e0d24457400588f211ec45c4001801200042c985950b96287a000c00108a20c8c1258239002e164c0008451005e165c00285610a4218740ed820505d60a2c014802b009900a600082eb000a15842c985950b8e00d2002c00100aa00a416f80048053000418f802a800b014401b80410002187401781df040a0c8c014824b047200145f48321034d01263398b36800b07241b2818902e6233c47288d9000a11c447e403780021144191824b047200dc176804b018d00de02080010c3a00bc0ed820508a204cc01b8049063a104c02f88ec8093239402489f8806f0004191824b047200dc02080010c3a00bc0ef8205039200a41b2805505d6253c4768005145e11c402fc1711345015600084510646092c11c8017802e031a020c0010c3a00bc0ed82050052014446e804113820c74231846705d601244e6824514ee0d942ee405180020c8c02580be8083000430e802f03b6114409988dd008226e420981751325010601780010c3a076c46e845104ee00a42cc859700a201544e685dd06ca2fa40ba831f132603345de804080ab00bc000861d03b60814234839a809b27144e082a508d2010626689c8806b15bc518402f80020c8c01a845100820f241eb837f17d20c8418f802e806b0004191824b047200d401bcbe90642057201ac0010c3a08e41238a808013137c0048001006a0bbc1ba80b703e100d600480370002081430e802914ee013401a80e506ca072411c824703ca146424489c1129e05ac4d18471145e15a4002404d800229dc563800908a20f5c5d380410cc900de000827f05c60d32004c0090002081426f819d006b27e423084d713fd002614e83410002081430e845107920f5c01a846705f629dc3cb81db001100d6000820508a200d404084d711da118447a403589be135c1938001040a118401b402f849608e40d3400980820dfa000c001006a0c74017807500120d0417e8b82806b00d4000831d005e002426c803782da268a01ac04d00020c7401b8a228003000401a4037830e00be000802f063a00d600483410512137401589fc805f00bc00089f90012000402684d913f900be0178035006e01342cc80af146501360048341051200aa01bc4d3001100d6017827900120d0414480290b32092c2cb82410266288c4ef88ed00f6112c48f841308560c3c23581af0106208a017c279001200a42cc8597026600bc01a803713be289c235842b089e28ac0f786410c0a041c086811312d6253c4e081d10c1500de26c8008806b002426c88ec805f133c004c001009a002424b8035005e00dc06188ec806f0c7415b88e4805f00d402680090002))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4412e808d013a1cc41f986170d5206a20ecc26b049d074e05981a083a3068412e84ac832f08940cb41cf852e201c61f41b387de16d20d5c4ab04ba0d8a0d4c6fd105e1c3a0cec1bb0c6106664be867a832f04041c241898a222d020c2c3fd12450606118820882f715440ac4177868a0cfa0bac51f147505ce2328660820706cc08181ac82e303c410c853304c22d0a0b7c02b158e079a0b4c1970929059e2a8854d00cd01d60c78b7f035a2d5403a81a082bb183c34f883282b30ff42dd41518c1e1a7c2848b4b16a1052e0cc819b049d051e12e892f0ffa2dd4250806680df11a45ba848f00dd01ae03582b2828b123c235806681b7142406d83f2802b005428e413f802a248209ec015119104be00a85aa825b00542ff4111802a237a084c0150211042e00a8234820f005428b4089802a0222082c015027d040e00a86e081ef005410540e7802a12ca065c0151701025600a8094818700545e240bf802a2ef205cc015175901be00a8ba880cf00542154021802a0082032c3fd0a8616ea02ec0650d21016e000805b11ba05dc46a405b800205e40c1897880b3119c378403182b200044c780b900b2281c0378a3100ce256c02d89f1087a0afc018863b176a02fc4d8805d03562f7c1c380e701ee292205fc0b900b2281c0378a3100ce256c000898f00b627c421e82bf006218ec5da80c312060db41eb83c906fa2d4c0658a9912e602fc45940c3842a00044c781670c8e26c452480030401016e00a8059140e01bc51880b90886294c524845d00ce256c000898f0b32165c1e883d7073e0e34061805b0e8619342158bcf08ce26c40b3805d1206042c4b981f317e5030e02c8a070002263c0618163136103de2cb859508c6155a073c57b071a2922065c3d107ae2d4c1d0405b83560aa44d8805b16a625ca037c00102f6263a02cc001131e0164518816901ed0166033895b00b2292405c8001131e11945e98a4503a601bc4f884e3087615940e7868b0bc604b2037c01512b600044c78a4503a6091c11c81e90b32165c1e483d7088610ac1bf836f0e01016605c82150b2e1654237839d12e6040c51880030402032c2ab89b1070e016403781dd03da02e4000898f13e210f4073810f12b501be0818a3108de2ae42cc859700ca01bc481844305aa27c2081c46f02062ab44814103800206044c740f7970626c2065c5970b2a1be2061c015026a16642cb82c9057e28c44f88467088610aa05cc0010172263a033c001131e019c05cc17713a5019e000898f02f20444481403b802a099c0c781bd154e1a1c08e82490076008403388f6808b01141918b2f17a9026e00a8097013501d600a844b0dc100261a880088053020c08a401581721cec014872b002a020c20f841700e902e636285af018619c435580b9187d030e36283fb00521cac041827904ee0bd41a982e50e2500a6014870c8183173409e40bf872e292205cc73b097a1c62058c67f02ee05ec0b18ad2815f24345b84081963e135458d407d84c612ba03dc911187d01d6241866c80c700041258239034500be1a784ae804b03ac00e4015802a00bc38f802507561c8a00ac0150e69017e1a183fe80ab0d1417f8bc680a30d1461b404b82f22a5201bc1bb043214cc0fc403587c60df200ac0150d7d00ae28c84f280530aec20f8417005600a4242803480570aec20f841704f20afc16982cd005600a60618028806b09e413b803515ee0b5c57a403585920b1457f40298576107c20b827904ee00a424282cb05ba0b5457b403387fa0f7a017c51104ee09f425a4029882e107c15d827900520afc169848514dd00a620b841f057609dc13c8a630592299c2408033009e2a8c534838d0e560ed4391871f074a040c1c0402587fa02ba00ec3f104c2186200ac01d04f2005401482bb020e043405b841f082e009416682d3057e00ae2428b0c804b09e413b80250576107c20b802b15ea2a84164838f15fe121c2be804f07020e944ae878080570aec20f841704f209dc16282d7150e2a3c57b868f090e15f457c8afb07020cdc1b787608053007400a827904ee00a40158a63058a2992015c2cd057e29b2014c01d002a0b54014401d803a1caa00fc05f0a11007600a82bb06aa007c339869f043e125c00e80c1018600542cd827b04ee0cbc1f083c3057609e413b83b90e8a00cc3bb80af0b95007e1a0801507fe0ee41d783e907e20fbc02a86d0803b00541da872a80330c5410f4015805e012c00a80370ee9005602580350f0e00bc03a802b003e006400a801d00a20f843a980810d06018c00a801f003a00643a987870b36109420b876501861764256849d097a2c7a031c66d08ea1d9424e84bd09c100d603e804b04f209dc13e80630c3601441e180350f020e7c62d855301d61c1c36782610251014613b827d00a100d61c3802b083e105c13c8277006a01ec24180c305f101ee20f841704ee120c301403584ee012c03a802b04ae166c212841f082e007c00c8015085200743b2803506a61d4c25682ff0a4e127435286a70ca617a418c8509011a034c33583810a322e8c0d2403580961d9403e836500ea095c08b859b0b1e109420b827900f600d417f84ad0a4e127434e8b0f0712197a057c27904fa051a03ec04b0cc61b3a025c075017201f4025802b04ee19cc307869f07e6087c046849706a6) (ReplayFast.packedGroup 6 0x203410c880a847f08fc42188a909fe225211fcbcb108a13dc41e419792be2e0c0cb4239878a18f211ac4a90946019a10bc5131589082e0458c49060a097a104c47d08fe019a0ffc291130907be59f86ab10520b0c075852d03de0e920fbc88b1802216a0f7c609039d07a6440887b186a20e20dbc35b07c207fa0c6c3b7112d05ee0f48aaa82cb1ff40824161820a259a0a3c5c50ffa051c497812d0a82259a0adc4a70942019a0acc2530245051624b86d482630a4c1c041218c1e0af2085c597172d001e003813080a7001c02940db800e036a006c0070019032625f85b108ba0cea051c255004d01de468867280df028c339802d8c1e1a7c00382570a12048c29380c9005a174202ec3e101360a4c34d400b8c1a19c434e83f30dce0ffa003c6c30e520fc435e811704ea09cc02e80070b1e095c1e0865d0c2e1a9c5c281210e39001e02e800b000e1ca43bc83b707561e2411a878280bb001c02e858f0e650176003872907e21af408b827504e619740c686a70ce60ffc037805d09de2e141a4876a80df1af408b872907e209cc13a83c10c2e001c0698209101e0394381405d8d7a001c02e82570e6501761c086bd022e09cc13a872907e21974353800700ba125c10f806f0eb20a2c332874b06b60ebc3c1406f8d7a045c13982750e520fc432e86a7092e087c0c68673000e01ba02ec6bd0e520fc41398275022e0f0430b8123011a25440c6867307fe0d0432e86a7000e24fc02e821f0eb201be02f876a80bb1af439483f104e609d408b83c10c2e048c0c6867307fe0c44388400b800e1ca41f882790d7a045c13a82730f16163c12b8209078219740c680d30c2e1a9c3398123170a16841ff808d0dce13bc090849706821d6c374877c800f0174003835b07c6002c0ad83fd00ee316408585a90a1601bc0ac817b049501be0378145073d042e1fe8231046e170462b813680ef0ff41ad83e30b2616945ba851b046208dc09b8c550b81002e13c82170e5e017400380770e52056c00581db0e0a06ec10c820b00ba001c1f181db0e0a09841fe835b0e520fc435e83ff003a19c433980eb167e18bc3078bd902562d1429685b90b6e15342a880a101a607dc1bf814f0a361bbc08581b682b709e439c40778d7a094c005c3e302ea1bfa003c00704f21ca410b823e800f1ca41f880070d7a1ca408b818d0ce609b41ff400784de09c44f78a05000e287416f81ef001609740ad85a7089a0a52005c7290dc60ed436e400780ba1ca4003800b06921d9a005c729076e0d243af400784f21ca400383490edd001e2b08271140a09bc4f7838704f210340058007080e06d40328543169208c4135846b148e05840978537135e2fa4349898d0bea05944e8811312020b6403b405d8e5208e402e827b0e5d017639483f104f21af408b827504e601741e086170e7214441f186bd0b8a027c484823104a22d14069838106fe11241e685bf0b82123c082405d84f61ca439083af04f21ce428883650b361034137800b000e101413885c5013e24244f78a05148608cc11884490a022e9434581450bea16f403b805d120109ee39083b10e5109e639483ef0d7a09d41398c530ce60ffc30d86af0d8630fc14b83370e2d09de069880e84db082c39441c5838a177a12fc5470a7a019a0c4c0d30311082635e811704ea09cc104425b81060a2c1a982fc849716542e081e5046206ac1ef824789222dd206cc1bb04320362122c3530ffd09062db806e847f1cbc1db871c846b1dac1a48235096e18d437d423d85160d4c4c48328846b2cdc32b823484731c841d5871c846b09c413983ed0675085e2e2873884170d2438b4209954a1422102c0cb00420a4c1be41f3837a088422a4041851607cc277853b1312125c0208bb08403127410f41fd893a00620fdc25b0a2614aa02ec46f00b9063613982750cb504c6098818c83e70f843148b8501a61a9c379869a83e3214442988c309fe231a0f7c31f0ced07b6135848a80eb111c2488066805f00bc03a411b805e046a09bc02f026d067e017819e828b00bc0a24167805e059a037c02f00dd051e0178146807700bc01d409b805e026a00ac02f002904fe017813e827b00bc09e412f805e04ba096c02f025904460178110820f00bc08341ab805e06aa082c02f020903de01780f681cf00bc07340cb805e032a04ac02f012902e601780b880cf00bc0334021805e00820a4c14b029107ae32185a883d305e452b41e782da29520f2c23f07a61702042cb3f0d5620a461682c280a7014c04286a0809f161c027858c8237046c04a824883c3099c2cb859516fe16640c781ad16c602fa03ac267031e06b40a9859304ba01d404a811b11e501d612e859304ce063c1248b9700e9077e1fe85430b8a09ac2df41db87fa076a0a5c0010295057e11d815e83b7040448e418987c606220bec44102f9042e11e810a83a3128c2fb41ab8b261b9207bc26701ed04e609c84e8835309ac2ae41078446041a085c24b0215067e1fe8ba102d2059a09bc3fd02ce16fa04fc5c5013d04d60f38323005504ce12e84ab182900be37686db02661aec01781ab0e6213ec3398715166e1c9a017c1a9084e106409b81330e1e074409b86bb0352125c0098135027202340cf86ad0e62164c127825f04d61cdc05981b10e4e12dc01741a9826604dc35d8363034a)) (q (ReplayFast.packedGroup 6 0xbdc42d415785be0bf42418441087e14ea039c15700e5025e0ca80ab0606025c045420586a62ec201fc0ad007d07fe37880c4839b17140e6406380c61f620c3c1870fad07ee44284bd113107e612687e283e3063c12c843683cb0b745a2401980fe0062054c257015107163d583b70f4906de3e182bd004d068e1a487c482ff202c090c1c502fe1f4c0d182590f76311c4108121102e084428c896912b206dc1ad879910260c6c005412190421e641438c3f04b2089c090861b0ce60a5c1ff83371029068e0e2817f0fa61eec3cc825707e2009c40981a3102e039428c81b7098e20641d788108347068c1d5881883470fc43cc8257004e204c04e836103e6150c40683b510220d4c0f280eb034600720f2cc4904720e9419682ad046905fe0e287d3103e1eec1f8821710260b943388b3f038e144c11385c503f605fc4a641c5903a07143dd83f1077209440f287991022095c0268027102507160e281e5903a0ec440c41c1869e07020e2c1c5103d071e0c98820838b05d412841c3813a03120e0c0f10039068e1a48814833f107446b418989d6071a0a2c3f3043e02340a2418186620ec41d7887282d30d4c02040e187fa18d42a1811101c105861f08204828309a42a28225025f03e4106412b844a0452094c1f115e5042e2c9802f154e02b408d40d987960f4c06c81e4800f001c3f8825d095602745aa881a817f124c05f410584660602068c1c301be034206ec35b01ba0ff40cf82790a9a142c07040ed86a60a2c62540678b8a0f9404f8511121208cc1188ba5093e041403385bd08c2160a070c7f904e1037628d81fe81b709ac2e283e501b604bc11980dd025a05a403340dd8b8a14145d240db8836130c0b040d9848216fa059c23b007f090c0e08102800f21f43e48007007e2294059849d0fbe01ea059c2570f5100fe00381190f921ea440d803f0fe20fec2c880d910be1b7c44d81ef0c1a036c420836101661abc35986b50bce187c41480eb11120bfc1a284bd0cb60cec1ab829d074a0e842a383c30509036e46d880f0312224a01fc7c907f616bc2e688a308f21fc412e818f01b2217c10d84b109de16a42d383e3094e224c01f836f06d61bac0878a9081b300bc05087da816730c444440898b8a02ca00ac25d031e068c5aa826b0b2a1a1c0a080890986130408483cb002902462e281c480f309a42e1401980f20082006c0dd01c20082003c11901b222943e48725114e1ea444482ff068a0fe440d810b10be098412b849d0b1e149c35680190d3a1a9c048808f167e197c2f4857f025204ac28480ed01de0d9c00680db080606ec205800701e5042e45287f1093a004c2ca8aa710820ac444981db11360d1417f82570b1e149c00c869d0d461a9c13f865f0bca17a41ab850901a6042c0b3c54507020df408883c31741042e451893109f211e41c5857081b31f2445387a911120fe440d87f100c2097442f80d91146171404f810b188a224c420893b1135036612e859301b221040b3889b075a14cc4498827092e004c10d81d9037207e206cc26101b200dc449889b06b60ff412f81310c1a2cfc094812b028f03ac05083a30b6e30ca098c3e304a60974407812301a602341bf85a316a9042e2e281cd0a26089c25081310b0d02ce13581470786310c2df84c1026101860c7826b04ba00bc05980ad00c22d5414a810b02b604b40aa81ec838b1f842a28525044a0f341e184c309820714033850f0b0a1692159cc33096e0b8415942b184ae13fc46d8b610b39054612b815080d701ac15842e1853a0cea035c06b05c10b8e2d185fd02b50b862358b8303610b7e17e846505e90b761f7860d0c1e185c35586730d5230fc47383fe849b06540104223804e1fd2083c107049a088a16bcba111f606c2169c0ab015a0082111c22300750b3e11888d084bf09ac1fe8c430b7e15342618593031e09740b3815b1091059e12e826b031e1a1c0b383cb0026092424b80990fa216b404481410a1a04b20b3c26b031e059c59787d10132050412f429b81420a6a005c25700150b261468380856f127406642a3921a234a02fc3ed00bd010e02182a2847b0f8411e41498896052214dc343056d059626e829a826317140b240e381c604c20e2c53f0389057612b815c8077096401d42c586a222c2161c3490f450afe1a4834f10f1064e17b8814832306440c98306857b0fb41f887c482431a7c090418384ae009a0b5c16b15aa05b4530416b830605aa090cc1d02410ae656382cf0345061e0c3816d15b1018e0c381791591005e0c7815500c6005a15bc3ed067d0ace1fe85b7075100ce2ca8032806b0d6c01a42ab887e23aa153c2fb05ea110c5b642a58daa2612151c68106f216b2150cb8317de083a031c597046a018a127c3d9049d02a6054861a8103020414dc4d109b62c720b5c16b14ad0a560d3844b0341093e1eb8919049d095612a82530f590a1e12b8286851322641db88aa850f02a4357417587c605d2142c15b1279059e1fe84a1094e04240b38ba08503183c024427d87da0bfc1a1833c84f72dbc59b4279825a067a123c5cf169106ae12381aa809b1fe4026880484eb0e0456381a484e71f1c3de88db0f2109c61d1839f01fe2ad2137c899108e236c3d7426d90da1e7c46d883683b316540c781d884bf04240444251903a0edc40b424b903a) (q (ReplayFast.packedGroup 6 0x1efc1338155035e2db40c340a58106055a03bc793098204da037c0c5035a054c04a406b815a02ac04180cb01a20b4c1478c4b07020bf40808c5102fa08e2019c81d02fe00d43dd8013076e0fc4019881f102e028c0b488128067014c12e803500d6004c1db82530392205440b8b3707c619cc307862b02b2203c04680d3049209141d8881906b6076c019837f101a092c0c884ef181e0752035c1c70f7500d6035887300d606cc01a806e80932344024406f80a6004c037887510d620dc59b825900ed01be009887510d609ec5a74035823a01ac0d987c107e2014c0c7801304ba005409982b900120ffc339860f04c620dc40783b101a600d4437406b802604841dc806b014a06ac445872d115221841a88b37003a01bc05a40a58772048403581ab0026014c052811d0c2a09ac0c78015026604241aa80b3016a19cc050860f186606b426181ff011a0564421406b80a6029408e83b900c2173c5a4806b0912173c445889d08f606220d5c26110c1062614f8b1282430ee43e5411d823a21dc08e87c105ee21aa08ec121023902be1f780ae82430fbc05283b906a20ffc33886ab0f9630c435580530d6207da021c3e306fe010c1bd411d877222aa084c34b058903fe029818f0026243411880e391a222a2059c18907fd0146110803a80271e4400980b300a21eb412a879907e2028c3d080970f462cdc3388673167e1a7c2cf8c3516a21eac3d284ef01f6038c3d3857f04a21e72028c0b3002607243c880530f3209741f8818f011209ac03081330382093c3d182c30f3a1e8412f82ff00be098433880b5003a2d9c05080eb0565004e3c883f100a61e6c05980ff0f420d3c17286730ca204743d68027093a08ac05a80a1024209640c78c3300261e8c0848051011a0a5208ec79b00a600540bf40ff8f36014c01f817e81671ebc0e68790802b165413580990d0e00541698497094e02cc0098b4681f716541fe835b030a03ec07f811d02c106261a581c480bb0f3c02e4011801e004204cc09903e1036611b80d8819f033c0c4405d878e06aa008c01100b903261fb80c883cb165c0f5415786a60a2c0ab41df888e148a06ac0d51141060642183b1107d03e64568899094a211a048c83d076e210a03fc7bd0f8e12943e6406787e20ffc339860f01b9014e3ca81170122028402982bd0f66019c15f80b507fe17ac116826504c219c433987f716ce183c3f5824d0fd21f9417f827d03b6196c1ca87ee80cf019c07c87b3057a1e5404880a100a61f7406d87ed02e602d41ff82610ce61fd43f287d30d3e2d3c06880ab015a1fcc04d80cb00fd05ce1a082430692077a06dc8db094a183c024888c80cf03e43ca809100ce0d0412183490106036c442828b05ea0bf406f817281b70edc44580db0411019e3d982bd0f2a024405080b507fe08ac339860f02462d1404680d300ce09141388795057a0ffc339860f01ba014c13c883c81bb05fc46d881680cf03e40f280670366019c06e818083cb1e5415e83ff0ce6183c029826d03ca09c646d87ec83cb0ed441e40f981f20d243f540f98f66024405080b504ca1fda068c0f901a103b604180ec83bf010444641c5868e0ee445d409181221f4a0d9c811014b0ee440e40918f2a1ecc1f881c500a602940f287e90fba0b9405182530ce219cc3fa862f0c1e0f8c0488b450fe6034c1d883b90fde1f9c1ad83fd03b600d41bf87e5051a142c13081bb043204b416b40a58f2a1ecc0e280530fba094c0f287eb166e19cc3078123168a023406982450fce0ebc1dc87ef01c21fca048c1df0122029203fc0970a8a090403f82930366038a121c351069221aa07ec22501fa0452106c20d10c905d6138883a81bf020c1a9828b05ea16541ad83fd100a090c15780df023b04740ba42518a8a0902070c35b01c1090e041828b06a6201417a82af019507160e28223902e1e64104c17f11b6183c3398b371029071612887ed00a60714121860f0ce61ecc1f88208838b0eac029879b0f2207143d087a707e2028c17287ad0ce2077c11142518fda1e54029825100a609e43398b370fd509e61db860f018e236c42288431076036c138c2f7108d098e136828110d50946139860f0ce60af40d183fe849b1fb4121c8db0fb9088e355822283f707ec61f4241844a2314133812f0041088e3d787a318621e420d9cbd7008d05d61f083df0606058209ac263056a06cc25e888680a707240bf87b300a604d40ba4209857e0ffa0bac175041107063d583b10f4d05d6029817501ca0fc43f987950fea095c11183b9038108d644f83b1115107063f388050fd1035643286df07562262052c7e50fd207043f740538f66014c05280d503c908263f983b10fdd07963fb82f70fd5073617b87a281eb0a2417b888481af08242c440d584d6171411385130506036c0e683c30b82181c2c6405380a61edc3dc878f0f6a03d459b40538f2a1fd412b82350fee1b643f682dd03ca02a409180d701aa014a11ac0a50fda089c1d583b50fde085c3f3421b915a0bdc446418d831a22a210bc3610a8618d433e812c80a70bdc4148053052d08461e1837e82db29e40b68ade834f111456040a58fda0edc3f94073821a01cc006403f8b2a09ac3438259013a00fc12481d8807f09640c7809d012e07c40d38295007e0082037c0a500dd079612b81e4841b) (ReplayFast.packedGroup 6 0x19cc328860f00420004029825d01122eac2888497004e220c4478c2904fe00ac1c08277108d009e000805304ba2eac010808900160fc41ff86710d562cfc004818f04ca084c05786b1105214b411d820d01d623bc09a83a5055a056a004c0530042063c00583f1002600240998027006a19cc026402780a600840c7800902660004005821b01f600ea004c05300160fc4009800907fe19cc307869f004e002c1f8801300120ffc339860f0002014c0108033111a0bdc01d8197004900ee43a83af113d00ce0b7818f011200cc069880f02e90086111805300420274000802f00a600040058021120a0f84009881f0076208402d86710086013c59f894880b7014c000890500160fc40268012809f151411283e10ce6183c34f8151170a0f340a284ef00f20a4434785888077014c482881f07c20fc42d788110992172c0e8803b041a1b7c021804d82e60ffa021c67302ba206201dc225009e13bc28a813d170a039c34e858b08ce0212010c021057e004c033800a804300ec00080530086013440f82bf00260004041800b07e2014c1ff86710ce62cfc307869f0a120fcc5c280d3011a13bc4a88381051e2084010880d003a15fc075818510310086068812b01fa03ac01080c3024e0284045404d84ba027c41040438326002a020c3b5112d00964568863004a0612013c4fb004e142201dc00b07e2004c00483ff0ce6183c06e800b07e2004c00483ff0ce61a7c307800100a600ec40f8257170a168428483f309de125c069808d04e900ee1f8800907fe19cc12e8511013e010c410881306ae314c17f8814805f020c1a9828b047a081419582df0a0e01d2005c01300a61eec0c781a3057a002c04e81330f9a0ffc0668673092e183c597803504e5002e15e80130f86002c02987bb0f860af43e281a3000202243e784bd07fe01f433887bf16ce0a6c017403587c20274307869f11a213ec0a8819b008a0512019c25d0a220ae41c04027970a2b1c2ed400b83061f32000c041004e014c01980350026002c000803f014a0132000c041004e00ec1f8801300a600cc59a83ff0ce6000412c80e28003009c01d800b000201041f8887f1086028c03740018082009c01d83f10066014c000887f1086028c454400b8082009c0098053006600d4041800b013a0d4c04b80a5018a02b40268099004206fc034404d9086036c44a400b8082009c01d83f1002600cc43f88a9111622ac005805f01fe19ca020c0530066063c099802700760fc40098041035601341358015166a0ffc05a86730142183c3288c330982130c02d884311b6225202dc25d031e0f8c09f80b90b5a125c25382e3020609fc1ae8131109e30a4426404d8082014c019818f0266009c01d81ab07e22cd41ff86710d5622ac60f888a8083014c019818f0266009c01d806104ce2cd405788aa804f00ec1f8801300a600cc0c7805b004e1654135804d0082096404c803f0d0e0afc16981f907fe06b403680710ce6234411a83fd18360632020c05b0b9e0134013803b002600d403783b700fe0d4c0208415047e22141a48b2280ff0fc415f83ff0ce61a7c5a7821f093a20e2037c5cf006609ac01d83f1006a218c4468235031a2cdc1a483fd126e037c338801d096e22045b380eb05fe0b8460d404d8066014c013805b0076004c01a80010b9e2d2402680a500d101361f882bf009a211415b8838809b0fc415f83ff0ce61a7c5a783b1113d012645681831105009e029802704b2016c009803300de22b4024888e804f016c01d83f1002600d41d8806f108e22b407c88a104a6009c026888280df00ec037820d04c2014c01a80830a62108410980a10682070c15f406f80b6004c01d80530066063c01a808304ce00040378157057e0fc41ff80af0ce6211c5ad88ac80df03e403783b7107901be151818c80d7099c0c7808301a201ac037405b8076014c019818f04ba04cc02d826b002a018415f807f106a0604130801d07fa097c1278147016901fe009803b07e200cc029805b031e04cc15f83ff0cea1a1433986510c56183c338862f00c20054135825d04a60edc0ac880f011a034c12481a116aa076409d84970372033c03f8261043230e405a80a1186606b425b814f0ac6138203fc85b10b2217461483e304fe0df202dc0530066063c099805b00fe00ec1f882bf07fe19c4355820d18020a2202dc07f00b6014c019810b012101fe02d803b018205d202dc03b076e03d4009803500a600cc01d818f026609741f185cd16ea16a425084ef027e016c12983f1057e0ffc339860f0c56048c04681a1027630e4106405b831e020c133802f02aa2e1c05d82a7035d00ee3e580530066004c03f87bd01b21f3412b803b007e06da01dc053006603643e6807f0f7a096401a808300261f3c01d87bf18022344357403b8442016c01d40d980a600cc03f87bd002a0304084400184b2063c110803b0002074c0f040b38c3a176a03fc013039202cc03f87c5002602cc3e68b4f0d4e195401a816900be1f0a059c1c900a600cc0c7801304ba04cc3e180b300c20af41db87c707c6036417286730c1e04c41ec835f03b10366030826b04ba063c06c8b750b5207640f284a7027206a40f640b3816604261db87c68167014c01987cf188e063c09987c304ba00d404183e30b9a2dd425384a1027e0b9433886ab1802)))) (q (q (ReplayFast.packedGroup 6 0x1cc0cb8001091200c402e835500320d6c00f8665021e001400e8aea8033065c0028007032e00c402e8b2b003e08fa000c197006202045a4800700020064089801f00a10066000819701022d2402e81010032008c01c8891053230bc5b1806e8033001c110823f1646031c53c4001832e02045a4805d02020d6c0218113021e008c1bf8019047207742aa800080870d6c02e810100860a8408682111835010e0cb808102020454072801d008502060cb8011000e172202ec05d032e001c040841503e61722040c00703b6172202ec05d022608845a48197000e021c0cf8001800a29d400080370186063c5898085171901760cb805d000e1054018801e80bb065c02e8b830202306c1e883a50a9e007c003855f11960074040405d832e0404107854f00ba306c1e88007003e232c42a80b080bb040410785550a9e024c0828197054204540728377011e164c02e8398811f232c42a882c80af095c29386a50d0a194c34e8b670d5612742c7811705fe30c41a284bd07ee01545ac80c902ee30a432f84e10676023c05f839300ae029c60280ce81032bac57280bf15cd0186030804c80a300740404047802208a2021c04314c22ba406080b915ce0774575404394c22b940668ae88047008c58380c714d5008e056804314e500661e183c50031007e0098051006d0066101839e8023001c01380110082029401d84f9006602cc2e78b4f009e004c35185e5075a014c01b818f010a027c29680c5071a259c07684b7015d00460088013020e00da008c54500ca004c017804f009a0fd40198007004e163c0a08269022e01fc008804904020d1424e82ff03fa1a7400f827f0cbe034c1ab816680230894462809b012e0f840118241019600640b08293002204ac02383d5065e02ec0af814b029900d612b869f0a4e012401a803681330264009402b80560caa004c00900750346016853500b502660de82590492063c04c8b2f04ce05240d040cf85760aa2021c2d5008503361688042818f0b6402140c58766010a061c2cb008503061638042817f0b0402140b985b6010a05ac477008502ce032824680bb0f7402e40ad859a010a032c0ad000e01940ed807e815b004c0038065015a038403f40ad80ca01e40098635096e0ff42a180ad045e0a74057c04d007600bc02483f9068a0bfc4178b89067502b603c806500d202a601d805b00a606740194065844e019410b801280cb02a40da8231047601942a1858b08c2078c24240a9800e172c052c013007f005401b402b808a069200ac0990b2a09ac34382d3002a00fc12c8b7f00560234019802f004e028e02a8048814300ec129803281170654627808b035a2d8c21180be813f11e410e85708123061c593808982f6058c0f34087833e2f4a042c267184102062e4802080ff00ec0198053094a009a01cc03917b9015624e80550401000600084c9165101f604a82aa80f3001c0134075919a016a039c0070b9d01c62e7805f004101be0b2808109ae137c592406b965e004a000c00103ad0016000800480d30004308406780020462030c00110cd017e000891480b7000442f40538002224a027c0011135013600087c88093000443e4043800221c2020c001114500ee0008840806f00043f8403380021ea2017c001111100b600088a68057063c4958b54804f000445240258002229c452852f1145002e0788b3f0c5e002a003c001000d008600084150251007600088a3043a2102009c0011035002e09288ff03e90026000885f114600dc3e440018012014c010818f0026002c012809d026600040418353018a028400e803f004e00ac1a48885094a20ea015c013001600240298021004a063c099809d00020d4c04180c50142007401f802707e20ffc33984fb11a2066c30e8a88804f225c06d8844803b086c013801d0692223a00ec2970c3e02a435a81fa8003014c010818f004a04cc00080970012002c1f8801304860ffc339860f0d3e009c01f8263008213ec4688b8514ee08cc0cd84ef028a175c01580c707e20ffc339869f170a183c28482570b1e19c408b871b107a21740e58261003a03bc07980b5010e00b2015c2250a8a0904276814301ed009e1f883ff0ce6086c013868901f1009e0c783f107fe02bc1678672804b0024029802100160fc40098001057e0ffc3388673167e1a7c012802f004e00ac029889701b621140838227042e1f52013c02f00160fc40098027009100be00080250106002c1f88013057e0ffc339860f0012014c010818f04ba0224013826f0132041c113820d01aa00741b081bf01d60b4c08a80d3023e023414a8b550416056c1568072804f002c1f882bf07fe19c4355805300421ac410681ef0269009600583f100260afc1ff86730d3e002402980210002009404480270057234412c820103d1009e44b83b510e90096004802510ee0ed444c402580160fc415f83ff0ce21aac59f80530042099410981cf10521ac42968b8301d608341d28134801300040298009004a0274017402580a6008400583f10026009415f83ff0ce6183c34f88d109f614245c2825901650096004802100160fc4009800100a60afc1ff86710ce62cfc3078027111a086c17b802b004a1f52015c083044a041c2a2884500d6203c0698115017630cc0af84c1022223bc06b402780160fc400982bf07fe) (ReplayFast.packedGroup 4 0xc0d3848317d600dc155897500660234024802f00aa01e2001c01300060894002846704ce054c0068485007a04bc03e8036801b000c002815304ce0044006801b015600dc04a808a801b00140018153044a001c0078029001a032c03f400f802201e40118033044a081c2c384ef170a1a7435580090099000e01b8019000a0164233801f042a00c45cd8bff0c1203a400a800f008e0c940328003009a016c02780f1033205e4526401f8032001402c8467000e00d40c7826b002a188430480e900da003c192803900ca007c038403980d2013402d804f01e2012c525403597fe00160028037016e02f41558083090a11840d880128047001c00885ca800b008c0028007044a00442e5816a80470014008802300262afc489402380e600140b58221012100160098033003200fc01a8073003200140118445011100d600c800700ca01e401c804d00b6013c03f857f006a186a01cc03f003100c62c08072804709ac03b401f87fa306a00cc05b009a006402780f100c2152400c804f01a200bc01683f700c216ca00cc02d00f2006402980790066095c026802d005e01d425e80570d5e01ec01b80490d3e125c04e8c3500d600ea00cc033005e0d6c00c83e100ea05443574019806600bc02b8048801300bc618802c800b00240274001832e)) (q (ReplayFast.packedGroup 3 0x170429685510a9a2fb42b8812d03be0b2405a4003803200540094001800a00dc000803300f200bc005809880030044019800700020134027802d00760994012400180f201cc0008013003a000c024802f00ae00b2001c18f010a046c0418003000e027412d8353082a08fc010802b02da005c0cd8062800b00141128023002201e40198003009a0024357869f170a13bc2c64005801a0012005c08d013a028a002c0130016001401b400b802600641358079006601a401d805b009e02a40dd8037009a09840c7800b0d3a080410f8b850092125c277809d12ea0114152400d80ca0062002c107002a0062001c00508ce) (q (ReplayFast.packedGroup 1 0x1c013804d00b60104017803b001602a42c7826109f22d3c0dd8c250d3a1a8c07980d30c5e18b42f2818b02e230e4027813b07fa06940d082310b7e) (ReplayFast.packedGroup 0 0x37000a0004001805f0142006403980670066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19741 : (runProg 6 (evenMask 217) (s19741,get4 s19741 0) p19741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h56 h64 h72 h76 h80 h84 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u20 Z1208 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1214 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1219 20) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5474 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1395,Z6592,Z1395,Z1395⟩,(R u49 Z2490 49),Z3385⟩,⟨⟨(R u72 Z180 72),(R (R Z5723 u32 32) u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1733,Z7029,Z1733,Z1733⟩,(R Z2675 u120 120),Z3823⟩,⟨⟨(R u76 Z548 76),(R Z6027 u64 64),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u109 Z1905 109),Z7744,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2967,Z4442⟩,⟨⟨(R u20 Z1005 20),Z6378,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R Z2186 u108 108),Z3096,(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5541 u23 23) u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z1442 76),Z6654,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2514 113),Z3491⟩,⟨⟨Z300,(R (R Z5742 u32 32) u96 96),Z300,Z300⟩,⟨Z1784,Z7354,Z1784,Z1784⟩,Z2769,Z3875⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6082,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1963,Z7810,Z1963,Z1963⟩,Z2993,(R (R Z4531 u32 32) u96 96)⟩,⟨⟨(R Z1142 u88 88),Z6426,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R Z2237 u108 108),(R (R Z3182 u46 46) u64 64),(R (R (R Z5139 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5603 u32 32) u96 96) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1492 93),Z6704,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2550 113),Z3637⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5842,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1821,Z7541,Z1821,Z1821⟩,Z2828,(R Z4152 u78 78)⟩,⟨⟨Z927,Z6182,Z927,Z927⟩,Z2030,Z3030,Z4564⟩,⟨⟨(R u93 Z1287 93),Z6512,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R u45 Z2312 45) u46 46),Z3261,(R (R (R Z5258 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5660 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1565 29),(R Z6838 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2602 113),Z3726⟩,⟨⟨(R u76 Z499 76),Z5992,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1847,Z7688,Z1847,Z1847⟩,(R (R u56 Z2861 56) u64 64),(R Z4336 u22 22)⟩,⟨⟨Z988,Z6244,Z988,Z988⟩,(R u109 Z2121 109),Z3052,(R Z4624 u103 103)⟩,⟨⟨Z1354,Z6550,Z1354,Z1354⟩,(R u109 Z2360 109),Z3327,(R Z5436 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5496 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1407,Z6606,Z1407,Z1407⟩,(R u49 Z2498 49),Z3424⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5727 u32 32) u96 96) u103 103) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1737,Z7165,Z1737,Z1737⟩,(R (R Z2679 u84 84) u120 120),Z3848⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z6034,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1924,Z7761,Z1924,Z1924⟩,Z2976,(R (R Z4513 u32 32) u96 96)⟩,⟨⟨(R u20 Z1009 20),Z6394,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u44 Z2191 44),(R Z3102 u108 108),Z4723⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5552 u23 23),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1461 u84 84) u96 96),Z6662,(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,(R u113 Z2518 113),Z3521⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z5750 u32 32) u96 96),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1789,Z7495,Z1789,Z1789⟩,Z2779,Z3879⟩,⟨⟨(R Z747 u16 16),(R Z6098 u64 64),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1972,(R Z7839 u64 64),Z1972,Z1972⟩,Z2997,(R (R (R Z4535 u32 32) u96 96) u112 112)⟩,⟨⟨(R Z1147 u88 88),Z6436,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2241,Z3207,(R (R (R (R Z5143 u32 32) u78 78) u96 96) u112 112)⟩⟩,⟨⟨⟨Z88,Z5608,Z88,Z88⟩,⟨(R u93 Z1496 93),(R Z6712 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2554 113),Z3644⟩,⟨⟨(R u1 Z408 1),Z5954,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u44 Z1826 44),(R Z7556 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R Z2837 u103 103) u120 120),(R Z4220 u79 79)⟩,⟨⟨(R Z932 u84 84),Z6202,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u56 Z2038 56),Z3034,Z4580⟩,⟨⟨Z1307,Z6520,Z1307,Z1307⟩,(R u109 Z2316 109),(R (R Z3313 u96 96) u112 112),(R (R (R (R Z5263 u32 32) u79 79) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5708 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1592 93),Z6846,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2612 113),Z3735⟩,⟨⟨(R Z510 u78 78),Z6000,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1854,(R Z7711 u64 64),Z1854,Z1854⟩,(R u113 Z2928 113),(R (R Z4352 u22 22) u112 112)⟩,⟨⟨(R u20 Z993 20),Z6270,(R u20 Z993 20),(R u20 Z993 20)⟩,Z2146,(R u44 Z3062 44),(R Z4640 u103 103)⟩,⟨⟨Z1358,Z6560,Z1358,Z1358⟩,Z2382,Z3337,(R (R (R Z5455 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5532 u23 23) u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1411,Z6614,Z1411,Z1411⟩,(R u113 Z2506 113),Z3454⟩,⟨⟨Z265,(R (R Z5732 u32 32) u96 96),Z265,Z265⟩,⟨Z1755,(R Z7256 u64 64),Z1755,Z1755⟩,(R u113 Z2713 113),Z3856⟩,⟨⟨(R u76 Z605 76),Z6058,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1940,(R Z7775 u64 64),Z1940,Z1940⟩,Z2984,(R (R Z4519 u32 32) u96 96)⟩,⟨⟨(R u93 Z1076 93),Z6406,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u44 Z2199 44),(R u45 (R u29 Z3121 29) 45),(R (R (R (R Z5062 u32 32) u78 78) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5566 u23 23),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1484 93),(R Z6672 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2525 49),Z3575⟩,⟨⟨(R u72 Z380 72),Z5758,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1812 u103 103),(R Z7521 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2783 u120 120),Z3883⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6130,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1976,(R Z7850 u64 64),Z1976,Z1976⟩,Z3006,(R (R Z4546 u32 32) u96 96)⟩,⟨⟨(R Z1197 u88 88),(R Z6448 u64 64),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u44 Z2248 44),(R Z3232 u64 64),(R Z5148 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5633 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1500,Z6797,Z1500,Z1500⟩,(R u113 Z2558 113),Z3672⟩,⟨⟨Z455,Z5966,Z455,Z455⟩,⟨Z1831,(R Z7565 u64 64),Z1831,Z1831⟩,(R u56 (R u24 Z2844 24) 56),(R Z4244 u79 79)⟩,⟨⟨(R Z962 u23 23),Z6214,(R Z962 u23 23),(R Z962 u23 23)⟩,(R u56 Z2047 56),Z3042,Z4596⟩,⟨⟨Z1323,(R Z6531 u64 64),Z1323,Z1323⟩,(R u109 Z2320 109),Z3317,(R (R Z5289 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5712 u32 32) u96 96) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6855 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2616 113),Z3758⟩,⟨⟨Z531,Z6012,Z531,Z531⟩,⟨Z1863,(R Z7729 u64 64),Z1863,Z1863⟩,Z2947,(R Z4382 u23 23)⟩,⟨⟨(R u20 Z997 20),Z6288,(R u20 Z997 20),(R u20 Z997 20)⟩,Z2156,(R Z3074 u64 64),(R Z4648 u103 103)⟩,⟨⟨Z1370,(R Z6568 u64 64),Z1370,Z1370⟩,(R u45 Z2386 45),Z3353,(R (R (R (R Z5459 u22 22) u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5536 u23 23) u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1417,Z6622,Z1417,Z1417⟩,(R u113 Z2510 113),Z3460⟩,⟨⟨(R u72 Z285 72),(R (R Z5737 u32 32) u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1762,Z7312,Z1762,Z1762⟩,(R u56 Z2736 56),Z3866⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6070,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1948 u46 46),(R Z7795 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2988,(R (R (R Z4524 u32 32) u96 96) u103 103)⟩,⟨⟨Z1128,Z6414,Z1128,Z1128⟩,Z2229,(R u109 (R u93 Z3151 93) 109),(R (R (R (R Z5104 u23 23) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5599 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1488 93),Z6682,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2530 49),Z3620⟩,⟨⟨(R u72 Z386 72),(R Z5780 u112 112),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1817 u103 103),Z7531,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 Z2789 56),Z3946⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6148,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1996,Z3023,(R (R Z4551 u32 32) u96 96)⟩,⟨⟨Z1254,Z6500,Z1254,Z1254⟩,(R u44 Z2259 44),Z3244,(R (R Z5220 u22 22) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5654 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1531 93),Z6829,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2587 49),Z3684⟩,⟨⟨Z478,Z5980,Z478,Z478⟩,⟨(R u44 Z1836 44),(R Z7622 u64 64),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u56 Z2852 56),(R (R (R Z4325 u22 22) u32 32) u96 96)⟩,⟨⟨(R Z983 u84 84),(R Z6230 u64 64),(R Z983 u84 84),(R Z983 u84 84)⟩,Z2107,Z3047,Z4615⟩,⟨⟨Z1347,Z6538,Z1347,Z1347⟩,(R u109 Z2324 109),Z3321,(R (R Z5424 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R (R (R Z5717 u32 32) u96 96) u103 103),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6882 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u56 (R u20 Z2646 20) 56),Z3763⟩,⟨⟨(R u76 Z541 76),Z6020,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1868 u108 108),Z7737,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2959,(R Z4396 u23 23)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z6360,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,Z2182,Z3085,Z4667⟩,⟨⟨Z1383,Z6580,Z1383,Z1383⟩,(R u45 Z2397 45),Z3373,(R Z5464 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5476 u22 22) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1396,Z6596,Z1396,Z1396⟩,(R u49 Z2492 49),Z3413⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R (R Z5724 u32 32) u96 96),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1734,Z7087,Z1734,Z1734⟩,(R (R Z2676 u84 84) u120 120),Z3827⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z6028 u64 64),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u109 Z1906 109),Z7745,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2970,Z4463⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z6382,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,Z2187,(R Z3099 u108 108),Z4687⟩⟩,⟨⟨⟨Z35,(R Z5542 u23 23),Z35,Z35⟩,⟨Z1443,Z6656,Z1443,Z1443⟩,(R u113 Z2515 113),Z3495⟩,⟨⟨Z315,(R (R (R Z5744 u32 32) u96 96) u112 112),Z315,Z315⟩,⟨Z1786,Z7390,Z1786,Z1786⟩,Z2770,Z3876⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z6086,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1967,(R Z7816 u64 64),Z1967,Z1967⟩,Z2994,(R (R Z4532 u32 32) u96 96)⟩,⟨⟨(R Z1143 u88 88),Z6428,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R Z2238 u108 108),Z3195,(R (R (R (R Z5140 u32 32) u78 78) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5605 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1493 93),(R Z6707 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2551 113),Z3639⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5844 u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1822,Z7543,Z1822,Z1822⟩,Z2831,(R (R (R Z4211 u32 32) u79 79) u96 96)⟩,⟨⟨Z928,Z6192,Z928,Z928⟩,Z2032,Z3031,Z4566⟩,⟨⟨(R u93 Z1292 93),Z6514,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2313 109),Z3263,(R (R (R Z5259 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5661 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1566 29),Z6839,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2603 113),Z3729⟩,⟨⟨(R u76 Z500 76),Z5994,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1848,Z7689,Z1848,Z1848⟩,(R u49 Z2895 49),(R Z4343 u22 22)⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z6252,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,(R u109 Z2122 109),Z3054,(R Z4628 u103 103)⟩,⟨⟨Z1355,Z6552,Z1355,Z1355⟩,(R u109 Z2361 109),Z3328,(R Z5441 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5510 u23 23) u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1408,Z6608,Z1408,Z1408⟩,(R u49 Z2499 49),Z3427⟩,⟨⟨Z244,(R (R (R Z5729 u32 32) u96 96) u103 103),Z244,Z244⟩,⟨Z1749,Z7207,Z1749,Z1749⟩,(R (R Z2680 u84 84) u120 120),Z3849⟩,⟨⟨(R u76 Z599 76),Z6046,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1934,(R Z7762 u64 64),Z1934,Z1934⟩,Z2978,(R (R Z4515 u32 32) u96 96)⟩,⟨⟨Z1042,(R Z6398 u64 64),Z1042,Z1042⟩,(R u44 Z2192 44),(R Z3103 u108 108),Z4731⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5559 u23 23) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1468 29),Z6664,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2521 113),Z3564⟩,⟨⟨(R u72 Z329 72),(R (R Z5751 u32 32) u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1791,(R Z7500 u64 64),Z1791,Z1791⟩,Z2780,Z3880⟩,⟨⟨(R Z748 u16 16),Z6118,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1973,(R Z7841 u64 64),Z1973,Z1973⟩,Z2998,(R (R (R Z4536 u32 32) u96 96) u112 112)⟩,⟨⟨Z1193,Z6438,Z1193,Z1193⟩,(R u44 Z2243 44),Z3208,(R (R (R Z5145 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5610,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1497 93),Z6768,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2555 113),Z3645⟩,⟨⟨(R u1 Z415 1),Z5958,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u44 Z1827 44),Z7559,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4224 u79 79) u103 103)⟩,⟨⟨(R Z933 u84 84),Z6204,(R Z933 u84 84),(R Z933 u84 84)⟩,Z2041,Z3035,Z4583⟩,⟨⟨Z1317,Z6524,Z1317,Z1317⟩,(R u109 Z2317 109),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z5265 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5709 u32 32) u96 96) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1594 93),(R Z6847 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2613 113),Z3739⟩,⟨⟨Z512,Z6006,Z512,Z512⟩,⟨Z1856,(R Z7722 u64 64),Z1856,Z1856⟩,(R u113 Z2939 113),(R Z4364 u22 22)⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z6272,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,(R u44 Z2150 44),(R u44 Z3066 44),(R Z4643 u103 103)⟩,⟨⟨Z1359,Z6564,Z1359,Z1359⟩,(R u45 Z2383 45),Z3341,(R (R (R (R Z5456 u22 22) u32 32) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5533 u23 23) u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1412,Z6616,Z1412,Z1412⟩,(R u113 Z2507 113),Z3455⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R (R Z5733 u32 32) u96 96) u112 112),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1756,Z7285,Z1756,Z1756⟩,(R u113 Z2719 113),Z3857⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z6062,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1943,(R Z7786 u64 64),Z1943,Z1943⟩,Z2985,(R (R Z4520 u32 32) u96 96)⟩,⟨⟨(R u93 Z1077 93),Z6408,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2203,(R u109 (R u93 Z3141 93) 109),(R (R (R Z5068 u78 78) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5580 u23 23) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1485 93),Z6676,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2527 49),Z3585⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5768,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1813 u103 103),Z7522,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2784 u120 120),Z3884⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6136,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1983,Z3009,(R (R Z4547 u32 32) u96 96)⟩,⟨⟨(R Z1198 u88 88),Z6494,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u44 Z2250 44),(R Z3234 u64 64),(R (R (R (R Z5211 u22 22) u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5644 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1506 29),Z6798,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2575,Z3675⟩,⟨⟨Z459,Z5974,Z459,Z459⟩,⟨(R u44 Z1832 44),Z7582,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u56 Z2846 56),(R Z4252 u79 79)⟩,⟨⟨Z979,Z6216,Z979,Z979⟩,(R u72 Z2069 72),Z3044,(R Z4602 u112 112)⟩,⟨⟨Z1327,(R Z6532 u64 64),Z1327,Z1327⟩,(R u109 Z2321 109),Z3318,(R (R (R (R Z5420 u22 22) u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R Z5714 u32 32) u96 96),Z139,Z139⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6862 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2617 113),Z3759⟩,⟨⟨(R Z534 u12 12),Z6014,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1865 u108 108),(R Z7731 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2952,(R Z4388 u23 23)⟩,⟨⟨(R u20 Z998 20),(R Z6292 u64 64),(R u20 Z998 20),(R u20 Z998 20)⟩,Z2171,Z3079,Z4652⟩,⟨⟨Z1380,Z6570,Z1380,Z1380⟩,(R u45 Z2394 45),Z3355,(R (R (R Z5461 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5537 u23 23) u32 32) u96 96) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1422 20),Z6624,(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R u113 Z2511 113),Z3462⟩,⟨⟨(R u72 Z286 72),(R (R (R Z5738 u32 32) u96 96) u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1763,Z7318,Z1763,Z1763⟩,Z2742,Z3868⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6072,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1956,Z7803,Z1956,Z1956⟩,Z2989,(R (R Z4525 u32 32) u96 96)⟩,⟨⟨Z1139,Z6416,Z1139,Z1139⟩,Z2232,Z3158,(R (R (R Z5116 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1489 93),Z6684,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2531 49),Z3632⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5793 u103 103),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1818,Z7537,Z1818,Z1818⟩,(R u56 Z2792 56),(R (R (R Z4146 u32 32) u78 78) u96 96)⟩,⟨⟨Z883,Z6150,Z883,Z883⟩,Z1998,Z3026,(R (R Z4552 u32 32) u96 96)⟩,⟨⟨(R u29 Z1255 29),Z6502,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u44 Z2263 44),Z3258,(R (R (R (R Z5224 u23 23) u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5655 u32 32) u96 96) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1533 93),Z6830,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2588 49),Z3703⟩,⟨⟨(R Z483 u12 12),Z5986,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1837,Z7625,Z1837,Z1837⟩,(R u56 (R u24 Z2853 24) 56),(R (R (R Z4326 u22 22) u32 32) u96 96)⟩,⟨⟨(R Z984 u84 84),(R Z6232 u64 64),(R Z984 u84 84),(R Z984 u84 84)⟩,(R u109 Z2110 109),Z3048,Z4619⟩,⟨⟨Z1348,Z6540,Z1348,Z1348⟩,(R u109 Z2325 109),Z3323,(R (R Z5425 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5718 u32 32) u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6951,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u56 (R u20 Z2647 20) 56),Z3765⟩,⟨⟨(R u76 Z542 76),Z6022,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1869 u108 108),Z7738,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2962,(R Z4415 u23 23)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z6362,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,(R Z2183 u108 108),Z3087,Z4668⟩,⟨⟨Z1388,Z6582,Z1388,Z1388⟩,(R u45 Z2398 45),Z3375,(R (R Z5465 u22 22) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5478 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1400,(R Z6599 u64 64),Z1400,Z1400⟩,(R u49 Z2493 49),Z3417⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5725 u32 32) u96 96) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1735,(R Z7127 u64 64),Z1735,Z1735⟩,(R (R Z2677 u84 84) u120 120),Z3829⟩,⟨⟨(R u76 Z593 76),Z6030,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u109 Z1917 109),Z7746,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2973,(R (R Z4471 u32 32) u96 96)⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z6386,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,(R Z2188 u108 108),Z3100,Z4692⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5543 u23 23) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z1449 76),Z6658,(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u113 Z2516 113),Z3496⟩,⟨⟨Z318,(R (R (R Z5745 u32 32) u96 96) u112 112),Z318,Z318⟩,⟨Z1787,Z7490,Z1787,Z1787⟩,Z2777,Z3877⟩,⟨⟨(R Z745 u16 16),Z6088,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1969,Z7833,Z1969,Z1969⟩,Z2995,(R (R (R Z4533 u32 32) u96 96) u112 112)⟩,⟨⟨(R Z1144 u88 88),Z6430,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R Z2239 u108 108),Z3205,(R (R (R Z5141 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5606 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1494 93),(R Z6708 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2552 113),Z3641⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5845 u112 112),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u44 Z1823 44),Z7544,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R (R Z2834 u103 103) u120 120),(R (R (R Z4212 u32 32) u79 79) u96 96)⟩,⟨⟨(R Z930 u84 84),Z6196,(R Z930 u84 84),(R Z930 u84 84)⟩,(R u56 Z2033 56),Z3032,Z4568⟩,⟨⟨(R u93 Z1293 93),Z6516,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2314 109),Z3291,(R (R (R (R Z5260 u32 32) u79 79) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5662 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1569 29),Z6840,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2604 113),Z3730⟩,⟨⟨(R u76 Z501 76),Z5996,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1850,(R Z7696 u64 64),Z1850,Z1850⟩,(R u49 Z2901 49),(R Z4348 u22 22)⟩,⟨⟨(R u20 Z991 20),Z6256,(R u20 Z991 20),(R u20 Z991 20)⟩,Z2136,(R u44 Z3055 44),(R (R Z4632 u103 103) u112 112)⟩,⟨⟨Z1356,Z6554,Z1356,Z1356⟩,(R u109 Z2363 109),Z3333,(R (R (R Z5443 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5521 u23 23) u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1409,Z6610,Z1409,Z1409⟩,(R u49 Z2502 49),Z3451⟩,⟨⟨Z247,(R (R (R Z5730 u32 32) u96 96) u103 103),Z247,Z247⟩,⟨Z1752,(R Z7247 u64 64),Z1752,Z1752⟩,(R u49 Z2682 49),Z3854⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z6050,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1936,Z7770,Z1936,Z1936⟩,Z2979,(R (R Z4516 u32 32) u96 96)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z6399 u64 64),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u44 Z2197 44),(R Z3104 u108 108),Z4732⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5560 u23 23) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1476 29),Z6666,(R u29 Z1476 29),(R u29 Z1476 29)⟩,Z2522,Z3566⟩,⟨⟨(R u72 Z332 72),(R (R Z5752 u32 32) u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1799,Z7514,Z1799,Z1799⟩,(R Z2781 u120 120),Z3881⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6120,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1974,Z7844,Z1974,Z1974⟩,Z2999,(R (R Z4541 u32 32) u96 96)⟩,⟨⟨(R Z1195 u88 88),(R Z6446 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u44 Z2245 44),Z3209,(R (R (R Z5146 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5622,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1498 93),(R Z6778 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2556 113),Z3647⟩,⟨⟨(R u65 Z441 65),Z5962,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u44 Z1829 44),(R Z7560 u64 64),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u56 Z2841 56),(R Z4232 u79 79)⟩,⟨⟨Z934,Z6210,Z934,Z934⟩,(R u56 Z2042 56),Z3037,Z4588⟩,⟨⟨Z1321,Z6528,Z1321,Z1321⟩,(R u109 Z2318 109),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z5266 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5710 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1659,Z6848,Z1659,Z1659⟩,(R u113 Z2614 113),Z3741⟩,⟨⟨Z524,Z6008,Z524,Z524⟩,⟨Z1857,Z7725,Z1857,Z1857⟩,Z2942,(R (R (R Z4378 u23 23) u32 32) u96 96)⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z6274,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,(R u44 Z2151 44),(R u44 Z3068 44),(R Z4644 u103 103)⟩,⟨⟨Z1360,(R Z6566 u64 64),Z1360,Z1360⟩,(R u45 Z2384 45),Z3351,(R (R (R Z5457 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5534 u23 23) u32 32) u96 96) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1413,Z6618,Z1413,Z1413⟩,(R u113 Z2508 113),Z3456⟩,⟨⟨(R u72 Z276 72),(R (R Z5735 u32 32) u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1759,Z7309,Z1759,Z1759⟩,Z2731,Z3860⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z6066,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1945 u46 46),Z7789,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2986,(R (R (R Z4522 u32 32) u96 96) u103 103)⟩,⟨⟨(R u93 Z1082 93),Z6410,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2204,(R u109 (R u93 Z3147 93) 109),(R (R (R (R Z5091 u22 22) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5587 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1486 93),Z6678,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2528 49),Z3589⟩,⟨⟨(R u72 Z383 72),Z5771,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1814 u103 103),Z7523,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2786 u120 120),Z3885⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6140,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1984,Z3018,(R (R Z4548 u32 32) u96 96)⟩,⟨⟨(R Z1199 u88 88),Z6496,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u44 Z2253 44),(R Z3235 u64 64),(R (R (R Z5214 u22 22) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5645 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1507 29),(R Z6805 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2577 49),Z3677⟩,⟨⟨Z466,Z5976,Z466,Z466⟩,⟨(R u44 Z1833 44),(R Z7587 u64 64),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u56 (R u24 Z2847 24) 56),(R (R Z4314 u22 22) u23 23)⟩,⟨⟨Z980,Z6220,Z980,Z980⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3045,(R Z4604 u112 112)⟩,⟨⟨Z1329,Z6534,Z1329,Z1329⟩,(R u109 Z2322 109),Z3319,(R (R Z5421 u22 22) u23 23)⟩⟩,⟨⟨⟨Z141,(R (R Z5715 u32 32) u96 96),Z141,Z141⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6873 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2628,Z3761⟩,⟨⟨(R Z536 u12 12),Z6016,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1866 u108 108),Z7733,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2953,(R (R Z4392 u23 23) u103 103)⟩,⟨⟨(R u20 Z999 20),Z6350,(R u20 Z999 20),(R u20 Z999 20)⟩,Z2180,Z3080,(R Z4656 u112 112)⟩,⟨⟨Z1381,Z6572,Z1381,Z1381⟩,(R u45 Z2395 45),Z3359,(R (R (R Z5462 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5539 u23 23) u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1428 20),(R Z6627 u64 64),(R u20 Z1428 20),(R u20 Z1428 20)⟩,(R u113 Z2512 113),Z3463⟩,⟨⟨(R u72 Z289 72),(R (R Z5740 u32 32) u96 96),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1765,(R Z7319 u64 64),Z1765,Z1765⟩,(R u56 Z2748 56),Z3873⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6078,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1957,Z7804,Z1957,Z1957⟩,Z2990,(R (R Z4527 u32 32) u96 96)⟩,⟨⟨Z1140,Z6418,Z1140,Z1140⟩,Z2235,(R Z3180 u64 64),(R (R (R Z5127 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5601 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1490 93),Z6692,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2532 49),Z3633⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5840,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1819,(R Z7538 u64 64),Z1819,Z1819⟩,(R u56 Z2795 56),(R (R (R Z4147 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z908 u22 22),Z6154,(R Z908 u22 22),(R Z908 u22 22)⟩,Z1999,Z3028,Z4556⟩,⟨⟨(R u93 Z1281 93),Z6504,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u44 (R Z2266 u12 12) 44),Z3259,(R (R (R Z5236 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5656 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1535 93),Z6831,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2589 49),Z3704⟩,⟨⟨(R u76 Z488 76),Z5988,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u44 Z1838 44),(R Z7626 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u56 (R u24 Z2856 24) 56),(R Z4331 u22 22)⟩,⟨⟨(R Z985 u84 84),Z6238,(R Z985 u84 84),(R Z985 u84 84)⟩,(R u109 Z2115 109),Z3049,Z4620⟩,⟨⟨Z1349,Z6546,Z1349,Z1349⟩,(R u109 Z2326 109),Z3324,(R (R (R Z5432 u22 22) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (R Z5720 u32 32) u96 96) u112 112),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6958 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2662,Z3767⟩,⟨⟨(R u76 Z546 76),Z6024,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1870 u108 108),(R Z7740 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2963,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u20 Z1003 20),Z6366,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R Z2184 u108 108),Z3089,Z4671⟩,⟨⟨Z1391,Z6584,Z1391,Z1391⟩,(R u109 Z2420 109),Z3382,(R Z5467 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5482 u22 22) u103 103),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1406,(R Z6600 u64 64),Z1406,Z1406⟩,(R u49 Z2497 49),Z3422⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5726 u32 32) u96 96) u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1736,Z7128,Z1736,Z1736⟩,(R Z2678 u84 84),Z3830⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6032,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1920 u103 103),(R Z7747 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2975,(R Z4496 u112 112)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z6390,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,Z2189,(R Z3101 u108 108),(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5545 u23 23),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z1455 76),Z6660,(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u113 Z2517 113),Z3498⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R (R Z5746 u32 32) u96 96) u112 112),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1788,Z7493,Z1788,Z1788⟩,Z2778,Z3878⟩,⟨⟨(R Z746 u16 16),Z6090,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1971,Z7835,Z1971,Z1971⟩,Z2996,(R (R (R Z4534 u32 32) u96 96) u112 112)⟩,⟨⟨(R Z1145 u88 88),Z6434,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R Z2240 u108 108),Z3206,(R (R (R Z5142 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z5607 u32 32) u96 96),Z87,Z87⟩,⟨(R u93 Z1495 93),(R Z6711 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2553 113),Z3642⟩,⟨⟨Z406,(R Z5866 u112 112),Z406,Z406⟩,⟨Z1825,(R Z7545 u64 64),Z1825,Z1825⟩,(R (R Z2836 u103 103) u120 120),(R Z4216 u79 79)⟩,⟨⟨(R Z931 u84 84),Z6200,(R Z931 u84 84),(R Z931 u84 84)⟩,Z2035,Z3033,(R Z4572 u112 112)⟩,⟨⟨Z1304,Z6518,Z1304,Z1304⟩,(R u109 Z2315 109),(R (R Z3311 u112 112) u120 120),(R (R (R Z5261 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5701 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1590 93),Z6842,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2605 113),Z3733⟩,⟨⟨Z505,Z5998,Z505,Z505⟩,⟨Z1851,(R Z7704 u64 64),Z1851,Z1851⟩,(R u113 Z2921 113),(R (R Z4350 u22 22) u112 112)⟩,⟨⟨(R u20 Z992 20),Z6262,(R u20 Z992 20),(R u20 Z992 20)⟩,Z2145,(R u44 Z3060 44),(R Z4639 u103 103)⟩,⟨⟨Z1357,Z6556,Z1357,Z1357⟩,(R (R Z2381 u78 78) u112 112),Z3335,(R (R (R Z5454 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5526 u23 23),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1410,Z6612,Z1410,Z1410⟩,(R u49 Z2505 49),Z3452⟩,⟨⟨Z256,(R (R (R Z5731 u32 32) u96 96) u103 103),Z256,Z256⟩,⟨Z1753,Z7248,Z1753,Z1753⟩,(R u113 Z2708 113),Z3855⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z6052,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1937,Z7771,Z1937,Z1937⟩,Z2983,(R (R Z4518 u32 32) u96 96)⟩,⟨⟨(R u93 Z1070 93),(R Z6400 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u44 Z2198 44),(R u45 (R u29 Z3115 29) 45),(R (R (R Z5058 u22 22) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5561 u23 23) u103 103) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1483 29),Z6668,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2524 49),Z3572⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5753 u103 103),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1800,Z7516,Z1800,Z1800⟩,(R Z2782 u120 120),Z3882⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6126,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1975,Z7846,Z1975,Z1975⟩,Z3005,(R (R Z4543 u32 32) u96 96)⟩,⟨⟨(R Z1196 u88 88),(R Z6447 u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u44 Z2247 44),Z3211,(R (R (R Z5147 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5629 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1499 93),Z6796,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2557 113),Z3651⟩,⟨⟨(R u65 Z452 65),Z5964,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1830,(R Z7563 u64 64),Z1830,Z1830⟩,(R u56 Z2843 56),(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z936,Z6212,Z936,Z936⟩,(R u56 Z2044 56),Z3041,(R Z4592 u103 103)⟩,⟨⟨Z1322,(R Z6530 u64 64),Z1322,Z1322⟩,(R u109 Z2319 109),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z5267 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5711 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6850,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2615 113),Z3756⟩,⟨⟨Z529,Z6010,Z529,Z529⟩,⟨Z1860,(R Z7726 u64 64),Z1860,Z1860⟩,Z2946,(R (R (R Z4379 u23 23) u32 32) u96 96)⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z6284,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,(R u44 Z2152 44),(R u44 Z3072 44),(R Z4647 u103 103)⟩,⟨⟨Z1368,(R Z6567 u64 64),Z1368,Z1368⟩,(R u45 Z2385 45),Z3352,(R (R (R Z5458 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5535 u23 23) u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1415 20),Z6620,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u113 Z2509 113),Z3458⟩,⟨⟨(R u72 Z277 72),(R (R Z5736 u32 32) u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1761,Z7311,Z1761,Z1761⟩,Z2734,Z3861⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6068,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1946 u46 46),(R Z7790 u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2987,(R (R (R Z4523 u32 32) u96 96) u103 103)⟩,⟨⟨(R u93 Z1083 93),Z6412,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2209,(R u109 (R u93 Z3150 93) 109),(R (R Z5093 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5598 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1487 93),Z6680,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2529 49),Z3613⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5772,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1815,(R Z7530 u64 64),Z1815,Z1815⟩,Z2787,(R Z3942 u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6146,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1987,Z3020,(R (R Z4550 u32 32) u96 96)⟩,⟨⟨Z1200,Z6498,Z1200,Z1200⟩,(R u44 Z2254 44),Z3242,(R (R Z5215 u22 22) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5653 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1510 29),(R Z6817 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2578 49),Z3680⟩,⟨⟨Z477,Z5978,Z477,Z477⟩,⟨(R u44 Z1835 44),(R Z7604 u64 64),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u56 (R u24 Z2850 24) 56),(R (R Z4316 u22 22) u23 23)⟩,⟨⟨Z981,Z6224,Z981,Z981⟩,Z2083,Z3046,Z4612⟩,⟨⟨Z1330,Z6536,Z1330,Z1330⟩,(R u109 Z2323 109),Z3320,(R (R (R Z5423 u22 22) u23 23) u103 103)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z5716 u32 32) u96 96),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6876,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u56 Z2645 56),Z3762⟩,⟨⟨Z538,Z6018,Z538,Z538⟩,⟨Z1867,Z7735,Z1867,Z1867⟩,Z2958,(R Z4395 u23 23)⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z6358,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,Z2181,Z3083,Z4664⟩,⟨⟨Z1382,Z6578,Z1382,Z1382⟩,(R u45 Z2396 45),Z3372,(R (R (R Z5463 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5540 u23 23) u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1436 u12 12) u32 32),(R Z6628 u64 64),(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,(R u113 Z2513 113),Z3465⟩,⟨⟨(R Z298 u78 78),(R (R Z5741 u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1770,(R Z7352 u64 64),Z1770,Z1770⟩,Z2768,Z3874⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z6080,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1962,Z7808,Z1962,Z1962⟩,Z2991,(R (R Z4528 u32 32) u96 96)⟩,⟨⟨Z1141,Z6420,Z1141,Z1141⟩,(R Z2236 u108 108),(R (R Z3181 u46 46) u64 64),(R (R (R Z5138 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5602 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1491 93),Z6696,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2549 113),Z3635⟩,⟨⟨(R u72 Z392 72),Z5841,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u44 Z1820 44),Z7540,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2804,(R (R (R Z4148 u32 32) u78 78) u96 96)⟩,⟨⟨Z926,Z6156,Z926,Z926⟩,Z2001,Z3029,(R Z4560 u103 103)⟩,⟨⟨(R u93 Z1286 93),Z6510,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2303 45),Z3260,(R (R (R Z5247 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5658 u32 32) u96 96) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1553,Z6833,Z1553,Z1553⟩,(R u49 Z2591 49),Z3706⟩,⟨⟨(R u76 Z489 76),Z5990,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1845,(R Z7631 u64 64),Z1845,Z1845⟩,(R u56 (R u24 Z2859 24) 56),(R Z4334 u22 22)⟩,⟨⟨(R Z986 u84 84),Z6242,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u109 Z2116 109),Z3050,(R Z4623 u103 103)⟩,⟨⟨Z1353,Z6548,Z1353,Z1353⟩,(R u109 Z2328 109),Z3326,(R Z5434 u22 22)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R (R Z5722 u32 32) u96 96),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1712,(R Z6991 u64 64),Z1712,Z1712⟩,Z2668,Z3773⟩,⟨⟨(R u76 Z547 76),(R Z6026 u64 64),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u45 Z1873 45),Z7742,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2965,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R u20 Z1004 20),Z6368,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R Z2185 u108 108),Z3093,Z4672⟩,⟨⟨Z1394,Z6588,Z1394,Z1394⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3384,(R (R Z5473 u22 22) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19741 ok19741)
