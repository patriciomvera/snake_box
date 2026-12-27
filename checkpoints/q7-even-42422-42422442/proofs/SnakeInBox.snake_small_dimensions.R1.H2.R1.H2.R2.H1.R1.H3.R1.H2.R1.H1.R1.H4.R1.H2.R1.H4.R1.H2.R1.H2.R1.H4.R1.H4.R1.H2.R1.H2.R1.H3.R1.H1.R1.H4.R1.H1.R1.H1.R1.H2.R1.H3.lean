import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s28069 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 783720904101576748) (lf 286725) (lf 286725)) (node (lf 134702591025301) (lf 783718699374067752) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510321741) (lf 137999715434504) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968363734) (lf 90163174998024) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 98966046916740) (lf 1080981565829988387) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466523) (lf 918828887218683948) (lf 1466523) (lf 1466523)) (node (lf 15906676933) (lf 129752774836238) (lf 15906676933) (lf 15906676933)) (node (lf 141304358969569) (lf 140748628738062) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125906229436549) (lf 117659824472116) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 7896107282434980642868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792478797) (lf 91269867372582) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359031) (lf 1153029267752779812) (lf 3359031) (lf 3359031))) (node (node (lf 59926403915789) (lf 139654889193596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1974473) (lf 9371909869724328706120) (lf 1974473) (lf 1974473)) (node (lf 141303419347177) (lf 1107993270875504708) (lf 141303419347177) (lf 141303419347177)) (node (lf 3449251) (lf 8707908146763358076998) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 1135014320024813612) (lf 872488965) (lf 872488965)) (node (lf 11437512780695877238806) (lf 9371846801737359360040) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8523603999) (lf 138004682096648) (lf 8523603999) (lf 8523603999)) (node (lf 136905775456441) (lf 129749620228104) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118208171532423) (lf 131951999451166) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 9150593961442522431532) (lf 16980091061) (lf 16980091061)) (node (lf 16040927463) (lf 101165002874900) (lf 16040927463) (lf 16040927463)) (node (lf 9482761497348356702400) (lf 101165002260500) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 100616656707719) (lf 109964048269376) (lf 100616656707719) (lf 100616656707719)) (node (lf 127008023060679) (lf 9298167918430513791028) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057627309) (lf 1107976778201088038) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195205) (lf 7305793449980110340134) (lf 3195205) (lf 3195205))) (node (node (lf 91277957943850287122169894) (lf 783713202218582046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7986667543) (lf 9298167931624653324364) (lf 7986667543) (lf 7986667543)) (node (lf 68727329415253) (lf 1062977065811017832) (lf 68727329415253) (lf 68727329415253)) (lf 13086867491))) (node (node (node (lf 4764803079) (lf 864790095440904244) (lf 4764803079) (lf 4764803079)) (node (lf 106115288719541) (lf 9372026945722454507560) (lf 106115288719541) (lf 106115288719541)) (node (lf 106994141370981130044981282) (lf 10402267148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089211) (lf 1062958370958917640) (lf 2089211) (lf 2089211))) (node (node (lf 1269907) (lf 95669054717996) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 8855337970971087274030) (lf 12953575583) (lf 12953575583)) (node (lf 108807456308923179341512744) (lf 101165472858134) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244301) (lf 828753600967917590) (lf 3244301) (lf 3244301))) (node (node (lf 57727649128487) (lf 13690896460) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 8265105215404137693238) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324303) (lf 134150821412912) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359067) (lf 1062958370958917680) (lf 3359067) (lf 3359067))) (node (node (lf 62126769446959) (lf 900806792530427934) (lf 62126769446959) (lf 62126769446959)) (node (lf 712777) (lf 1008923970718318676) (lf 712777) (lf 712777)) (node (lf 139104664461493) (lf 140753327317100) (lf 139104664461493) (lf 139104664461493)) (lf 1597524))) (node (node (node (lf 9887797121270128132100) (lf 1117002671837872200) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 499763) (lf 819749695416352812) (lf 499763) (lf 499763)) (node (lf 1876069) (lf 138005219033100) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902529086) (lf 91262686642188) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1368227) (lf 105564793733166) (lf 1368227) (lf 1368227)) (node (lf 17248559295) (lf 9371909855430677545006) (lf 17248559295) (lf 17248559295)) (node (lf 136904835670185) (lf 138001058660388) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326247) (lf 828753601907441700) (lf 3326247) (lf 3326247))) (node (node (lf 1400875) (lf 16912449620) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 9298239982621621616704) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 134152767889524) (lf 1974385) (lf 1974385)) (node (lf 3342697) (lf 1062977067757174888) (lf 3342697) (lf 3342697))) (node (node (lf 8929043885775664726162) (lf 9371954882630858309662) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810643) (lf 9150666047623862812768) (lf 1810643) (lf 1810643)) (node (lf 113038991888536552793096246) (lf 129749619949576) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1144003926154002462)))) (node (node (node (node (lf 1138821) (lf 864785697394393132) (lf 1138821) (lf 1138821)) (node (lf 9002857885867424759972) (lf 9150368779262130241576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369933) (lf 16844718088) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957162926262) (lf 140748494503944) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 2080563219) (lf 1144052856904466556) (lf 2080563219) (lf 2080563219)) (node (lf 2056347) (lf 9150503889449974857772) (lf 2056347) (lf 2056347)) (node (lf 15369543845) (lf 135250333057038) (lf 15369543845) (lf 15369543845)) (node (lf 141304224751857) (lf 17181376526) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8412526037914533249156) (lf 138550545711156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878649893058) (lf 9298059832039456702516) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68726792233005) (lf 882796796832153638) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359035) (lf 9076861023945032040484) (lf 3359035) (lf 3359035))) (node (node (lf 129753983303844) (lf 8264898036627138740254) (lf 129753983303844) (lf 129753983303844)) (node (lf 16309215443) (lf 9298239987019668127816) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837160) (lf 1044943975603830854) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3391869) (lf 1153051260267364422) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483134469) (lf 864786796906020910) (lf 2483134469) (lf 2483134469)) (node (lf 105015777091751) (lf 1008898681950814248) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038111) (lf 138005219033096) (lf 14967038111) (lf 14967038111)) (node (lf 141303956185273) (lf 107764488110088) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 963857191810515078) (lf 94569274638376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592311) (lf 9372026947921477763116) (lf 4362592311) (lf 4362592311)) (node (lf 16577847527) (lf 891797948303196180) (lf 16577847527) (lf 16577847527)) (node (lf 3219847) (lf 1071957876316946452) (lf 3219847) (lf 3219847))) (node (node (lf 127005875364007) (lf 131954281152576) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 8265006136212335362102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127393965) (lf 12349300784) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342661) (lf 107764488110128) (lf 3342661) (lf 3342661))) (node (node (lf 131404458746023) (lf 9371729702649489375262) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804116164759) (lf 9372081008709192351820) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528305913909) (lf 1099005862830047336) (lf 66528305913909) (lf 66528305913909)) (lf 13087637548))) (node (node (node (lf 4764917767) (lf 1116991674574110772) (lf 4764917767) (lf 4764917767)) (node (lf 136902151184567) (lf 7895990184446622285868) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876163) (lf 107762541953036) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675347516) (lf 1062977062656868360) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960982613777399830) (lf 109962706092076) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 918829987132964910) (lf 17114325175) (lf 17114325175)) (node (lf 136905372803303) (lf 891797948437413910) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408159) (lf 101165136478230) (lf 3408159) (lf 3408159))) (node (node (lf 57727112224777) (lf 139651667968076) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012103) (lf 9371954895824997842998) (lf 15638012103) (lf 15638012103)) (node (lf 140203907735787) (lf 17181138992) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408225) (lf 140753326932016) (lf 3408225) (lf 3408225))) (node (node (lf 62126769446953) (lf 9298077834343338311710) (lf 62126769446953) (lf 62126769446953)) (node (lf 696393) (lf 1080987063388209236) (lf 696393) (lf 696393)) (node (lf 1117027414004498612) (lf 1108016360619688046) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 15033983072))) (node (node (node (lf 1543675923) (lf 112163272949836) (lf 1543675923) (lf 1543675923)) (node (lf 417835) (lf 9297978762848117375020) (lf 417835) (lf 417835)) (node (lf 7047258149) (lf 90170355646478) (lf 7047258149) (lf 7047258149)) (node (lf 141304358953199) (lf 17181376524) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 29140078370853) (lf 11677630510) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 9372062977818008420398) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9150634525732254580904) (lf 1044925283906158628) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359023) (lf 891802890870849572) (lf 3359023) (lf 3359023))) (node (node (lf 7181033515) (lf 136353804124246) (lf 7181033515) (lf 7181033515)) (node (lf 43435743043599) (lf 1080973869248528456) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695729) (lf 17181376667) (lf 62129722695729) (lf 62129722695729)) (node (lf 3285391) (lf 140753327554668) (lf 3285391) (lf 3285391))) (node (node (lf 64324987297813) (lf 6420241649148895789096) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 9372081028500401651824) (lf 1827027) (lf 1827027)) (node (lf 140204444672231) (lf 101165002031112) (lf 140204444672231) (lf 140204444672231)) (lf 810740302842593320)))) (node (node (node (node (lf 1138823) (lf 918841537910636588) (lf 1138823) (lf 1138823)) (node (lf 9002857885867424645268) (lf 8265006128515753967656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826911) (lf 138001863180296) (lf 1826911) (lf 1826911)) (node (lf 8121147509) (lf 891803990382395400) (lf 8121147509) (lf 8121147509))) (node (node (lf 5838921751) (lf 98966650126366) (lf 5838921751) (lf 5838921751)) (node (lf 8389140541) (lf 1080958476085739564) (lf 8389140541) (lf 8389140541)) (node (lf 7986815079) (lf 698140415546802196) (lf 7986815079) (lf 7986815079)) (node (lf 141304224686273) (lf 675621311187435540) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 30239321546759) (lf 12214452278) (lf 30239321546759) (lf 30239321546759)) (node (lf 1026932878448541828) (lf 1008905279020580916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507057873069) (lf 1044926383417786406) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375425) (lf 882796790993518630) (lf 3375425) (lf 3375425))) (node (node (lf 1433647) (lf 6641602572536254922782) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 112155823816780) (lf 6241820741) (lf 6241820741)) (node (lf 16443662547) (lf 1071965573368102982) (lf 16443662547) (lf 16443662547)) (node (lf 3539325) (lf 1153052362060709992) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074183301) (lf 900827139535339566) (lf 11074183301) (lf 11074183301)) (node (lf 100617327796375) (lf 963862685006069800) (lf 100617327796375) (lf 100617327796375)) (node (lf 17248821471) (lf 16844439564) (lf 17248821471) (lf 17248821471)) (node (lf 1121531563521933496) (lf 130854232637448) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7896026205551422750854) (lf 109962437656616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 819750795330633774) (lf 4228309039) (lf 4228309039)) (node (lf 16577781927) (lf 1062934734143586324) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 8781532965983954173972) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 13422461000) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 9371846809433940754486) (lf 4899528773) (lf 4899528773)) (node (lf 9298240007368015970476) (lf 108862053597232) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3260743) (lf 130854232637488) (lf 3260743) (lf 3260743))) (node (node (lf 130854635823274) (lf 8264952079822667284510) (lf 130854635823274) (lf 130854635823274)) (node (lf 999917328870719638) (lf 1008923970718318670) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582389332) (lf 140753058881640) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 963877535526600768) (lf 13356032135) (lf 13356032135)) (node (lf 136901614280873) (lf 6715425585324827770924) (lf 136901614280873) (lf 136901614280873)) (node (lf 1892547) (lf 138004279394316) (lf 1892547) (lf 1892547)) (node (lf 141304224719085) (lf 1099008059235991560) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999903581552459926) (lf 117659287601196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 9371864819434403758126) (lf 1581121) (lf 1581121)) (node (lf 128108608430249) (lf 1098963531296833558) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178789) (lf 140747555078166) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160359) (lf 16107044942) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302231115) (lf 8265060184905422045248) (lf 5302231115) (lf 5302231115)) (node (lf 140203773485231) (lf 108864000450630) (lf 140203773485231) (lf 140203773485231)) (node (lf 3162467) (lf 891820490707484740) (lf 3162467) (lf 3162467))) (node (node (lf 11216124835161333661736) (lf 1144001175227056158) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 991305) (lf 1117024657037197396) (lf 991305) (lf 991305)) (node (lf 69827109511283) (lf 1108019659154571380) (lf 69827109511283) (lf 69827109511283)) (lf 17046986878))) (node (node (node (lf 12013723795) (lf 138551552344142) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 864785692092792876) (lf 1548459) (lf 1548459)) (node (lf 7852564549) (lf 16844718094) (lf 7852564549) (lf 7852564549)) (node (lf 9445881521099733975230) (lf 140753326931980) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413531813) (lf 136351119769646) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 9150404814656219037748) (lf 1630403) (lf 1630403)) (node (lf 109412288176133265261412394) (lf 1071946881670430756) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3522863) (lf 1098968476816900132) (lf 3522863) (lf 3522863))) (node (node (lf 11745452171) (lf 136354475212896) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879339945998) (lf 1008916274136907848) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662138928) (lf 1044942876092203076) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3482023) (lf 8707755023276515573828) (lf 3482023) (lf 3482023))) (node (node (lf 101716973740197) (lf 774711500521963560) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728715) (lf 10401972232) (lf 1728715) (lf 1728715)) (node (lf 136905775440055) (lf 140747420631048) (lf 136905775440055) (lf 136905775440055)) (lf 900812295390167080)))) (node (node (node (node (lf 1204363) (lf 1080958479508570156) (lf 1204363) (lf 1204363)) (node (lf 65424633159703) (lf 8265042157312772997160) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604055) (lf 138004279394312) (lf 8523604055) (lf 8523604055)) (node (lf 136905775554793) (lf 12348424200) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100615985488019) (lf 10603839518) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559221) (lf 1080958476085788716) (lf 12953559221) (lf 12953559221)) (node (lf 7449927719) (lf 85222083657748) (lf 7449927719) (lf 7449927719)) (node (lf 9482770506747171700960) (lf 8707601874500905631764) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 88859811120685952352403462) (lf 131953610063926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 1080962874132299828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091621) (lf 1071947981182058534) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506497) (lf 1107976775717486630) (lf 3506497) (lf 3506497))) (node (node (lf 61026184060967) (lf 8855211861385427648542) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135043605) (lf 1080976068271833164) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 1107994370387132486) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3441023) (lf 1153055660864077932) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1105927) (lf 1116988376039227438) (lf 1105927) (lf 1105927)) (node (lf 7010591510958326464662) (lf 8855446054063609479208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 90170355646476) (lf 843877) (lf 843877)) (node (lf 1024123) (lf 1062957271447273480) (lf 1024123) (lf 1024123))) (node (node (lf 172041) (lf 131952670539816) (lf 172041) (lf 172041)) (node (lf 8523341871) (lf 8265006131814288850990) (lf 8523341871) (lf 8523341871)) (node (lf 62129454227497) (lf 140754333892628) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293449) (lf 738672805482364950) (lf 3293449) (lf 3293449))) (node (node (lf 26940786663461) (lf 136352864600136) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528713) (lf 1080963973643878454) (lf 4899528713) (lf 4899528713)) (node (lf 69826572574827) (lf 129752774836272) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359055) (lf 891820483057057840) (lf 3359055) (lf 3359055))) (node (node (lf 35737416622125) (lf 7379517371482252951582) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798001593970114710) (lf 1117015860944044110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576181) (lf 1099008061853302892) (lf 139104664576181) (lf 139104664576181)) (lf 13423370312))) (node (node (node (lf 1006739467) (lf 109956800512035) (lf 1006739467) (lf 1006739467)) (node (lf 1116994424628740264) (lf 810742496564248620) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1925283) (lf 138004682096652) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345000124) (lf 1062930883167813644) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15033958558) (lf 138550008840236) (lf 15033958558) (lf 15033958558)) (node (lf 1441187619047702576) (lf 1144009971320078382) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136904835899561) (lf 1130494776941264932) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162407) (lf 140749837615126) (lf 3162407) (lf 3162407))) (node (node (lf 127554691580068) (lf 14362001492) (lf 127554691580068) (lf 127554691580068)) (node (lf 13758980235) (lf 8265105220901695832128) (lf 13758980235) (lf 13758980235)) (node (lf 1080995317913796782) (lf 129754721378412) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3178857) (lf 140750643200068) (lf 3178857) (lf 3178857))) (node (node (lf 12148170899) (lf 1144001175227105310) (lf 12148170899) (lf 12148170899)) (node (lf 1007711) (lf 9150593984532266614870) (lf 1007711) (lf 1007711)) (node (lf 69826975260727) (lf 140753998405750) (lf 69826975260727) (lf 69826975260727)) (lf 783715955963707422))) (node (node (node (lf 5704687637) (lf 136350381572180) (lf 5704687637) (lf 5704687637)) (node (lf 1564843) (lf 900814489111822380) (lf 1564843) (lf 1564843)) (node (lf 16443580645) (lf 108862053597198) (lf 16443580645) (lf 16443580645)) (node (lf 141304359002353) (lf 101165136265230) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 125906229469349) (lf 105565196386356) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 8855301945472603127860) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943787) (lf 1107975678689460260) (lf 16040943787) (lf 16040943787)) (node (lf 3309873) (lf 1044936279626416164) (lf 3309873) (lf 3309873))) (node (node (lf 26941055131685) (lf 138554572243056) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843405) (lf 1144024264971288648) (lf 1843405) (lf 1843405)) (node (lf 16175194349) (lf 1071964473856475204) (lf 16175194349) (lf 16175194349)) (node (lf 3162487) (lf 1153049061109858372) (lf 3162487) (lf 3162487))) (node (node (lf 103916265447573) (lf 9297933724652820332584) (lf 103916265447573) (lf 103916265447573)) (node (lf 1663131) (lf 85222083428360) (lf 1663131) (lf 1663131)) (node (lf 140204310323415) (lf 891795194289242120) (lf 140204310323415) (lf 140204310323415)) (lf 1080956280485314600))))) (node (node (node (node (node (lf 90119) (lf 878297596391964716) (lf 90119) (lf 90119)) (node (lf 134702859460773) (lf 783718699776720936) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389402717) (lf 91269867290632) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363702) (lf 101166075904008) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 98966046916740) (lf 1080981571400237142) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056371) (lf 918828887621337132) (lf 2056371) (lf 2056371)) (node (lf 15906676901) (lf 130852286480398) (lf 15906676901) (lf 15906676901)) (node (lf 141304358969537) (lf 12348424206) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6641602578041397330052) (lf 123157382692916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 8265042163909842763828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930637) (lf 137999849750566) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408183) (lf 8707755005684329529380) (lf 3408183) (lf 3408183))) (node (node (lf 90673421238059478307651620) (lf 6346436652957855711262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1974497) (lf 9150593976835685220424) (lf 1974497) (lf 1974497)) (node (lf 16175177961) (lf 1130538759554515012) (lf 16175177961) (lf 16175177961)) (node (lf 3187075) (lf 8781695123058330501190) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 1144008874291871788) (lf 1409359877) (lf 1409359877)) (node (lf 11437512784544503480342) (lf 8265060171711282511912) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101321431) (lf 134150821412872) (lf 15101321431) (lf 15101321431)) (node (lf 141303956283625) (lf 130849266073608) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 118209782210711) (lf 136350046027806) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 9298167914032467279916) (lf 16980091053) (lf 16980091053)) (node (lf 16577798375) (lf 138001058529300) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 1062930883168043028) (lf 3162371) (lf 3162371))) (node (node (lf 127005875314855) (lf 12885540928) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044231) (lf 9371954894725486215220) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590605) (lf 1130538757541249062) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227973) (lf 1153049059096592422) (lf 3227973) (lf 3227973))) (node (node (lf 91277957943850287122169870) (lf 8264925058224903012382) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426780905495) (lf 9371954907919625748556) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415221) (lf 1130533264412213352) (lf 68727329415221) (lf 68727329415221)) (lf 10940039198))) (node (node (node (lf 2617368583) (lf 98966985932852) (lf 2617368583) (lf 2617368583)) (node (lf 101717107974313) (lf 7379481350381815316524) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892581) (lf 16844718092) (lf 1892581) (lf 1892581)) (node (lf 2056435) (lf 1071965570347876360) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 98967589650476) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 9150485876150976970798) (lf 17114341567) (lf 17114341567)) (node (lf 108807751456828358694338600) (lf 101165137092630) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162383) (lf 7305658333195195957270) (lf 3162383) (lf 3162383))) (node (node (lf 57727112241161) (lf 123158993305676) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028745) (lf 9150548930943806783542) (lf 7047028745) (lf 7047028745)) (node (lf 69826438324271) (lf 138005084799024) (lf 69826438324271) (lf 69826438324271)) (node (lf 3473755) (lf 140750776483888) (lf 3473755) (lf 3473755))) (node (node (lf 35737416605737) (lf 8855337962174994251806) (lf 35737416605737) (lf 35737416605737)) (node (lf 991319) (lf 1080981565829988436) (lf 991319) (lf 991319)) (node (lf 1135043461982863588) (lf 140754334613612) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 15033172003))) (node (node (node (lf 43433863667727) (lf 1135017070347386952) (lf 43433863667727) (lf 43433863667727)) (node (lf 499755) (lf 7896026213243641315372) (lf 499755) (lf 499755)) (node (lf 7315726437) (lf 17181138956) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902398014) (lf 12348424204) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1400995) (lf 109962840309806) (lf 1400995) (lf 1400995)) (node (lf 12953559225) (lf 8855446057362144362542) (lf 12953559225) (lf 12953559225)) (node (lf 9150666052579048063176) (lf 882795697320525860) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375405) (lf 1153012775078117412) (lf 3375405) (lf 3375405))) (node (node (lf 3154485291) (lf 17046683732) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285601153036) (lf 9372081002112122585152) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856946281) (lf 138005085356148) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391851) (lf 140753059119208) (lf 3391851) (lf 3391851))) (node (node (lf 1482805) (lf 9150666011339979096094) (lf 1482805) (lf 1482805)) (node (lf 1810635) (lf 9298240000213807661152) (lf 1810635) (lf 1810635)) (node (lf 140204444672243) (lf 130849265795080) (lf 140204444672243) (lf 140204444672243)) (lf 774711505823563816)))) (node (node (node (node (lf 1204357) (lf 900814494413422636) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424759956) (lf 9371729708147047514152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980386013) (lf 12349300744) (lf 16980386013) (lf 16980386013)) (node (lf 9372058511608756486326) (lf 91262686642184) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3691175955) (lf 92369580261406) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150015983770) (lf 9298077842039919706156) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9003074085041038983332) (lf 138005219033102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304224751841) (lf 140750642249742) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412526040113556504708) (lf 139650057355316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 9371846808334429126708) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 110016824881924623630630956) (lf 1130511269750145062) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391803) (lf 1153051257985663012) (lf 3391803) (lf 3391803))) (node (node (lf 129754989961386) (lf 8855193846986918133790) (lf 129754989961386) (lf 129754989961386)) (node (lf 14430134419) (lf 9372026963314640552008) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 1130531063107223622) (lf 1990771) (lf 1990771)) (node (lf 3416479) (lf 1153052359779008582) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 900815587817930787) (lf 4630618117) (lf 4630618117)) (node (lf 101717107859607) (lf 1080956277062484008) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587295) (lf 17181138952) (lf 17114587295) (lf 17114587295)) (node (lf 1153058410315284712) (lf 108863999754248) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 963870386419851410) (lf 95668786282536) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592303) (lf 9372080991117006307372) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 1130512368053829652) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 140749837598740) (lf 3318163) (lf 3318163))) (node (node (lf 127005338427527) (lf 138551351017536) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486466154191170060422) (lf 7896107283534492270646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007368016167116) (lf 16845832240) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162439) (lf 108863999754288) (lf 3162439) (lf 3162439))) (node (node (lf 104465350082726) (lf 7084360459103108497438) (lf 104465350082726) (lf 104465350082726)) (node (lf 135804653068487) (lf 131948912214094) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329300565) (lf 1130537662458789992) (lf 68727329300565) (lf 68727329300565)) (lf 11678277678))) (node (node (node (lf 4765048839) (lf 1135006073083625524) (lf 4765048839) (lf 4765048839)) (node (lf 136901614297257) (lf 8264925065921484406828) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876131) (lf 108862053597196) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675216444) (lf 1071984262045827080) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613777399822) (lf 112161729380396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 8265060175009817395246) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404841) (lf 1044920335768289302) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440927) (lf 1062931982679670806) (lf 3440927) (lf 3440927))) (node (node (lf 57727649128457) (lf 688206) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638012101) (lf 900825484228100160) (lf 15638012101) (lf 15638012101)) (node (lf 132507192090799) (lf 17181925424) (lf 132507192090799) (lf 132507192090799)) (node (lf 3490145) (lf 140753461166128) (lf 3490145) (lf 3490145))) (node (node (lf 11215908654132681343016) (lf 9371864810638310735902) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 991317) (lf 1117015860944044116) (lf 991317) (lf 991317)) (node (lf 1135041812513980596) (lf 1130538762373087342) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 16107462768))) (node (node (node (lf 10134659219) (lf 1144026468625399884) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 7379562415175108132908) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852630117) (lf 91269867290638) (lf 7852630117) (lf 7852630117)) (node (lf 141304358953183) (lf 140750642249740) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88255274378863047984037892) (lf 117659421818926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 9372080992216517935150) (lf 565315) (lf 565315)) (node (lf 9150666052579047833768) (lf 1130531060825522212) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408175) (lf 1044925280483147812) (lf 3408175) (lf 3408175))) (node (node (lf 11745468587) (lf 138552827412566) (lf 11745468587) (lf 11745468587)) (node (lf 52232104501263) (lf 1117002666804363336) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 17181925560) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3375473) (lf 140753864425588) (lf 3375473) (lf 3375473))) (node (node (lf 11363464594523139899412) (lf 7379472340983537303592) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1827019) (lf 10402881548) (lf 1827019) (lf 1827019)) (node (lf 140204444672215) (lf 882786895388639240) (lf 140204444672215) (lf 140204444672215)) (lf 819747494782369827)))) (node (node (node (node (lf 1204359) (lf 94568939372588) (lf 1204359) (lf 1204359)) (node (lf 1499191) (lf 7527172394363048755240) (lf 1499191) (lf 1499191)) (node (lf 6510338127) (lf 108862053597192) (lf 6510338127) (lf 6510338127)) (node (lf 8121147497) (lf 1062940778772611080) (lf 8121147497) (lf 8121147497))) (node (node (lf 30238650327059) (lf 100066161770526) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074925) (lf 1135001672419491884) (lf 4094074925) (lf 4094074925)) (node (lf 7047274567) (lf 738675560972320788) (lf 7047274567) (lf 7047274567)) (node (lf 141304224555201) (lf 828744804740546580) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88858040197222780681601030) (lf 12214501430) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1080962874132250676) (lf 1630279) (lf 1630279)) (node (lf 139104127639757) (lf 1130531060959739942) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408193) (lf 891803990382477350) (lf 3408193) (lf 3408193))) (node (node (lf 26941189349415) (lf 7084324430306089467934) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852433477) (lf 1008918473160114252) (lf 7852433477) (lf 7852433477)) (node (lf 16577880275) (lf 1130534361642156102) (lf 16577880275) (lf 16577880275)) (node (lf 3359103) (lf 9076870070726705397868) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221666949) (lf 918841538044854318) (lf 13221666949) (lf 13221666949)) (node (lf 135801968418967) (lf 1008898681950863400) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843423) (lf 85222083428364) (lf 1843423) (lf 1843423)) (node (lf 1153058410315186360) (lf 17181376520) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1543675913) (lf 11274928168) (lf 1543675913) (lf 1543675913)) (node (lf 4228309023) (lf 8264961095818015064110) (lf 4228309023) (lf 4228309023)) (node (lf 15503777959) (lf 1130533258775068692) (lf 15503777959) (lf 15503777959)) (node (lf 3178761) (lf 9003074038853966594068) (lf 3178761) (lf 3178761))) (node (node (lf 8486322021408760414342) (lf 117661166649416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 918834384776822838) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298226494919463764140) (lf 138001997414448) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3293511) (lf 134152767569968) (lf 3293511) (lf 3293511))) (node (node (lf 130854635823270) (lf 8855247890182446678046) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553951382) (lf 1080981565829988430) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434528969722038816768052) (lf 140754334580840) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 12886237248))) (node (node (node (lf 108862792450183) (lf 1080969474624847936) (lf 108862792450183) (lf 108862792450183)) (node (lf 136902151184553) (lf 7084360466799689891884) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892515) (lf 129752774836236) (lf 1892515) (lf 1892515)) (node (lf 141304224719037) (lf 1108015258624950280) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1581215) (lf 123156845821996) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702576) (lf 963865983540903982) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136905372803301) (lf 140747891458070) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 1044936278686892054) (lf 3195173) (lf 3195173))) (node (node (lf 128105521160357) (lf 16643981390) (lf 128105521160357) (lf 128105521160357)) (node (lf 7181279307) (lf 1008911876090347584) (lf 7181279307) (lf 7181279307)) (node (lf 140203773452463) (lf 138001998348358) (lf 140203773452463) (lf 140203773452463)) (node (lf 3195235) (lf 1044942878038360132) (lf 3195235) (lf 3195235))) (node (node (lf 1466419) (lf 1008893184392724510) (lf 1466419) (lf 1466419)) (node (lf 12691900407449786155080) (lf 1144050653250650196) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 69827109511255) (lf 1130538762775740532) (lf 69827109511255) (lf 69827109511255)) (lf 756694358199435294))) (node (node (node (lf 14161207443) (lf 117660831105108) (lf 14161207443) (lf 14161207443)) (node (lf 1548443) (lf 8265006130714777223212) (lf 1548443) (lf 1548443)) (node (lf 7852564517) (lf 12349300750) (lf 7852564517) (lf 7852564517)) (node (lf 9445881521099197104318) (lf 101165002031118) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 95119098552453) (lf 138550143057966) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 7379562419573154644020) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 1130534359360454692) (lf 16040960235) (lf 16040960235)) (node (lf 3178801) (lf 1107975676205858852) (lf 3178801) (lf 3178801))) (node (node (lf 15772016811) (lf 138553498501216) (lf 15772016811) (lf 15772016811)) (node (lf 16174915785) (lf 1080973869248577608) (lf 16174915785) (lf 16174915785)) (node (lf 1657386792527921200) (lf 1130531062973005892) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 3195253) (lf 8781541999571487998020) (lf 3195253) (lf 3195253))) (node (node (lf 134702591025331) (lf 7895981175048344272936) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056403) (lf 16844423176) (lf 2056403) (lf 2056403)) (node (lf 136905775308983) (lf 747680004065902600) (lf 136905775308983) (lf 136905775308983)) (lf 900812289283219496)))) (node (node (node (node (lf 1335443) (lf 1080971124496269356) (lf 1335443) (lf 1335443)) (node (lf 11437260579116744491030) (lf 8855337967672552390696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6376054815) (lf 129752774836232) (lf 6376054815) (lf 6376054815)) (node (lf 136905775554745) (lf 107756703318024) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118208171532435) (lf 10603888670) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559213) (lf 1135001672419541036) (lf 12953559213) (lf 12953559213)) (node (lf 7986798663) (lf 137998641790996) (lf 7986798663) (lf 7986798663)) (node (lf 9482770506747171569856) (lf 1153011674492731412) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 100617059377319) (lf 136351656640566) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 8265105214304626065460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057823917) (lf 1130534359494672422) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522881) (lf 140748628820006) (lf 3522881) (lf 3522881))) (node (node (lf 61026184060943) (lf 7084333437505344225310) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 1117004865827668044) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1130538759688732742) (lf 2007157) (lf 2007157)) (node (lf 3473791) (lf 1153056760375722092) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1006706695) (lf 1135014320159031342) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651925158) (lf 9150593959243499175976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 137999715434508) (lf 942181) (lf 942181)) (node (lf 1040507) (lf 1071964470836232200) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 136350717116456) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 900815588220796974) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642281) (lf 738675561106538518) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326217) (lf 828752501456273430) (lf 3326217) (lf 3326217))) (node (node (lf 22542605918217) (lf 138551887888456) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 1144014369366589494) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574799) (lf 138004547862576) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457359) (lf 1044942872669356080) (lf 3457359) (lf 3457359))) (node (node (lf 62125695688749) (lf 8264961087021922041886) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120885333) (lf 1144037459110920270) (lf 8120885333) (lf 8120885333)) (node (lf 139104933028069) (lf 1130537662727225452) (lf 139104933028069) (lf 139104933028069)) (lf 1335374))) (node (node (node (lf 111062084173963) (lf 109964249694280) (lf 111062084173963) (lf 111062084173963)) (node (lf 1116998273120780456) (lf 7896017206044386557996) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990851) (lf 134150821412876) (lf 1990851) (lf 1990851)) (node (lf 9445872513899808129212) (lf 90163174998028) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 303139) (lf 139649520484396) (lf 303139) (lf 303139)) (node (lf 175926223028272) (lf 963865983540953134) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474212521) (lf 90170355744804) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211559) (lf 9076861016248450646038) (lf 3211559) (lf 3211559))) (node (node (lf 1044936279962468516) (lf 15033172052) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772246155) (lf 8855446067257749012544) (lf 15772246155) (lf 15772246155)) (node (lf 1144046262788374702) (lf 138004548485228) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3211625) (lf 1044943977549987910) (lf 3211625) (lf 3211625))) (node (node (lf 16308936883) (lf 8265105202209998159902) (lf 16308936883) (lf 16308936883)) (node (lf 778267) (lf 9371954913417183887446) (lf 778267) (lf 778267)) (node (lf 69826975162423) (lf 140754334695542) (lf 69826975162423) (lf 69826975162423)) (lf 810737553727979550))) (node (node (node (lf 98966046916740) (lf 138549404860500) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564827) (lf 7896107278036934131756) (lf 1564827) (lf 1564827)) (node (lf 15638241477) (lf 138001997414414) (lf 15638241477) (lf 15638241477)) (node (lf 141304359002337) (lf 1071939182068416526) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517413499013) (lf 109963242962996) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 9150449850652492824628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9224444023324234301610) (lf 1130538757407031332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375413) (lf 1062950678135930916) (lf 3375413) (lf 3375413))) (node (node (lf 26941055082509) (lf 139654083887216) (lf 26941055082509) (lf 26941055082509)) (node (lf 1974477) (lf 8265105225299742343240) (lf 1974477) (lf 1974477)) (node (lf 141303419363561) (lf 1130534361507938372) (lf 141303419363561) (lf 141303419363561)) (node (lf 3211639) (lf 9076861041537218084932) (lf 3211639) (lf 3211639))) (node (node (lf 134702859493557) (lf 9371720700947792756776) (lf 134702859493557) (lf 134702859493557)) (node (lf 9224371956932425629850) (lf 137998641561608) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323383) (lf 1062931982679457800) (lf 140204310323383) (lf 140204310323383)) (lf 1116985077504344104))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810742501865848876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134702322458773) (lf 8264925063722461151272) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820749) (lf 137999849668616) (lf 6241820749) (lf 6241820749)) (node (lf 9372063017957968232630) (lf 891802890870751240) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12080816260) (lf 1144031966183538774) (lf 12080816260) (lf 12080816260)) (node (lf 1400987) (lf 8265060173910305767468) (lf 1400987) (lf 1400987)) (node (lf 16443547845) (lf 138004682096654) (lf 16443547845) (lf 16443547845)) (node (lf 141304358904001) (lf 17180262414) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8412526040113757855906) (lf 131953475846196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 112713432342661) (lf 8855337974269622157364) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727060930605) (lf 101166211096614) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424567) (lf 1153030367264423972) (lf 3424567) (lf 3424567))) (node (node (lf 103365704237220) (lf 6420223629252828135454) (lf 103365704237220) (lf 103365704237220)) (node (lf 131956429390024) (lf 9298167929425630068808) (lf 131956429390024) (lf 131956429390024)) (node (lf 17248952557) (lf 140750642962500) (lf 17248952557) (lf 17248952557)) (node (lf 3219847) (lf 1153049061244076102) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 810743601377476654) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730988573316399126) (lf 9150503887250951602216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114603743) (lf 138005084798984) (lf 17114603743) (lf 17114603743)) (node (lf 141303956283577) (lf 135247849455624) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 118209782145159) (lf 138549069316126) (lf 118209782145159) (lf 118209782145159)) (node (lf 1135012671898681516) (lf 9371954890327439704108) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15638257863) (lf 882790749048438804) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 1098959680723877908) (lf 3187075) (lf 3187075))) (node (node (lf 127004935774343) (lf 12885590080) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575462789314) (lf 9372080995515052818484) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127590573) (lf 140748629696550) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260741) (lf 9076861025044543668262) (lf 3260741) (lf 3260741))) (node (node (lf 91277957943849737030778894) (lf 8855220868584682405918) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116164807) (lf 9298239989218691383372) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867093) (lf 1071984265065775208) (lf 68727597867093) (lf 68727597867093)) (lf 11275624488))) (node (node (node (lf 4764852231) (lf 1008905283517022260) (lf 4764852231) (lf 4764852231)) (node (lf 136901614297269) (lf 7527055302971760164908) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925349) (lf 12349300748) (lf 1925349) (lf 1925349)) (node (lf 2056427) (lf 1098987168514752520) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 9371846805035894243374) (lf 12819292335) (lf 12819292335)) (node (lf 108807751488355205487591464) (lf 138001058545686) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244303) (lf 8781397859094644441110) (lf 3244303) (lf 3244303))) (node (node (lf 26940786647049) (lf 131955086458956) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512069) (lf 9371909859828724056118) (lf 13490512069) (lf 13490512069)) (node (lf 61030076637231) (lf 135250333057072) (lf 61030076637231) (lf 61030076637231)) (node (lf 3318163) (lf 140753058463792) (lf 3318163) (lf 3318163))) (node (node (lf 62125695672361) (lf 9371846796239801221150) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510256201) (lf 1117010363385823316) (lf 6510256201) (lf 6510256201)) (node (lf 9298276040563618513076) (lf 1099009161364930670) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 15033720928))) (node (node (node (lf 9961448981879698046982) (lf 1144024267454660680) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 516147) (lf 8264961094718503436332) (lf 516147) (lf 516147)) (node (lf 7852597349) (lf 17181925388) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544365527102) (lf 108856349163532) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1466531) (lf 112161863598126) (lf 1466531) (lf 1466531)) (node (lf 17248559293) (lf 9371954891426951331886) (lf 17248559293) (lf 17248559293)) (node (lf 9150666052579048063144) (lf 891802896575283236) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391789) (lf 101166076002340) (lf 3391789) (lf 3391789))) (node (node (lf 3020251147) (lf 123159664394326) (lf 3020251147) (lf 3020251147)) (node (lf 15906480325) (lf 8265060189303468556360) (lf 15906480325) (lf 15906480325)) (node (lf 62129856946225) (lf 135252279517302) (lf 62129856946225) (lf 62129856946225)) (node (lf 3244397) (lf 1099008063799459948) (lf 3244397) (lf 3244397))) (node (node (lf 64324987412517) (lf 9372026940224896368670) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 9372026976508780085344) (lf 2056413) (lf 2056413)) (node (lf 136905775538391) (lf 134148203331592) (lf 136905775538391) (lf 136905775538391)) (lf 783718697226534947)))) (node (node (node (node (lf 1335429) (lf 900827139401121836) (lf 1335429) (lf 1335429)) (node (lf 9002839869819446395028) (lf 7379508369780556333096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980353229) (lf 16845832200) (lf 16980353229) (lf 16980353229)) (node (lf 2039929) (lf 101166210138120) (lf 2039929) (lf 2039929))) (node (node (lf 3691241495) (lf 94568603549726) (lf 3691241495) (lf 3691241495)) (node (lf 4362575925) (lf 9371864818334892130348) (lf 4362575925) (lf 4362575925)) (node (lf 1892455) (lf 17181138958) (lf 1892455) (lf 1892455)) (node (lf 141304224751809) (lf 1108015258624950286) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 110016382146554406048989228) (lf 891803996086911014) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3522875) (lf 1153052357497307172) (lf 3522875) (lf 3522875))) (node (node (lf 1062952877763674276) (lf 9150341752166807830558) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309182611) (lf 9372062992111659581512) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 1062958374113345606) (lf 7986913395) (lf 7986913395)) (node (lf 3441021) (lf 9076861061328427384936) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630683653) (lf 900815593925050414) (lf 4630683653) (lf 4630683653)) (node (lf 135802102669479) (lf 1116985074618318888) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 17181925384) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812360888) (lf 127555697704968) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 963870385950048390) (lf 98967321215016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592287) (lf 8264952088618760306734) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 1044920335634071572) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 8560172037099036901396) (lf 3326211) (lf 3326211))) (node (node (lf 6715398561535624495238) (lf 139650862661696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575395639430) (lf 8265042165009354391606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298240007368016167084) (lf 107762541953072) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3211591) (lf 127555697705008) (lf 3211591) (lf 3211591))) (node (node (lf 1071961176664260774) (lf 810734799580200990) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116066455) (lf 136347495596110) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329300533) (lf 1108013062084804712) (lf 68727329300533) (lf 68727329300533)) (lf 13087653934))) (node (node (node (lf 11208417415) (lf 900827140743299136) (lf 11208417415) (lf 11208417415)) (node (lf 106115288703145) (lf 8855220876281263800364) (lf 106115288703145) (lf 106115288703145)) (node (lf 1925351) (lf 138001997414412) (lf 1925351) (lf 1925351)) (node (lf 14020088513050138345532) (lf 140753058463752) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 86441664369572064459407374) (lf 11543363628) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325167) (lf 8855355985369596788782) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 1062934734277804054) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473695) (lf 1071939182068629526) (lf 3473695) (lf 3473695))) (node (node (lf 101716168335525) (lf 14362001486) (lf 101716168335525) (lf 101716168335525)) (node (lf 127556839325892) (lf 7896107289032050409536) (lf 127556839325892) (lf 127556839325892)) (node (lf 140203907735783) (lf 107764488822852) (lf 140203907735783) (lf 140203907735783)) (node (lf 3514795) (lf 140753863868464) (lf 3514795) (lf 3514795))) (node (node (lf 11216124826914795126824) (lf 1080950779504345118) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 794697) (lf 1135030259721961556) (lf 794697) (lf 794697)) (node (lf 1135043461982748852) (lf 140753461534830) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 16644333688))) (node (node (node (lf 12013707411) (lf 13086916686) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 7527136367765052981292) (lf 1564861) (lf 1564861)) (node (lf 7315693637) (lf 137999849668622) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099734106334) (lf 1062958370958917644) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274414891845003001860) (lf 123156980039726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 819754093462863924) (lf 581699) (lf 581699)) (node (lf 9150666052578913616040) (lf 1062939682415673380) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457327) (lf 1062939679261065252) (lf 3457327) (lf 3457327))) (node (node (lf 11611234443) (lf 139652339056726) (lf 11611234443) (lf 11611234443)) (node (lf 61028197523471) (lf 1144024264971239496) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577312605488510992432) (lf 891820488761327684) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408241) (lf 140753998643318) (lf 3408241) (lf 3408241))) (node (node (lf 11363716799950764785700) (lf 7527046293573482151976) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 2056415) (lf 129752774959212) (lf 2056415) (lf 2056415)) (node (lf 140204444672183) (lf 1044916484389896200) (lf 140204444672183) (lf 140204444672183)) (lf 819747502097350696)))) (node (node (node (node (lf 1335431) (lf 107213927071788) (lf 1335431) (lf 1335431)) (node (lf 65424633258023) (lf 900812290088566824) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523620447) (lf 138001997414408) (lf 8523620447) (lf 8523620447)) (node (lf 8121131113) (lf 1071947978161569800) (lf 8121131113) (lf 8121131113))) (node (node (lf 47830836371475) (lf 109961766567966) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107765) (lf 963864884029325356) (lf 8389107765) (lf 8389107765)) (node (lf 7047274535) (lf 747682760227078164) (lf 7047274535) (lf 7047274535)) (node (lf 141303956250849) (lf 1153003977911222292) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 88859811084653856798556166) (lf 117659958689846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 1135006070466002996) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127639725) (lf 1062940781927301158) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440961) (lf 1044926379994775590) (lf 3440961) (lf 3440961))) (node (node (lf 26941189349391) (lf 7895981169550786134046) (lf 26941189349391) (lf 26941189349391)) (node (lf 5704818709) (lf 1135019264605536332) (lf 5704818709) (lf 5704818709)) (node (lf 16577880243) (lf 1098987171132375110) (lf 16577880243) (lf 16577880243)) (node (lf 3383707) (lf 1153052362329145452) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 1080959579020197934) (lf 13221798021) (lf 13221798021)) (node (lf 105015642742935) (lf 1080956277062533160) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843421) (lf 137998641561612) (lf 1843421) (lf 1843421)) (node (lf 1153058410180968632) (lf 891820483057057800) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 188437) (lf 11274977320) (lf 188437) (lf 188437)) (node (lf 8523341879) (lf 9371765740242601426990) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266164902) (lf 1071941933398343700) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211529) (lf 9076861015148939018260) (lf 3211529) (lf 3211529))) (node (node (lf 8486322024707295297670) (lf 123158724870216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 100061195911222) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007367613317292) (lf 127553751547952) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3342663) (lf 135252279214128) (lf 3342663) (lf 3342663))) (node (node (lf 1071961176664260774) (lf 9150395795362336374814) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108003719927611542) (lf 1144031961552699470) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104933028083) (lf 1071986464089030764) (lf 139104933028083) (lf 139104933028083)) (lf 13423108168))) (node (node (node (lf 4899282953) (lf 1135012670153392192) (lf 4899282953) (lf 4899282953)) (node (lf 864792845495992488) (lf 7379508371979579588652) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1990891) (lf 138004547862540) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131228) (lf 140753326931976) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1843359) (lf 131952938975276) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702576) (lf 1008901980485697582) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132506789388457) (lf 140754333909014) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227941) (lf 1071957876451164182) (lf 3227941) (lf 3227941))) (node (node (lf 101166412513444) (lf 16912449614) (lf 101166412513444) (lf 101166412513444)) (node (lf 7181295691) (lf 963875879145603136) (lf 7181295691) (lf 7181295691)) (node (lf 1144046262788374758) (lf 127555698122856) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3309923) (lf 1062957276547874884) (lf 3309923) (lf 3309923))) (node (node (lf 3691421747) (lf 1116979577060229150) (lf 3691421747) (lf 3691421747)) (node (lf 778333) (lf 1144052852273938516) (lf 778333) (lf 778333)) (node (lf 69827109511223) (lf 140753864188020) (lf 69827109511223) (lf 69827109511223)) (lf 774708756708950046))) (node (node (node (lf 3556941843) (lf 123158389325908) (lf 3556941843) (lf 3556941843)) (node (lf 2056381) (lf 8855301941074556616748) (lf 2056381) (lf 2056381)) (node (lf 6778560549) (lf 107762541953038) (lf 6778560549) (lf 6778560549)) (node (lf 9408965512754617893054) (lf 747680004065902606) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692598437) (lf 139649654702126) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 864790089736650804) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 1098968479434702884) (lf 15906726059) (lf 15906726059)) (node (lf 3211569) (lf 140748494602276) (lf 3211569) (lf 3211569))) (node (node (lf 8633859947400709554314) (lf 139653010145376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679561) (lf 1117002666804412488) (lf 1679561) (lf 1679561)) (node (lf 132507192107241) (lf 1062957274601717828) (lf 132507192107241) (lf 132507192107241)) (node (lf 3277173) (lf 1153030369411907652) (lf 3277173) (lf 3277173))) (node (node (lf 134702322573477) (lf 8264916056523206393896) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728667) (lf 10401988616) (lf 1728667) (lf 1728667)) (node (lf 140204310421719) (lf 82466593488904) (lf 140204310421719) (lf 140204310421719)) (lf 963877533915988008)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116987276527599660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512784544503578662) (lf 9150485872852442087464) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8523604047) (lf 138004547862536) (lf 8523604047) (lf 8523604047)) (node (lf 141303956300009) (lf 108856349163528) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 118209782145171) (lf 117658348077086) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980123837) (lf 8265105209906579554348) (lf 16980123837) (lf 16980123837)) (node (lf 7986798631) (lf 101165002088468) (lf 7986798631) (lf 7986798631)) (node (lf 9482770506746634698944) (lf 747678905225494548) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 96218610196615) (lf 138550679928886) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 8855446060660679245876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091597) (lf 1098969578946330662) (lf 139104396091597) (lf 139104396091597)) (node (lf 3547567) (lf 1044936279760633894) (lf 3547567) (lf 3547567))) (node (node (lf 25841409253391) (lf 7527055295275178770462) (lf 25841409253391) (lf 25841409253391)) (node (lf 7986667591) (lf 1135019264605585484) (lf 7986667591) (lf 7986667591)) (node (lf 68727597867123) (lf 140750777180230) (lf 68727597867123) (lf 68727597867123)) (lf 3506559))) (node (node (node (lf 1543577607) (lf 1144009973803499566) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651925142) (lf 9150666016837537234984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843843) (lf 91269867290636) (lf 843843) (lf 843843)) (node (lf 1007723) (lf 140750642249736) (lf 1007723) (lf 1007723))) (node (node (lf 253979) (lf 138549740404776) (lf 253979) (lf 253979)) (node (lf 12953575607) (lf 900815588623450158) (lf 12953575607) (lf 12953575607)) (node (lf 108807751488355205487820872) (lf 747682760361295894) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178765) (lf 9076536757075279380502) (lf 3178765) (lf 3178765))) (node (node (lf 57727112241189) (lf 139651399532616) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028805) (lf 963870381587464246) (lf 7047028805) (lf 7047028805)) (node (lf 69826572574767) (lf 130852286480432) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539279) (lf 140750642249776) (lf 3539279) (lf 3539279))) (node (node (lf 35737416622121) (lf 8855301933377975222302) (lf 35737416622121) (lf 35737416622121)) (node (lf 712789) (lf 1117024657037197390) (lf 712789) (lf 712789)) (node (lf 139104933028021) (lf 1108015261108060268) (lf 139104933028021) (lf 139104933028021)) (lf 1335380))) (node (node (node (lf 1206988890263601156) (lf 1080973874818842696) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1116998273120764072) (lf 8264952087519248678956) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1990819) (lf 138005084798988) (lf 1990819) (lf 1990819)) (node (lf 9335178535360133824700) (lf 101166075904012) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 98967723868206) (lf 319523) (lf 319523)) (node (lf 175926223011888) (lf 1080959575597416494) (lf 175926223011888) (lf 175926223011888)) (node (lf 136905372803241) (lf 137999715532836) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227943) (lf 1153051257046138902) (lf 3227943) (lf 3227943))) (node (node (lf 127555698237606) (lf 16107044948) (lf 127555698237606) (lf 127555698237606)) (node (lf 1053954476615417994) (lf 9371954901322555981888) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144046262788341934) (lf 130854233006190) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3228009) (lf 1062958376059502662) (lf 3228009) (lf 3228009))) (node (node (lf 16308953267) (lf 8855446048566051340318) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608356753915930) (lf 9150666042126304673878) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975031351) (lf 3221323784) (lf 69826975031351) (lf 69826975031351)) (lf 900806791724818462))) (node (node (node (lf 10000416900) (lf 138551552344148) (lf 10000416900) (lf 10000416900)) (node (lf 2056383) (lf 8265042159511796252716) (lf 2056383) (lf 2056383)) (node (lf 15638241445) (lf 127553751547918) (lf 15638241445) (lf 15638241445)) (node (lf 141304359002305) (lf 90163174998030) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125906229502117) (lf 12080234548) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 9298023803242437673012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941613) (lf 140748495478820) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 1098979475154960420) (lf 3391797) (lf 3391797))) (node (node (lf 59926672416805) (lf 138555109113976) (lf 59926672416805) (lf 59926672416805)) (node (lf 16175079625) (lf 9150548940839411433544) (lf 16175079625) (lf 16175079625)) (node (lf 16175194345) (lf 1098986071620747332) (lf 16175194345) (lf 16175194345)) (node (lf 3252619) (lf 1153051260133146692) (lf 3252619) (lf 3252619))) (node (node (lf 101716973625493) (lf 7084333443002902364200) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 85222217662472) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 1071939182068416520) (lf 140204310192311) (lf 140204310192311)) (lf 1134999476013858856))))) (node (node (node (node (node (lf 1106053) (lf 819749701120606252) (lf 1106053) (lf 1106053)) (node (lf 6936804533563976614036) (lf 8855220874082240544808) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389369941) (lf 10402267144) (lf 8389369941) (lf 8389369941)) (node (lf 9150697582724241866934) (lf 1062939679260966920) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 1135043456478969976) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 8855355984270085161004) (lf 2056363) (lf 2056363)) (node (lf 16443547813) (lf 134150821412878) (lf 16443547813) (lf 16443547813)) (node (lf 141304358772929) (lf 130854232637454) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8412490009117514285188) (lf 136351522422836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311429) (lf 9150485879449511854132) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129722466349) (lf 138001058676774) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506487) (lf 1153049058962374692) (lf 3506487) (lf 3506487))) (node (node (lf 1062952877763674276) (lf 7084306415907579953182) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 9150666034429723279432) (lf 5839167571) (lf 5839167571)) (node (lf 17248952553) (lf 140754334285892) (lf 17248952553) (lf 17248952553)) (node (lf 3375485) (lf 9076861042636729712710) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630585349) (lf 819750800632234030) (lf 4630585349) (lf 4630585349)) (node (lf 101717107957927) (lf 9298077839840896450600) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114587351) (lf 135250333057032) (lf 17114587351) (lf 17114587351)) (node (lf 136905641238713) (lf 17180262408) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 819742003734659206) (lf 139648580960286) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 9150666019036560490540) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 1130511268542185492) (lf 15638257831) (lf 15638257831)) (node (lf 3195139) (lf 140747420860436) (lf 3195139) (lf 3195139))) (node (node (lf 100617059360903) (lf 123158187999296) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 7379562420672666271798) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307497500845) (lf 140754334040102) (lf 130307497500845) (lf 130307497500845)) (node (lf 3293509) (lf 1153052357631524902) (lf 3293509) (lf 3293509))) (node (node (lf 131403384971431) (lf 9150368773764572102686) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 9372026965513663807564) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867061) (lf 1130534363923857512) (lf 68727597867061) (lf 68727597867061)) (lf 11544059948))) (node (node (node (lf 2617434119) (lf 1080962877555081268) (lf 2617434119) (lf 2617434119)) (node (lf 106115288719529) (lf 783720898799976492) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 16845832204) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 140750776483848) (lf 2072701) (lf 2072701))) (node (node (lf 10551816850382935736334) (lf 105564659515436) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 918829986730311726) (lf 12819292319) (lf 12819292319)) (node (lf 108807751488355205353373736) (lf 882790749182656534) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359007) (lf 9076545764274534137878) (lf 3359007) (lf 3359007))) (node (node (lf 57727649128485) (lf 138552156323916) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 9150593966940080570422) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438094895) (lf 138005219033136) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375457) (lf 1108015258624950320) (lf 3375457) (lf 3375457))) (node (node (lf 62126769446957) (lf 8265060166213724373022) (lf 62126769446957) (lf 62126769446957)) (node (lf 794709) (lf 1135024762163740756) (lf 794709) (lf 794709)) (node (lf 1135043461982863540) (lf 1130537662861443182) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 15033172035))) (node (node (node (lf 9961593105863866925062) (lf 1144024269602144328) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 516139) (lf 8855256905078282829868) (lf 516139) (lf 516139)) (node (lf 7047258181) (lf 85222217662478) (lf 7047258181) (lf 7047258181)) (node (lf 115457101795695841518534718) (lf 129754720993292) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 11677581358) (lf 1351717) (lf 1351717)) (node (lf 17248559289) (lf 9150666020136072118318) (lf 17248559289) (lf 17248559289)) (node (lf 8855486620552901755048) (lf 1130512369127571492) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457325) (lf 882795691481890852) (lf 3457325) (lf 3457325))) (node (node (lf 7181017131) (lf 131955757547606) (lf 7181017131) (lf 7181017131)) (node (lf 1062970472097464516) (lf 109956800561224) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856913457) (lf 138005219573878) (lf 62129856913457) (lf 62129856913457)) (node (lf 3309933) (lf 1108015263054217324) (lf 3309933) (lf 3309933))) (node (node (lf 33538661720085) (lf 9372062969021915398174) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810587) (lf 9372063005305799114848) (lf 1810587) (lf 1810587)) (node (lf 136905775538359) (lf 81367081844744) (lf 136905775538359) (lf 136905775538359)) (lf 783718705078321192)))) (node (node (node (node (lf 1597573) (lf 918828892922937388) (lf 1597573) (lf 1597573)) (node (lf 9002857884217955877012) (lf 7379562412976084877352) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 138553499295948) (lf 107762541953032) (lf 138553499295948) (lf 138553499295948)) (node (lf 66528440393833) (lf 882796790993436680) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838725143) (lf 95668115193886) (lf 5838725143) (lf 5838725143)) (node (lf 4362575917) (lf 963864884029276204) (lf 4362575917) (lf 4362575917)) (node (lf 7449944167) (lf 17181925390) (lf 7449944167) (lf 7449944167)) (node (lf 141304224686305) (lf 140753461166094) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 30239724216359) (lf 109963377180726) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 963869282075787316) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091627) (lf 1130512369261789222) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 101166210220070) (lf 3350935) (lf 3350935))) (node (node (lf 129754989961380) (lf 6420241643651337650206) (lf 129754989961380) (lf 129754989961380)) (node (lf 1089988771729391762) (lf 9372081006510169096264) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 1130533262130511942) (lf 16577896691) (lf 16577896691)) (node (lf 3473789) (lf 1153051262549065832) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630814725) (lf 900815587818102830) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669463) (lf 1144006672785195048) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520556818524) (lf 10401988620) (lf 193520556818524) (lf 193520556818524)) (node (lf 1153058410315284664) (lf 129754720993288) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963870386419851398) (lf 100066832859176) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523358271) (lf 7379517380278345973806) (lf 8523358271) (lf 8523358271)) (node (lf 16577781959) (lf 1130531059751780372) (lf 16577781959) (lf 16577781959)) (node (lf 3482023) (lf 8707745989688981749780) (lf 3482023) (lf 3482023))) (node (node (lf 8486322024707362447522) (lf 13422411848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1646665) (lf 9150485880549023481910) (lf 1646665) (lf 1646665)) (node (lf 8855504637150434525356) (lf 138001863180336) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3227975) (lf 129754720993328) (lf 3227975) (lf 3227975))) (node (node (lf 130853629149350) (lf 810734799982854174) (lf 130853629149350) (lf 130853629149350)) (node (lf 1108007568553951430) (lf 138546787287118) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329169461) (lf 1130538761970434152) (lf 68727329169461) (lf 68727329169461)) (lf 12080930868))) (node (node (node (lf 13355901063) (lf 105564055699520) (lf 13355901063) (lf 13355901063)) (node (lf 136902151184565) (lf 9371729710346070769708) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990887) (lf 127553751547916) (lf 1990887) (lf 1990887)) (node (lf 114852565098911132447113276) (lf 1071986461069115400) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12819095703) (lf 11543412780) (lf 12819095703) (lf 12819095703)) (node (lf 17114325151) (lf 9150503890549486485550) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915945) (lf 1071941933532561430) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490079) (lf 1107967979624464406) (lf 3490079) (lf 3490079))) (node (node (lf 128104447402149) (lf 15033172046) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 9371846814931498893376) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 138001864130628) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539297) (lf 140753998102576) (lf 3539297) (lf 3539297))) (node (node (lf 11216124835161333678120) (lf 1116979577060179998) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 991329) (lf 1144037459110920276) (lf 991329) (lf 991329)) (node (lf 2023543) (lf 140754334629998) (lf 2023543) (lf 2023543)) (lf 16912769148))) (node (node (node (lf 14161191059) (lf 117660831105102) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 864785691690139692) (lf 1548467) (lf 1548467)) (node (lf 7315693605) (lf 10402267150) (lf 7315693605) (lf 7315693605)) (node (lf 9445881521099734106302) (lf 1108015258624950284) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414894044026257412) (lf 131953073193006) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 8264961099116549947444) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 1130533259848810532) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 1071946878650023972) (lf 3506479) (lf 3506479))) (node (node (lf 15772000427) (lf 131956428636256) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879339946054) (lf 963880277192114248) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657386792662171696) (lf 1130512371275055172) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3457393) (lf 8560181070686570725444) (lf 3457393) (lf 3457393))) (node (node (lf 11363716799950764785684) (lf 774711500119310376) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1826971) (lf 17181925403) (lf 1826971) (lf 1826971)) (node (lf 136905775440087) (lf 1071938082556772360) (lf 136905775440087) (lf 136905775440087)) (lf 864783498371137576)))) (node (node (node (node (lf 1597575) (lf 963864889196724268) (lf 1597575) (lf 1597575)) (node (lf 65424633258007) (lf 7896107275837910876200) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338079) (lf 127553751547912) (lf 6510338079) (lf 6510338079)) (node (lf 141303956300021) (lf 140748628738056) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 47832447049751) (lf 112160789856286) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 1008900880974118956) (lf 8389107757) (lf 8389107757)) (node (lf 7449927751) (lf 1130494775867523092) (lf 7449927751) (lf 7449927751)) (node (lf 141303956250817) (lf 738671705970737172) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 88859811120682653817520134) (lf 123157516910646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848834) (lf 1008905279020630068) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130307900154029) (lf 1130533259983028262) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473729) (lf 1098969576328527910) (lf 3473729) (lf 3473729))) (node (node (lf 26941189316623) (lf 8264916051025648255006) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852433429) (lf 1144026463994495052) (lf 7852433429) (lf 7852433429)) (node (lf 16309182643) (lf 1130537660177088582) (lf 16309182643) (lf 16309182643)) (node (lf 3408255) (lf 9076897092324469669996) (lf 3408255) (lf 3408255)))) (node (node (node (lf 107763146588293) (lf 1080971124630487086) (lf 107763146588293) (lf 107763146588293)) (node (lf 135801968320663) (lf 8265105207707556298792) (lf 135801968320663) (lf 135801968320663)) (node (lf 2105569) (lf 85222217662476) (lf 2105569) (lf 2105569)) (node (lf 2056315) (lf 1044942872669356040) (lf 2056315) (lf 2056315))) (node (node (lf 188425) (lf 123156577386536) (lf 188425) (lf 188425)) (node (lf 4228243487) (lf 7379562416274619760686) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 1130534358286712852) (lf 1908841) (lf 1908841)) (node (lf 3227913) (lf 1153051256911921172) (lf 3227913) (lf 3227913))) (node (node (lf 1384489) (lf 131954818023496) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 1008906378532208694) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 138004279394352) (lf 1957999) (lf 1957999)) (node (lf 3457357) (lf 17181376560) (lf 3457357) (lf 3457357))) (node (node (lf 26941189365801) (lf 9297969747952281223198) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553853078) (lf 1080987063388209230) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641320629) (lf 1130534364192292972) (lf 136905641320629) (lf 136905641320629)) (lf 13422362691))) (node (node (node (lf 9740205152082650513412) (lf 109964249645128) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1116998273120780468) (lf 810742496161595436) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925315) (lf 130852286480396) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131196) (lf 140753863868424) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1843393) (lf 136350985551916) (lf 1843393) (lf 1843393)) (node (lf 175926223028284) (lf 1116988373153202222) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904835899593) (lf 747687708499165220) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309861) (lf 1098979474215436310) (lf 3309861) (lf 3309861))) (node (node (lf 1044936279962468516) (lf 17046683726) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772262603) (lf 1008911876090396736) (lf 15772262603) (lf 15772262603)) (node (lf 9372026984762366017710) (lf 138004280049768) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3342691) (lf 1071964475802632260) (lf 3342691) (lf 3342691))) (node (node (lf 12282405043) (lf 1134993975838146590) (lf 12282405043) (lf 12282405043)) (node (lf 761931) (lf 8855446079352376918102) (lf 761931) (lf 761931)) (node (lf 66528440148023) (lf 140754334679156) (lf 66528440148023) (lf 66528440148023)) (lf 878296495940796446))) (node (node (node (lf 3556941829) (lf 131954482479188) (lf 3556941829) (lf 3556941829)) (node (lf 1564851) (lf 7527172396562072010796) (lf 1564851) (lf 1564851)) (node (lf 15906709733) (lf 138001863180302) (lf 15906709733) (lf 15906709733)) (node (lf 141304359002361) (lf 82466593488910) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 99517145063557) (lf 100067638165556) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 1130537657895387172) (lf 16040943819) (lf 16040943819)) (node (lf 3244337) (lf 882806693040783396) (lf 3244337) (lf 3244337))) (node (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (node (lf 16175079629) (lf 1135017065582329928) (lf 16175079629) (lf 16175079629)) (node (lf 141303419363565) (lf 1130533261996294212) (lf 141303419363565) (lf 141303419363565)) (node (lf 3309941) (lf 8707908145663846449220) (lf 3309941) (lf 3309941))) (node (node (lf 134702322573461) (lf 8855211866882985787432) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056395) (lf 16844439560) (lf 2056395) (lf 2056395)) (node (lf 140204310421687) (lf 101165136265224) (lf 140204310421687) (lf 140204310421687)) (lf 1008898686447255592)))) (node (node (node (node (lf 1089541) (lf 1135001675037114412) (lf 1089541) (lf 1089541)) (node (lf 11437512784544503578646) (lf 9298059825442386935848) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6375989279) (lf 130852286480392) (lf 6375989279) (lf 6375989279)) (node (lf 141303956299961) (lf 127550328537096) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 100615985488007) (lf 123155906297886) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 8855446056262632734764) (lf 12685058221) (lf 12685058221)) (node (lf 6912794663) (lf 101165472841748) (lf 6912794663) (lf 6912794663)) (node (lf 9482770504547611443392) (lf 828753600833699860) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 127005338443943) (lf 139650191573046) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768159698950) (lf 9150593965840568942644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091565) (lf 1130537658029604902) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178821) (lf 140749837746214) (lf 3178821) (lf 3178821))) (node (node (lf 61026049777679) (lf 783713201815928862) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839052823) (lf 8855446073854818779212) (lf 5839052823) (lf 5839052823)) (node (lf 66528306159701) (lf 140754334302278) (lf 66528306159701) (lf 66528306159701)) (lf 3539327))) (node (node (node (lf 2617319431) (lf 1144021519413788718) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 9298239969427482083368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843811) (lf 137999849668620) (lf 843811) (lf 843811)) (node (lf 2072827) (lf 1044943972181000200) (lf 2072827) (lf 2072827))) (node (node (lf 1302683) (lf 139649252048936) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 7896107279136445759534) (lf 12953575599) (lf 12953575599)) (node (lf 108807751488355205487820840) (lf 85222217875478) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195149) (lf 747680004737122326) (lf 3195149) (lf 3195149))) (node (node (lf 26940786663433) (lf 13690847308) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899512329) (lf 1144014369366638646) (lf 4899512329) (lf 4899512329)) (node (lf 62129856700463) (lf 138004682096688) (lf 62129856700463) (lf 62129856700463)) (node (lf 3211609) (lf 1044943972181000240) (lf 3211609) (lf 3211609))) (node (node (lf 62125695688745) (lf 900806792127774750) (lf 62125695688745) (lf 62125695688745)) (node (lf 794711) (lf 1144050653250650190) (lf 794711) (lf 794711)) (node (lf 136905641205941) (lf 1130538762238869612) (lf 136905641205941) (lf 136905641205941)) (lf 688195))) (node (node (node (lf 1207006482449645572) (lf 1117002669690388552) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 516157) (lf 9297969755648862617644) (lf 516157) (lf 516157)) (node (lf 8929278100447367282850) (lf 135250333057036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089087) (lf 891802890870751244) (lf 2089087) (lf 2089087))) (node (node (lf 1351843) (lf 100067235512366) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 8855401021365870575662) (lf 141300197744825) (lf 141300197744825)) (node (lf 132506789159081) (lf 101166076878884) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309863) (lf 747687701318516772) (lf 3309863) (lf 3309863))) (node (node (lf 127555698237604) (lf 16643981396) (lf 127555698237604) (lf 127555698237604)) (node (lf 1679437) (lf 9150666030031676768320) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 138004682702958) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3309929) (lf 140750777417798) (lf 3309929) (lf 3309929))) (node (node (lf 16308920467) (lf 9150593953745941037086) (lf 16308920467) (lf 16308920467)) (node (lf 1827037) (lf 9372026971011221946454) (lf 1827037) (lf 1827037)) (node (lf 113039213253971786519593046) (lf 90162369511432) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 1116982328389730334))) (node (node (node (lf 12080816274) (lf 139651063988308) (lf 12080816274) (lf 12080816274)) (node (lf 1466539) (lf 9298059827641410191404) (lf 1466539) (lf 1466539)) (node (lf 16443613413) (lf 138004279394318) (lf 16443613413) (lf 16443613413)) (node (lf 141304358969585) (lf 140748494503950) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 125905692565637) (lf 12080283700) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 900818887158333492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930667) (lf 140754334023716) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424565) (lf 140749837729828) (lf 3424565) (lf 3424565))) (node (node (lf 59926672416781) (lf 139654620758136) (lf 59926672416781) (lf 59926672416781)) (node (lf 1843401) (lf 9298122893429356281928) (lf 1843401) (lf 1843401)) (node (lf 17248952559) (lf 1130537660042870852) (lf 17248952559) (lf 17248952559)) (node (lf 3277175) (lf 1153052359644790852) (lf 3277175) (lf 3277175))) (node (node (lf 134702591025317) (lf 7379481348182792060968) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321749) (lf 90170355646472) (lf 6510321749) (lf 6510321749)) (node (lf 135805189939383) (lf 140747554865160) (lf 135805189939383) (lf 135805189939383)) (lf 1144006675268616232))))))
set_option maxRecDepth 524288 in
private def p28069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5fc23683610a19073e06e81ce8e131e54384826aa1ff136422f50bf81ba04fc85f50fd8b1e180287dc36d21ce43da87cc47709e615d429750f7892e0db418d50f580c64192879c4550ab143c60708fe8a047038481150ef88761782876c29b030943ae2f983b4861f0bbc18750e98636439e03386c50e5d43962228558a1c7128c27250e187e20fac1d746f389ca117c0b9854b0361073e08a81cf0db31bcc36c50df84e206aa286c4ef0a194376100807ea1b71144229801ca16742cc39950d9874a0fea86bc55521ab178c22f50d38082126a3a9c7850ea61102099c0e102651c9e0138393076e16c4355c6ab0e4d1de63c18778a1a308042e450cf89e614ba866c22d0265432e1758027060143262798558a15342a4328816b1f8614d2863c58f0ca2170a836c17305151c868368720a18b009c1db460988f21822861c0dd093a086408b50c181ba127c08b502b894e40aa85fc197022942f617680dd093e045c18e82130736181a85dc7332166045224dc2ed09360e7418e50b9800e004c03e50b79fd61cb285ac0070026080404050b38e8a1b7a858c463098542be26190ada0b21d62855c199022942a6328852d08aa170a1dbc2eb08e20e4c18043b5876a0fa41db4ffd80a23ff2853c58f090a117a852c39506013ede1778fb6a137086484d43a389360e8c18e50a38e8a1ae2850c4790c4e13a284dc0dd21351df636e86c58efa1b1284fc00b000e029a84ec0070151426e24a8047022d0c962c7861b0c0d08461788324841b0844137820c9fd301447f4477b8882177c3a987850ef542661a5847b09c5425e2e68afd052e294a2e6c291051a0a3c52f40af87ca0f7c1648670815702bc00980aa8b8f17b481245358b9a111c2e345318a6a111429846e78ee21b9a84ac4930985424e244810aa123163c2e2508f858a08e2846c06b01511d86387876081d7036c014818101d5422e0358080a113190431f869a8c13163c2e446058c0a113c304413581c212c409a471d857e3fea386c79f04d61c743865087843e42163cc87058f021c12841c4a90cd2180a840c6030c0208dc1d847738f0a1dca819d0331e5941fe071816d003941960209064a0fb06442ac507b802a117a83cc49f06370bb418d507785da012c18e47758ed21dd283ac1d7051541ce1398285030941c607084ad08bd41be7d986b28da7015c369906d8f0a1ad23aec75d0def1df437b506b898241a608a90679f661d62379c7830de54196176831b0e57015c39587830d65418e0b581aa8b27117c321859307f5418625084e4a0bf09ac38887950e11417615582d485ff0bac17f505b85da0c5a82cc7830e55415e06d80ea8c9318e4324505583561562829c639052a1922827c643209d414636086d4a09f16441fd504d88ce0cf4261504b80d601f2824c42b059e19ca823c641084e17f43385045817a0acc04680c8a08702f415b80630195407e155901ea0830a5c284864ca07f10bc16c86878e961d3438c465b8c820b0c21286870ce212a414e840b0cb613cc042503d884a40f23b6c4090a061db281ec6410d0e40ee16186728d53103432d40858c7e196432d858f08fe117a03fc07f00160212353c0050d521a9a27bc4f706b90cb6027832ca07319042f1867107d2166281bc42f0cca40d67d48746865b0bc41d684af065940ce3098f34a0630b3433a502f88f60c22816c47d029e139a815c0e10456054409950298ace123c262502788d203aa812c2c90cdd408e253813283bb0774145502183ae08ea80fc29105b1407600c80a8a03701ac05646758c8219d23bbc2ef01be00d400e46ab8d561dda80ccc8519060fea80bd0110eb5405624480350619404e3a28726a0231e14369500f869240362529004a01700c4102808080b7030c02d432785e20c9a802c2f106513ff617890048d8f3ff43634fb18a6e06c2357c6af0d991cee7d8873aa01313cc2aa50078c8204d425684b10ce940162598328a00712c4099500181c204d27ffc06b014d3ff63ca87469ff705ac0d84ff985e20cb27fbcfe7085d3fd607084b302693fce0b58ff18a3e062a7f7c7230d831df436047398f2a1ce23b2c77d0ec93fb631f865a9fd71e143904fe9896604ca357c6af0e751b963c586e49fcf1e243a44fe58e4e1d1436b4fe385363f2239fc7210f0a1cfa337c6410cdd3f8639087850eb53f7e2d382950c953f76279852c8f271e4c2b74fdb8dfe1e043c64fd982d606b27ebc4a309c513b61e58b7289d713ac22184ec9fab113c22a85549fa7110c22285549fa312a430145718ae21e4e3c987950ed53f3e2b7876f8d5e1dba7e6cfa90f0d3f2e07180e505153f260b5818a9f4718ec29d8fa29f8f18fc15185290cb93f167dc82d69f8703c414f81848dfb1e2c37e4fc185e60bd41fd4fbf83ae3eea7dec29112753eee0b5829f05153ee63c487129f6f12141874fb58da23ece3c186d88abb273c12f455b8ab611342ae47518e220b5238dc2d50d631ac438d46f18d621bc2352c6a50ea211027d8c7710f351bb63b886ec8dd31e54374476d8ade19343b687898f161e227d7c7111f5b1e543634fab8f3a1b3e3a686ce9f531e543c94fa784de08ea7d2c29f030d3e8e157841d0cca3e8616c89cf8f261e5438842dd8826105c4e742db882610ba12fc2dd04be0b6a7cfc1c10a7e15c27cec2a905b5) (q (ReplayFast.packedGroup 6 0x42ac7a35193a31e3e347c991932336428c3af91951f26463c7c6848f22e642942608f7b08c2119401a8f971ece07fc0a68108a33b05347f4519b9ca6466c01d8e8ca33746547298e6f004245cc02b5199806a0c3a8cbc76100ad46568c78f8d0686394a8c9c5671e8d3ede0a68f669d6b07f403d473781723ad21eec0331f6d0d8e18082ff080a0e1c1b1873707b94646239916ca1571264855518f9e8e3e4c7298e8d0076066c8c78fb30d864624792919100ce0164737519186da3e1c028900ea31f3d9c8c78e531e8e00ec8b986b30d7a015c7378059232245de8bb8eb4a32339bc1978e5323220cfc7bd5191a31e11ec019918d061a3c241af817b00c1463e729801f004a008c7848eb5231b054c23e918b83fa04228c4c4990ec5461e23c862309c54616027900ca2f71264010917aa3070d2c273518186ae13ea8bfc1d7047945f639486bb00ad45ee0cf805722f341bc08a5173a2e245cc7c68e531e8e04fc0a28f251ece3c24815803122df45bc76d51778172394a8bace5301663d9c0fe8eb4a2e7394c0a58f46a2e3394c8b88f09028a3d1a8b8ce531ece45c4792813f1e8d45c609b8e531e8e052c7c6847d2056042476d81fd22df02cc75a516d805205ec82b516b890e04223aec1cd0eba13128b4c3df0765459e23e8106a2cb40443ad84c0a2c70e54180516188ea415c7f28300a2bf09e40c5515d8912041a8adc4950286045281ec669207945160169144a2b3078c03f5119809244628abc5b508bd455606280d880bf1afc02f5153857a0ba2873c04521ee066c873515182e6117a8a7cfe109894536226852aa2973f8425e408981121a9a7f7c46d00b200ac0bf80611fde0bfa8a4c42d01b1451e25084770aea13928a2c39505f9450e164828aa2833f54305513f8816195288ec58f0c2e44723abc4f30ead44f62388300a277119c3c25139832e04523bec1970ef943f6251861921f944de2d38efca2373b840a08ee4a22b10e417f50c7a16e0c72263c1c71f4513162638439098942fe3ac84bca17b10ac068435986b2016a673cce519ce0fea85dc27f047d42ce8528467005a1d6c7f58300a1533eb406450a78086065c24a8114a14b119c2605081a16643027d3cfa705d141ae23b84e2a0d318d42c78632a04f409c83c5041894215ec27584e70d023f4a81ecfd522391df6033877d0229409e39a86e10229401e10980aa865712cc1954fdf809642f23cac47f215101ce7e080728f1712c48404727867e1c9a3b6c6390ed91e1624a906a8f0712548344781892e42ea3bfc0e1200d1dc619b911a8ed300ec88a450d8aca14323b1c03f217d1d5e17790a687470bb41d1475581b6409a3a6c6392081196e32d903c818f02f406340cb817a032a327c6390c9d03be06d80ee81db036c07642fb85d60bea17ec2eb05f90c0e1758302819b02f406640c9817a032208cc0dd0231044e06e8112863b0bb418e411581ba0452330c63b0cc1199e31d86668cc718ec331474b8c723f7a325c6390c950c661768318863f0bb418f464d8c721932332c63b0cc91d1619e90a48e87185c863470f8e9a1d2a356c70f0d591aee38786ba8e671d1439947378ee21cda37fc7810dfd13c63c584f084d71e2c13546a38f2a1a8a380c7950e011d063b4877e8d7f1e1435f40058f060012278c76309e111063ab84408e171d5422043dd8e860f72351c74107b909ae385826a800b1a8c00246ad8d5a001289ac4550a5944a62558210a1ef011487b50c180964302869c33921a5424e06f909281d711bc0755079809641e227bc2f309ed1aa631f86a8a087107c821503b8c8240ea817c2ef205d40b6253902c8b33190c2cc417581c605d2336c6410cd919c632086708ce71904339413181c204c2097c0e1025d0d76179835c8217037c085410981be0422082c0df0209041e06f8106825b0384096430b85de0c2a188c2ef062113ee32284fa8cb318fc32c46578c7e195a32ac63f0ca90cae178832a83c303940f0438f85ea0e3a081c0df0205034605f80d08cbb18fc32e430d85de0c32184c2ef0611400e0269002a20b12bc882502b809a40aa823c2c9208d412632090489feb01447fa501585de40527e3c40d1f8d42be13f827904750c5e24982ed215e0c5a893c33d2251063e1178324822f125406e9127022d06260c48271031d429601690a4a0d70504835513389564012898c4f30a553efe1628fbea25f159c25e46e18e1e1b82896c227051541a60a080dd20520664834511d89524472835c0dd0332159c8355067a0ce130221dc43b0bbd44ae2139030a25300b48268fe12149449e83384c2a007038411b9002a19b0384866512580a24012888c61b22214296175846721494466176911880e7413c1fd8073071d448e03783faa24303740cf811486030bac180511f81ba045a85dc0dd21ee067c85d511d8cd21802863c47f218d446e232861521293fa60708fe8a2330e7c18e50ab81ba42aa88bd0b920093fa61158fe8a22b125485f511388ce123c2b384c0a223163c24290d0a19b12c4866510f89e619a42aa510d8066412a885c75f0d731d1435c8056a21313cc328852a8ec31aec3b084c0a1b31d8435d43ab87564362883c4a506530bc4194510585e2013c1d6832a86530cbc1945037882a40da881d0e509cd440623883990b651b0e3c186c28a1b) (ReplayFast.packedGroup 6 0x1b4291acd1505e23634025849f05de35d40158449020e04dc60d83352467015c35992319f6648be89c8c808e6f030406180e1003a112439b8c53245e33b4083814d1ab148be4108145183520861778d7508ea00ac1788d8d18360cd4918481b8082015a39bc3e707f20bbc1b382f1245a05f42378811245e3124625802f0e6e313c2b484930666051c8b287548e6f0f9c1fc82ef06ce05f4408922f04e615f440d85031042197439b8c44a45f05f4237844905e20bbc256827307ce00a41b08d6d245e35c42be881b0a063614410865d1d1a461c09b832f181e48c602086d2a45f05f41778569103615fc6c2522d88920bc4177922d02fe20441b08ce31ada041c0a78c0f1ae20cec2b4880d0702206a916cc39020e0534622522b98ae314c2318273050a062c62080c104f6030c61e81ad0332200c0be8c3901be1ddc00e8c4905e2312c02583330f09200e06080c31006200400e522982fa30e2859c0c301821ddc624803117e230cc1a090b30732316c2438c45029a489e0ff8104a44b100c7e2864c8e2b0aa410d82d70e0a1c52911c0e301c206aa910c09b01420072907c205241d487e0b881b0a43b1464287845ea43716e42e0845ea433113c22185c8a42f0fc41f583b2a42b0b04167869ea19f15e48675213823606ba908c27104da04740d5520f890e042a906c2cd241717ac0d9c4270ce106be0d98279035d48262a786fea40f046c8f4d0af03591e3e282878d838e1e4a37fc2cd0ce51b9e2d382970a0a19243c6878f0dfe1b9c8f452058b4e16a45bb469388161a4a901c4b1025d480614e8feca3e7108415d85dd23e5068e0b18063034547fe29e91fd8576108433251fb884e40ea8fcc483020d47de03186f183461bc41b846938d263fb28fac4090c991c3631d85d503aa1c343314fff845601347ff51f3812e03363338fab019947c638486e303051bbe37781a2a3df013409651ed890604128f5c5ed0ce11c0e135870304351bbe36786eea3d30714074818304d207b28f3c53d0cc147960ea81ec8e9b10243a651e38d1647862de86588f270abc29d841d0f25477e28d851108bd47761578662a37b10748de51db852a16bc325468f85461a3a8ecc16b059a06c28ebc41f057646f28eac0f1040d474e25384e2a3a314f433251cf81e20552187c481061d469621091a4a39b0b548e5cfb90c99472629d8792a38f102c32c5085a10a198a10ec10d04393f6e14a8fdb0c95471638286ca8d1f102c34751c3895a04ba8e0c13b1e2946fe09381aa8d1f1a3c8d951bd8a7619928ddc185090604228dcc0f1041146de087821ca36b0d441b85175888e45d28d9c51f1fd91486290818a8f271e4c33251b18d5e0dc28a0c4a9228146be2578210a35b151c3324fdb9fb607ba39dc6650e760dc28d5c27f030d2f4613c8186970f101c2d2864a89db13b45c383c917a146a62848978a34f177433151a5856a175433151a39fa612842735199894e04ba378c6f10e7946362438104a2ef0d741fd44ed87a213b28bac4550a5545c60188102a2df021c2e7823ca2b3046c0d5513d949a151c5544ec388fa0412708c1050206110c00381309bf328ac0318a069be73b0c6fc804b009237ca6fccec31c22011c6fc4ec3807a00fc0208ec29ef711d48b64f6788f23a327a3c49f02291b4e369916c9e4b009436991a09e1300fc02b4e8d894215ec31184e49cdf10943384e538afa139a35cc399227901b635c86de80bf394c0368f2522ee017c09d917100623c2202fce6f1ca63a3401d805f1ef6009c02b86b31f6601b47928f671e8d3e360f180ec9ecf3d9c7378e531d1a00ec02f8f7b004e015c35a901122ee01b47928439092a3e347c98f871e113d1e89c8f46a24b01640898fb780ca024c3534e6f80be3dec19f8e5280bf39bc7db8f8d22ee00cc8ac806d1e4a12547298e8d00b20c2c1af805f0db6449202fce530042017a8acc32f22b143ce22790f2a2b301b47928e531d1a3edc7c684950286466c3598fb3224b1d8c7a34fb7869645dc23d8033061d3e6e011833f22c53e5e24491989db715f484c406d80da3e347b3902b1db53e4e018918c9db73b6c05b8e529f0f4564076473788f2054431390608103053c084406d8e6e3e4c25680811ca601b48b74dbf809a08ac099406d8e6e3e4c256806d01030134099822b1ecd01b60408e531d1a00ec7a38edb00da01fc7cb84651ca6052c0f18f9b0d6a40447c380ed1b7d3e1e7c38e529f37394c02b8f87804a36fe8ba8f0881033e4c25691251ca501b603682011ecd01b67468f470e6e06a47848dbf00da02026dfce53029600cc7378f7b23420d0436b90a3233506a60188487040a0422036c7371f2612b46df8dbd002601b409881330352069c11e828b04020b8c12e86251f351cde39b8f871ca63a347a3803b1f2612b402883291ca6052c7db80570d6a40447b3814d1e1246847374fb79f6e394a39bce530676124c746803b23461acc82c91191db6013418e839b1ece08ac80d8736a34704dc72980571f6f00947db51a188d245b28cac489006a0c427dbcfb71e11464e37b81cca31f124c19d802508d2465a892c32f067644947c3517388aa11142e44f939f2645cc8c78f8d1cde46548c98f091e8e467e234848f0ace45948b6519b804200ec02b5193a3361acc7d98f9322e6394c8c98f25007e))) (q (q (ReplayFast.packedGroup 6 0x324c23c8e8d19f9324e25083f904e60f9c32e89f919fa15ec4fb850313da0d9c1ba847b09cd203e0bf81d10e6e09cc142818b07f203041f380c30eee00c423e8367101e489c32e8c93027e342464a8d1d06c20e645414c9393da27e4281857d13ed203e0bf8d051a9a04fc407454b8a96053c86c454b83a2128439b800d001e09cc142818b018209ec0618131026642cc3bb847d1d86324c22a854b0de640b4122832f18e635347f7c3611fdd42ce66f902b016e32ea649c4a1001e0304139828101861ddc018847d1d8641c43d48c731a9a082c1b085b71fde0cbc27447a985020fd486687a890070a041fa8c39189e311423e84a7219a200a3b3c76720260bfa401c45f0f53489c2cc4765981e00d45ff41d1850a09ec0d881d08db308ac6a8450b8456029a0e8c73704e60a140c587a91076200c2b281d117fe142c3b286d919ad1d963d481d10a162ffc139828503161cdc40185651076007c3b290b32002324c86cc15119bd324e00f8bff02be33a41158cbb007a436402b83410166338c0198c92a1b3159435b86f7104231a2859c48d0966129c6728ce90082118c19d91968ecb27a40cd8c688a172ffc09b922f029604c42538ce883a31ea40e88137245e05140a38131094e305a0e8d0b304e60a140c587370f52200c277883b0aca11bc07586d50eca1bdc410850b039a07440cc8c6b107609cc142818b21b20b4405f838301b14366168864707de09ec4a8913d0cea1dfc33985ed086e1a82859c273050a062c39b87a9100620ec00f8c3917e211bc0a290570da23ecc85990d9187a00fc85550d98aca30e4237801f028a415c808875b21b2313c0a88c44a1b3123c1a184c0a16709cc142818b230627a2410c19b0399200e41d8802901f0d844f64803900600cc60f80b91969200e62b83f907ce0d9c4018d788f5309cc142818b07f203041f380c30eee0d9c3d48d79101e315a40dc17f11951f5e25381308f530f9c1fc80c301821ddc1b38737006209cc142818b0aca1f5c40d8c4917e230cc23687a9187a04c424684a7189e052c85947a9827e1ea240dc17f10360d845228833148a0fbc13d8131096219d454685471501206e0bf8565181e206c68481310966129c6b68d710676052c4f5838113ed206e0cc813f13d11f5e2b280c301821ddc09b87d702fe203c607881b1a121b660cc8499007e073436c81149037030c0608777102b05346a6480f82fe200e1b088ca8faf04dc2b28031018603043bb8c4917e230cc23687a9187a053c627848f21651ea60cc8499007e045436d8feb1f351cde139828503160fe4060827b07ce030c39b87a901be039c3bb880b103600741b382f10fae200c0bf922d18ae31246258c3d245606b42b28199189e20dc26f8bf1066a20c2401c2f1050a09ec6298db51aea363440181ad1a2a06643d64803892e00ac09b814f1836368419a804100ae159c86c90a48faf09cc142818b0f52206c39b827b0fae36d440781b11005203e0cd8c808faf09cc142818b07ce0fe406180c10f521ddc1b380df003a206c073873704f648b40d687d68f531cdc13982850316030413d80c3101e205441081ad01c2007441d87a8904320ec06080c3100648a43eb8db519da066468a80e1003a1144098813710411f5e40180c1018620cc070801d05de1f5a914c80318ae460e0cd8c2e907720ec9148c52902b203c39b8273050a062c1fc80c104f60f9c061836705de007407081ad1066200c41d881518a520ee0bd817f19d920ce419819b032e3462419c3f907de0f9c1fa8c6b03324062407c73704e60a140c583f9018209ec1f380c31a72310469e8cdb101e06041b382ef003a03840d68d011006204e0cf8c6e8e6f09cc142818b07f203041f380c3017e1cdc69c8c411036336c0c0880f06ce0bbc00e80e108a61f546808833026e48dc0758d310da2127c0258fb3022a204c0318c6e90670384680845308961f8c09e8d350afa460a407ccdb03020304061880f06c234b4177801d01c2112c680830d0696301c0ac813b0fc5206e6208d3904e60a140c580c10186037c3bb880b003a34b409b82f106c211b40158d3110660bfc3948c070d76206a419c335180d205661e8c2f1872065c0be88029017030406192308e6f202c139828503161cdc06080c3102a05f40bf8c3901be00740bf80c3018205f461c877707ce0fe41b38c3d050a09ec0d58c2f1076065c28488329077115c2288c3d050a09cc13d83e7035630bc2ac81970afe3fb441d5231820e037c224801c902b09cc142818b0e6e202c91883e707f20d9c40a4811855a0b5a407c0c10186203c408801c902b0a14060827b018602fc0d588030fae007440987d5246a203a3ebc0bf102a20443eb923580c631d41b08c2ea46309cc142818b0182030c17787a7003948be9178139028a300a917ccd7027e2ffa405c273050a062c39b80c107de09ec0618c531a2a48c400e80df0896114c22c8ced02f604e43f192351aea48dc6c688132472202c18a922f102e1b6c80891a122da3684239857d09c636e42aa85eb0c4619c291cc0df0696056291bd005068e056291ac273050a062c68a80df19da04e4629817b0fc63dec3688fb3245e36348078158a45f127c025922ea46309cc142818b0e6e345462982ef05e235d46c6802b093e012c91a8ced02f611d409c90572462) (ReplayFast.packedGroup 6 0x449c3ad8bf91fd640441db8f7b18462ffc100803101052a2e178801c845712542498491091e123423384b70ac208ac5448c1f184e443c6154a89804e431417f835f151237146e8910f1ba92a2623f88611b9244246ec486188fe163c3a18dcd1a4a206e27990708ecb36646ce87431b2908ae178822b10c2304c6cc8d9d218a185c6ca40b1816234a2115c2ef05e20d32058c0b11a6a152c06080bf103602a40538213045608bc6808d451a822a2c54487650c263a326a0c3f507de0ebc1788d450c2603040618d41003a037c66d8469027a3a3608b803f180d3506197833d19270c3c6964a8b8686301a544c143180d206e40d8cbe950f124430984c2903702dc603480f86ca0c223b2c46708d234b401a8cda8e6f03ec0c246f3826e0524694918b19b5116e060807c8163310406180c10de602c400e82ef1a5a00ac1788d3108ae116c393854b08ee0a14139858306621cdc0c28cdb0a5e11d41af82ff0e3e3ecc82c8c0721a63514694862109ca04dc0a88fdf1a011cde3b2873709c91d9669482f11a620bbc69683ef07ea189c3108d411a8a0ebc1c9839d10e51cde0a98d288163310406f8cdb005209cc142818508b21bcc393854b08ee1cdc3b284df0a5e0d7c19780df19b60d2c1a48d2d1a6211d4058871f05fd1d9606f8273050a061422c847707ce160c29684e30eca19643138d288ecb18a469447378e6e301a058c0e11a02012c24f80c1017e416488c849b063a32fc6a2839b016208bc694473781be336c0708d0102761e92393c0c10186436a379c54b08ee31041428273001e00343b28d2d0e6e04dc603833f0b06203c393844d0a5e061401886f28e4f301c696833f101e160c23b84e709ca0d243938d3109e6206a541c33f0d6a1acc7f59059218a434c6a086191a89206e0208c6f00b2206a407c58308ee203c52cc37509cd206e637828504f634f40d890fb0262067c680480f8942129c2528d3d1a0234c401f8c6f00b2067c87d472788be14ac306858b0c8e16d46a084710e4d200e22685328ec3010419f86b50d663fac82c90c5093635042c78d448e6f1d946968c07067e007c2a58c41050a09cc2c187610062061466d84750e6e1ad47f590c505fe35041af85310ca2352239bd19b18dd152e39b80ef0a9634b43b2cc0700661bca2a5c0ef188234e439b854b0302336c0188761980e1bce05c8c988a970f9c1fc82f706ce03bc6208d3906c209cc142818b119503be0778c1b01de1cdc2a58d75003e314c3798ced03a300c40e846f3828a3dec36b90a30de636843b08d8d00820cd402b46f3828a3dec36b90a306821bca3b0c1451ef61b5c85191070de7466c64046d983a2306a2a5cc1b0066074605c8cb081df1cdc0e8854b17e2007c36c913318261bcc1b08765181e11bc0198bf901de40443ad8a83182e15a40a38493066e1302379c54b03a21cdc139828503162fc436c9133182605fc00f86f30eca303c0198bf901de1b543608bf50deb016403046f387f20f9c17b833106ce29da36cc7370a962fc41fc83e70de60bdc1b083670db11bce1978765181e11bc1a58345182e304c2b481470926459407546d98a9609cc142818b10362fc2077c46f01ce05fc07580ef026e48bc0a381e9181612b460b90a11845152e0e88737003e152c3798c4b09561bd4627856908c6052c3b0883b18721b6480890050eb60cbc1a284c518920f2c8b04761806202e461946f58a961bcc8078c4a8de7152c0e88737003e1be462784a10de60ce400f804100ae1ad47f590110dea30e423786d88deb0304061877700623124619846d1f351bce6278737001a003c1398285031609ec09b813f028a30f461c8803188a04c4099847d020a115412286f28db320ec82b8c388a97074439b801f04e60a140c5854b0db21bd463e86f9808215a4231814b0676124c8cb46f582fe007c02c86f50df235c401a8ce9028a03ac36a86c100b91be619a8fee8deb15a4231814b0676124c3b0919a8db3007c37c817f1b1215a40a5880f0db61bd40e6819114b200cc6548c79214e343405984ad20021b646644a5987f20f9c1b38d6d06c20d04543838114ed203e23183f901820fbc1f383f501863fac80880eb19ce1ddc6b6836106820bfa37cc3f907ce12ac802832f068a0d9c52c817f1fde203c6b881910ad2052c0e6919b21461be252cc17f18ea31f41b0856907022a1a407c03b1fde35c4407814b032e456c40ad06f2335203e01d8d711a12118c0a581310da62054671454b8a960514237916d0dae428c0e88737003e403c40786d32336010463c480f901e0ce4139817f050a062c6ca80e704e60a0419f8d6d0066083c65481e9072e2962407c14508de45b436a86c1094205fc00f8479101e018400180590da60cbc2be84e30c4e31ca407c01f101e0d2c541c35f205d203e1b0846f094215f440791871b09203e0a2832f06921b4c0208d6c8a9707440bf873704e60a140c583f901820f9c061854b101e2a0c3bb815306ce232c1b08d4c950705fc00f8273050a062c1f38cd702aa00fc746865d19ea2a0c1af83611926338c270902e950712841fc83e70afa2a0c1b390990c5233f2541ca8b19fa18a454485a515053a3609b84790c4e324c250857d2132138c671832f08da45f417f4c9389420d8476d8ce2901f152c0bf81d104e60a140c5880f245e)) (q (ReplayFast.packedGroup 6 0x2302644cbff091a129c2528c03245e304c0cc804b1ef63ed408a47a9826e302c27286290c4e196217bc54b09e615e417b8c890f5133d601280211871322623b90cf0a5a128413983ef04f60f9c2aa837509c619dc32c86190ce11fd60a28f7a8f53152c17b8861045602c46278c171ae200843d487f519d23dec36b90a31912466c63e4c89865e0cd48998d888feb305c64487f5007631f23fac483219e0d7c3d488611ae2015c35a8feb05fe11c46d487f5228a32b23fac031241d1ea62798137027e05146888ce91aaa0384256848310161ea4007845e85ef152c11580b1050a09cc0c287f505ee313c67a8137027e34446aa84ad1b7e02dc6654cf58af232240108cf50952443c6d84cf58906037c2bc84f307de09ec14083f51b5a1cac6c482f1095644cc22f85550b3219c432883750a551cae020872b21a533462bc90c8995312842aa42f78942152c279857904e60a140c28c8907de09ec6548cf505ee0fd42508273050a06142a5848301be15e427982810c46166422f8555001e12842a58273050a0614241857909e619dc668852a99eb0fbc25084830af213cc13d80bf09c60dd429585550ce219ec33e80d8995312842a5857904e60a140c28483195213940a7857909e61284142827b20a932a6250854b09e615e41398285030a120c64480c30182037c1f3861d0c3219642958ca9003a33466688fc314b1334608484e10f7132a625080df001e435a64ac5e30aa91fd6058822b0a9615e41398285030a120c06180c10eee037c6078c170942403c3fa801d006203cc5fc84e5072a32a460983ef07ea309c1d7839d12b11fd680787f490a30ebc054823c8feb003c60984a1090615e41f783f5192a13940848ca9184e0ebc1ce88830fea0724428824f181532a63108c0a992b054c6054c89818603043bb832f22661d946098331181d1d9619f83391ad908ae2a58285018209cc061822b0eca32243bb818510c1322619791330686304c1998c0e8ecb08ac1a187649043203c6b647658eca02c45f88c1f17fe159c0bd814723421b5437b882117e9203e240880e8ecb08ac058854b050a09ec6448c1f0ace2fd40d8819b0eca23ba644c0c301821ddc058854b068235e42b38c890b0a3612644cd79050a09ec0d88c75033623ba639cc4910c312044304c639872312c545c041231d1d962c28c2a8e87142c5fa465f80961e12285c05906da439a21dc04521d10bde3388554845702c42a58285018209cc061822b05ee2fc460784810eee06145ff81472342467c8088c1f0eb613cc21d8615184630ac32885770a5910ee06180c10eee2ffc0a38469212a1d0c60942f78162152c0a582f70a1631243b284c5205215846bc8d8509e62a2c35990590ef2318c6b684ab1ff2443c2aa839b1b02197c248843b150d318e24990d30ee21d746c08d7d0736447262dc0b91a823292545d19b18e91d96010814b0eb61d7c80890a32342015c67180b7008200fc6a68cc71ada4674684450b8162052c2a58285018209cc0618777030a142c61c8469004a1d943ad901101da078c05b80b9186e30cc544c03321151d9606180c10eee30e42349029212a315c6258743868a44ca285c4810296142c3b287428a17030c06087770902052c28590a30ebe40a4678886186ca433a285c021018202fc02b80b7007e337c65d850b19ad1d9623491a1202e2a1a3a1c021029605ec8d08f25233e1b5436b90110006010436090a30eb60184262835f0ac214bc54584f31b210bde058814b0a96030406186150c260bdc3bb87650e86316c67a8f250076321a3b2c14b18be33e4792803b19111d0e06180c10eee0bbc0a5874318c633f4792919f007e218217bcd7d1b0a1d0c6c0422b8162152c11586150c261d940a582f68ecb308c6158743184d0bde2a580b10456184c30a860d004e2a2417b871f1fd641643ad91130eca42942b08f09151631cc1e1875c98e731cc6ca4c91992212b42548d20992337242588d1895172a2c25584af1b911d96058854b04562a2417b8feb0eb6444c3098615091a124c3b24c7387de0fd46c88d991b3a3434334858f0f151d962a58c910eca15e45454a89804e184c30a84670d6a428c7f5875f0602444c1dd8c9118e6123424984950eca0bc454485771bb221846ea4a8988ce1d941788a8898e7428c3af911319221acc82c90a50eba15846398764992337246e687431b8931ce25584f305e2428c3af91130d663ecc35a8feb08ce2a243b4803f022a06442ab8c8d0cd232223aec041063908ae3ae814b18e61ad48518feb0ebe1314115904c98e71d740a5846705ee3fac3ad84c52226413454390950ac212345458c4b233631e2545ca8b18be466c6444a8b865a2a2c88780b7199d2a2e05b8cd285ef052c01382f70e8a0edc5458c45233631ca545c057151600fc68e90dd19292a2e02b8041016e030406180e1192205346688ca9006e2a2a668c0bf19a1324605f8057016e01046488cd19ffe01fc1008cd0992332a47f48c909a830304018807c8ebb119c5f88c0b00561d7409b814702822ffc6018d410e8a0edc5fc81a9184535068668c2709220fbc1fa871f1fd641643ad84bd0ace307c2568dbf17fa0ecc88c8ff918251d766a0848d092212546138c03045a4334800814d03222ffc0bd91a10eba1b5c809822a9a8300ac23380c10986) (ReplayFast.packedGroup 6 0x2fc46038039000e04ac35e872382f647e45ff46bd90c2303c1988bfd073e0fbc1fa8313076229ec35e90f9069904ae142827b036215e4279803b025604740268bfd073e2fc401c8015000e005c13983e705020fd40bb8185090641c408486bd0a56486c2cc910f0cb11af61af8365181e00ac19886f50d7a1b0482c8723222a0c723bec03b009a2ff41cf83ef07ea0c4c1d8877d183e0db4569477d807601345fe839f07de0fd418983b1180e12b43be8c17066e2afc1c08adf219215a460d477d895a0fbc1fa8313007601341d88bfd073e2b4c5fe839f07de0fd418983b117e2301c5248ab7157d0e5e603803b000e0a1413d810d032e06ac3be8137245e050460b8c0b08fa3e4c0848bf903fe308c1cb88e88efb00ec086827b050a06ac6038197093e2fc402c803922721df436f8fb306da1ccc3ac8c1f14920c7424d839b184e2b6c60b8771184644746154adb8afa156c3348c2a94930c4c5f88c07050a09cc1f783f5066e0cc418a8c17181e15f4250855b213243240c58c1b02fe29242f583ae956f0d2c2be8c0f21923fbc60d4a458182008c67a8eb5186527f621b865890a327ac17c89f08f5b464c36a4795989e05ec674405d80ba31223a1c58109c91c9e1fc83ef07ce0fd4625817b19cd0ca633b865880bb05ec67140038006017217bccf11aba3e4c65a422b8166332a058c47705020fd4279914708be189c3108598807708ac05882f70076313c6d28c170e861e543d68d11027e00fc85586db0dbe40448518c7d06521c9c01980311ae21fd467447ad85e2030406180e10966007401980311ae233a40a28f7b0dae428c63e83298652466a3cac22b0076305c05c8cac8e8708ac01d87431b111dde06080311d691d0e115803b182e0bdc6d280b1189e0ce42858c7c80770bdc058854b050a030413980c308ee160c3ca81850eee00ec5f88c1f181e1eb44288c1306621d0a3d6cc1f018603043bb828504f6129c25284a30e4e300c0d6803103322fe46138c13181e0fbc1fa83af072a0e7456d403b93fa02c414282f704f606c406180c104e61e540c287770f52152c2c183f907de0f9c1fa8a45091a129c25284a31066290c3d68675027e00ec5058a07140214ec80c4a4593fa02c414282f704f606c41398795030a152c2c1847710a21eb40988833148604fc4554a43987a3464686850b18d51eb617b80b1050a09ec0d880c3018209cc3ca818501be03cc0a7801d10661eb2428c0df0182030c178834910a127f606180c104e60a143ca81850eee037c2a5858308ee0cbc3b282f1094a214600e80f309cd1ea6010802718911e5617b828504f606c452189fd05ee152c1ba858308ee02c480787a910661e523d4c0c104e60fbc13d828107ea02fc253813102a2400427182e90c3a21423cac54b0f521e544fe8375201e1d944714a4393fa02fc1bc80d893fb152c3d4858308ee030413983e7018614bc298845708b2113400e89fd0cb2290c31484e509c6054c01b8a45049a01fa522c0bf06fe0362521c9fd0a961ea43ca80b1148604dc68e8a029487152c2c1853107ce09cc4fe86590186030423b852f08ae116400e801f089a1ea43ca82f701620a1413d8c8d191206b462d84e30d1a20cc52188e111de071c5228a4705f23532521ca431582071c55b4c5b865e0d2469086b50d663fac82c8c87218a316a643cd951b8a43dc6434d2180ae01046a84c8d84e60a044fe82090a961ea406180c10b0611dc297845708b2323400e4cf999e2339424b90649407051466f49fd8a96160c23b852f089a1ea43ca82f701620a1413d81b113fa04dc09f813109ca189c68249fd850a0bdc13d81b10a96160c298865108ee14bc22680b104e6280c09884e51066189c4f48a0705d2071c4fe4a0394060d2417b827b07de152c2c185310ca219cc06180c108ee14bc22b8459003a113422a83f509c233e430190fd0f160ec4117815501ee172267cc2f704f6280c1a4832f0a96160c29886510186030423b852f08ae116400e87a90f2a02c413980bf06fe33e417480d899f30fd41f783af003e030405f815102a620cc06c80a905a237cc02b86b50d6e404437b81cb19f234843958c4a9a4305ec6788c6922f6335a67ccc5f1b021fd467c4a038a96160c29886510186030423b852f08ae116400e801f089a1ea427384e3026e18642de8a031912323603f80369407152c3d4879505ee02c45018dc91a32320c24e803a9407349424c8c8d007700ec3b186df2146403c3b280568f5311dc1b2834b06111e5617b8c1f17e2152c2c1847701621ea42968531089a280c3ca8c0309322fd402c80431a421df409b922f244e302a690c36d201e304a3cac0b105ee152c23b858317e21ea4298852d089a280c690837509ce152c61586230f29296682880609407280c605815114b1348609881511815280e6078c2308e2307c6018bf5008634845018c0a9a43300c5ff922f22da3ed48554a0382a629623d4cc0f183e160c23b828504f61ea46448c03035a06646058153244e3e4c6118bf90732291c56e81c51405347613982811d86202c018820a991309cc14084a7029e1394761880b026616f4018824504151ea660f858308ee09cc1f38c891a3a1ea45ff8c8902f6302c1f783f502a243346df8c2717fa0ecc1d089f29a3b2ffc0bd8c1f050a09ec60181ad0332)))) (q (q (ReplayFast.packedGroup 6 0x3422355c34506d5152e045832f06d6152c1a08cc70eee02cc65246a398fa0d0463a454b99961ddc0598cac88b7015c8cd8a448457116c69a8c41007631bc0288d01007202c4045854b22f608ac69e454b865e0d041b58d2c88b700ec13d828500a206ac058822b106622aa21dcff70c990dae1b29014845709ec01d828500a206ac04581d189e612ac2bc85588163022c09b80b1021610ec241803b000e074408481fd132a01341b5814b045632b21b5c0b10216265401d804d06d510ee21d8d350292336a21dc14b028a33a21b5c0b1197e34d40a48cdb090600ec00386f3016632620e8cd55029634a2058c10b03a202c41b541d1887604dc23b858303a110ee21d80b1826e042c01d804d009e116c0588055151e00ec01c843d027e3104637819f00b243ec698443d9486340221dc43b04f6129c1f784a10cea10f4085845b0a96160417384370d3d152e085843b094e2ada21ec10b094e116c3148ab6887710ec09b803b000e459c23b8109002e042c06f828107ea10f420280b103fe166422f851109ca091455b828504f606c4097443d826e11dc21d803b000e042400b810b01be0a1413d828107ea08f421e845b025e06c4279845f0b6e166222dcd05027e34a221ec13708ee160c272443b826e0e1c253843b18161014615443b870e04dc21d8cdb1406129c67e840588ee101221dc4a708ee04dc0a28d291a9210163148742870f48bc6808cdb0276301a1b5c0b719810da6355910086c70db421d41d18c42438a077c07d041d024e25485588117306c0498d7501de33b423a802f01160cbc1b186b51fd61acc82c9011070207446c6834d218a434c6dc8dbd08f21864251858f09ca172409b8f8c86c707446c68041012635d40778ced005e022c1978057028a34e20e8c0931aea03bc676802f01160cbc1a48da10292074402b80b9196203bc676808b069236840a480931aea11d401786b520223e1a0e8c0390a9503be07781d1183503be0778da10db23e4c6ac40ef9836037c06080c301de3634178801d009e2b6a077cbfd0082124c0498d75004e119c045832f17da02ec6298c812336419435a86b321460dac1b4836d1fd63ecc82c875f1b6a0c0417f875d098613045ff840507360e1c30686a30ed60d8c68a856f01de01346e08ccd207a0e8c02f43638ec615ba18cc041004e015c83286b50d660dac1b48feb20b20d8c3ae4093812632c40198319012702e460d408b811600ec21e8ccd009e024a21ecc1b0076001c059831988b632c2049cd8d0672306a045cbf11aea00ec01c8007050a09cc05f8bf9183610f4028804d1902363466682ed1a72062c62980212336016435a86b320b20c6409080930fba26e404586a6863327ac8ae883a81270bb401c8121023a024c353843f21ea20aa049c093012a2abc0318318887b320468a8c1b17f200ec21e8ccd009e363424f8d3918a620543b1443d9a2a306c5fc803b007234e462981970042466c02c843d0d652fe660d8bfd17f236825fec14b1a712fe601d8007026e0a141398d39031605148b38cec97e300ec69c8bfd009a306c6668bf9029605146d08bf119d92fe601d8bfd1836009c69c8c8100a236345fc803900ae1ad4359901120b243dc6da8c030872124c6d0857d205a33b441d9056980700ec5fe80511b1a2fe460d80270072015c3599059009a44646664bff8ac215f48528da097fb34e45fc803b0072345460d8027027e2ff46c6849f24652ff669c8d15183604fc0138bf9007600e40278c81199a065c02b86b3087a0164629406d80da1d8a5fcc33f18352fd606080c301c2014400e4bf19ab23e4c0598cb095b702dc666443d81ba1b0c7d981150226019421e80930009202e018880a957f118c0a184c0956f352409f8d24951f34f409f8d1894f73ebc16b4a639a6a0cec6984995932a34040a58d10932b04fc0a18d34872f10848d28fab2089073e6318c4e8217042c5fa412ba21e0212058c015002e1284058410b97e2301c01d8007050a09ec0958c1300a2300c0d581970216073c60b8141214e1b7437b899518360e5c53181cc839f301c01d812b18260144027827b050a06ac60181970216302c5fe8bf1000e09cc53d8397039e06147c980b517f1073e8b381ce94f7042c603803b0256304c0288c03032e09ec14281ab17e2001c139818b1836459c0bf81cfa45e27a2085cc07007604ac60980511806065c13d82850356013c5f8827307de0fd408584a5039e062c60d817f069229ec5268565183e30ac2ad82110cd20eca53dc5871855073e08585830256304c0858349021611dc0958c13094a00ec02784e3094a0fbc1fa8211185618741d9410b826e00ec0958c13180e0144601819704f60a140d58bf10072001c13983e7017e305c0ac815d092a429c36e86f7132a306c2418a63039e0734168817701b2042c1bc8383086e07fc32c853094c715842b38c1f095643224cac17f0ad207323bed0150e470d940c546bd9306018c4f7439782ee1c8a095c03b072e300c0268bfd073e0fbc1fa831307622fc4603828504e602fc09581910336307c35e818b183605fc4ca8063151d1af62568cd0825700ec1cb8c03009a2ff41f783f506260ec43be812702561af2524c47709cd1af61cf8bf1180e0a1413980bf0316306c0bf8a63011a2652095c28504f606c401d811d009a) (q (ReplayFast.packedGroup 6 0x140854039893e012c7d9907d0229008e017847520ad0016045805d004600e400281090ec900e6002802300ba00ec027808b021211dc252832f0b06138c1f783f5007218841d9821080730cfc6a6402380c20174045800508ee02c414280c104f6030c2c1812100460bc42528bf5069206ac27181d1106620b400e8039009e09ec14281ab106620ac417828100ae1ad43598fb30d8601942a58c3d18d632f4692811d0c5208e4557406587f20fbc1f383f518ae346480c9125199d008e1f7802307ce0fe41fa808b000a01740848d6d1896018409080b1007600e402b86b520221fd467386b30d863ecc175828504f631e404080591b2206c42a5819b1a1a01940a7804d0fca02246644023800a01a4010802319ea30cc7c98c44824304243d440bb802e41ea034c08b000a01740348081894213cc2ba828504f6415401d801508ee128400b84f308be15d414083f50176451c09085990b6e16d404090730a59048600a84770942005c279845f0aea325208ec0591f6d02ee250857509e602ec01d4069808202c402b86b31f661ad401d82ed00c200141fc83ef07ce0fd408e804d024210e421f849718ae406466786d300b21a9c03482f68243010402b86b320b2419418e8121073e333a090c36d073e319a08ec313087a20cc7a3409585fe3f9482b4061811601740308d31012a001423b80b10b06042469680271a6201041f783f50076015c39586b315061d846a28fb320b2128c7ef84e51a02048402683b10c0d04261a5830e812b0cbc19a8c9280c300ec0278cbf00ba0304059807d19310176003803a80a7127c813400580ba00140298d8918f234c40588c4b011607348cd86b31f66429c68686b50d7e008402c8483007600e400a8007002e0a041fa809509e612b483885790ab2155408e8109020e05dc030835f0a56116c6ce4095989631e4058808b1b2207348bd809514850736197834106d635b204ac5670336022c24180b123361adc37b81cd02ee041c0a68d5080a7001402e803b0072001c05880950676124c029804d0456008402b90650d6a1acc35f9059063244646334319807601340458483002a001c00b828107ea01641b68319199e13cc256857920e215642aa811d0212041c0bb806106be14ac669845ba43619a42cc431989264462115c493067602c46178c3704561acc82c91188457116c622405389260cec01d80390162022c142827b0356014c0108c41185e30f43b487810dbe315c39984f30af20c74049839d18bd014e01d805309260cec01c80b1017e015c3598fb320b20c741cd822b063231aa115c33b092600ec01c80b100ae1acc82c831d07363ecc13d82850356014c05f90f70456340418cd007218108ae058833b0116429c52184f30af215643958c90839f0d7c095c46705fd025601d8039016234d46278c7d00420ce402b86b31f660254665804d1a22049624f8762812b022c69a8c7d189e00ec19c850b1b4a00e4058802100ae1acc82c800500ba021c1d180531b5a12b404a81911b6213cc33485770aad025604580070672142c6d284ad09e600e42418015002e02540bb81070af202ee08e8558812b022c2798059004202c413983e700ae1ad435986b70d7e416437b8061074607341af8dad0ac204ac295400580ba00ec01c80b101160a1413d80bf20e633d411580570d6a1acc8089059039e0bb409281910356049c0d8804d023a001469a8ce9189e31f466580db0da605ec02c86a70872260c04a831c800b0bb401d8039016233d402b86b30d8641648398493063a02ec6348c39197601640328095012e1fac00240bb807600e405880570d664164249831d05da1b0c35a80db017631bc6208cbf00b21a9c04a8064817711a40588493011602ec7928beb185e0c6463941cf9b1234c4393875519c9049601d81cf02b2049401c80b119ea022c02e822b00ae1acc82c86bd0db21bcc54586a31e4a159c62b46d999a2022a35ec03b02b204940268039016233d4045805d0456015c35990590d6a404400a8d3519d2313c63e8ccb1ef61b4c28583a31ae211cc6d28dad0eae36a2115c339065e36241a08820839f33d4839805d016202fc11586a3039e0ce43938c790d7a27a20e7c0b100ba33d411586a307f20fbc839803b00720f9c1fa80570d66416436c88ab039e1bcc67341cf807600e467a80570d6a404435181cf0a7e06ec3aa8da4839f41cc01d8039017e073c792817b0d7a31f2379cc6921ee33c236cccf513de280467c817b0376073a351ca631a6231bc69a8d3d091e0db4832422b80ba33d4839803b007202c404584f30af221841158a631a6a34b402b84670d6a3fac17f855906be110c867422b80ba022c2bc80b1115641cc05f822b039e27dc4c5817b1bf231a2115c1bb1151017601d80510456056413d8285035600e400380b10116074436c805d1a22335c6808c3d0d46342236cc345061d017601d803900ba34f46d28cf118ae35e4351c3411e49017667a9073007600e42a586df2146015c351819f13d21b6402e83410f291b6669a83411a59152e24c90ab10260452115c27b00760a1402881ab009e00e400380b1011608ac0ae81d10d56152c69e8d2d1a0231bc69a8c41068245ea2a5c0b10a961b646418c7d18d644ec63a46d988b61acc8518fb30ebe1b643b491891b491b666888d192226) (ReplayFast.packedGroup 6 0xb1c66b4cad823610fc0d7827f195936c6162811b048e36c4367879d0cc647f42e7853723d136c612382bb084203240438da59b4a10fa6d6c2bd0d0617b47d34da9856636563808d949b4b09fc35e4da18cfe31a26ccc23b021a06826cac1ab021a086a6c8c2b50bba421c35b4d8d9f52305c13f8c0a83db039c0f64d8988fa06223eec2b30fb936063c3874a9afb0ad48de421f812e106c10f91c5019135e60748efe9aeb11e42e24d71857e0ba26b6c147028a38b26aec679181d2d065f38b4116912f9e6ae8be70bae2f6a6aec5d50bba2f626acc2af237920562a888149aab12b42aa4d51a09634526a6c20b006208226a2c6051ed9350621082bb01912f2e5e58b7107962e0a69ec2d71f5e317a69cc79f19c92e7e2848b9e9a6b1dbc3664d31812202344ed479f88fe14b2332c79f0cc932b63348cac9a5b038c07081ac9a53049c0d7456b8ede15aa692c4270ce934867978ee50302398a68ed1c5043534660a48e189a2b081c67481069a23120c2964d0d83ae16fc2db85f09a1319148364cad834e08ea10bcfa9195a18ec15980bd1f5a3ea410b870902c206c2680c09f0132007267cccf5009a06aa10bc2b50842198c10b80c89373190c4dc4cf5836206ac256813286530a842de8328986710343548513186516762ce86a4939f273c16cc28f05b1319e1638c66985f166c6174cf18f0e193260bc42105763eb47d48c1699db0b248f54ce9840e121c1054ce7809e02b23f2c1d70fc91bbe0b186ee99cb08242418a84970f0a5c5c346678f3a199a1edc2b90dd20f6a671c2af05b1336e21480d099af10a405180d08ddf14fc3774cd385861a141744cd18b1a0da2664ccc91dd6470470f4cc99992050c0a48ede8e77107439d4ccf84fe07d40c34c338c7e10f4824842b095230ca666c12d1e1d2f465e882e898830ac46204ccb9c4e3c6c09d8ef49993380409e8e0a88a3114422b8554998f12ec7964cbd853e170429286569977129c2724c1f8b9e021c60f4cb58d22147c2c44cb1829604fc78e4cad8a6e47f2652c3890bca16dc5454c998c3e1a8260dc2bb0842306c8fe4c959c9a051c7044b41968e174c5a04c939c2e389c0a08e4c9923075c11c4c8d8b9e06ca644cea701663b42643c0b51be1320e09f8a049903170c1044c7d8996117a63cd06109ca128c33a4c75821e3c7a5dbc547176d31ce29f8bba98df075c2f6823a98d7470c901866e863f14fc18f4c698bda10f2633c5f3014608f2631c08d043d2f2e1e883c91795317e21090448bb717642ed86a5217d30f60eb80fd1f7e190c61e4c5b85520b5a3bfc42b059e1dfa62bc1d900d6081a629c2910c95313e2fe8674989704340d74c49851e234a622c51f0d1210e2620c5d523cd30f60eb8fbf058a19142f84c39853e46ac1034c3781e20622110d0490a920882615c10f185530ce7e08084985f039c1044c2b9e1e4664796451d8a3a1aa2613c41d2359308e08d823a8f3f1fd43cf4c1f8cc6306e7d580c8982f198c8b780c8982705ac166854f0361303e2a7904898173ec48fe4c0784ee081a601c64502de0a2a07ec29f01fa16fc10443db87b606825ffc4b702b92ff6282816303052fe6078815697eb05840c34bf191da043c45b4131809a04c25f6c5c304152fae1568a7b0a952b6e2798186957f110c872477f8efe01340684ab7821e3c3a559c27f04e20a145224aaf84fe09c41044a8f86ca0d324ddcb41011e26ea545c1db0b310da61b486b8950b08241058031020d2a0e2828a84881310244a14a638bd644aa377d043056e1bba409c5fb102529167e59151051527be15589ee9487021c086810a940703c40ac49ef85522aca4dcc1db0515265622384430c0d07c614f81f0931729ec82248ab9f5e0b4a41dc019015920ce0878f1a905f09a40d0482b887a024c82441f1830e07c4145482188560b3c33a48158aa6117a409c5f708bd1fd635882d68fd715448c047e5858e0a2a3eec097083603223d4c50323e903e607c815e8be3117c2f38129047516862d087528bcf179c2f8845e8f2b03c40af46d3828a1b4a3c0c63b206d0486199812081870d0c0614777892a2afa3b5c29124491cae19c872a8ed30ae48e8408188ca02023b2c29f237100b601691628c7b010c89c44f18c7a13c2331c4210cc51ade15a86b688730a8421c4761890e489a3abc40723b51d5619f90c48d7300b435c47438282429a1d1c049074500d601a915c8d270a74349432b80a20caa393c03521251bce8eb903505b51b66200842e8d8710548e446638576198a35ec11b211d1ade20c91a68d4f109416486708d471a1481d46618a9e19fc82443db9f52199433083db042a1c222a5c41b011e032223ac5370e39116e81a8662887f0b148ac443d88560b3c33844398b7a195a1fcc29f2356082218cc29f04a203c48d591b8861f0a445c342f78a521aa2140c2cd0a9e19ba115c41f0ce219b415385372362032a111c5e921a90886167842b209219c42a690d483a30b3c85e41cd88fe206a090c493004e119c090909507960f0c86383008243009c3ad87591fd64164180811d877a1d72085c22304ca0882084c03f22b5030e23390c50c2a452a04ac3d1079e0f0c5bd408989561552040c4910c1e130a034d0670229019630a84c280c30d94295405d88ea0172029c04b00a501760178094800b))) (q (q (ReplayFast.packedGroup 6 0x17226bcffd035501764f884d71242017454184d908f611dc26b86190c3a29f450f8c270e1a28544f58a23142529f654181c90c42187479b4a238a0e29f202ec61d0c4211f423b847b1506288c7ac8f691dfe140c282805c94472a0c30e86190c42135c23d89f11446072479b4a2394462d2a541ca1b0c3a1864310847b09ae134c5118b7294371874310847b13eb3d6419f8e3293e311dc269847d09ae188430c861d13e2286c4fa4a7f9c360cc470e49f5a28a27d45418b8914fe071486d8b0901d23b92541d14501ae0f341e48bcc9437187430c862108f6286c511cf5907263daa50dca1b144611dc269847d09ae188430e89f515062dcc1bc83cd17912a0e54c8509173129f68a58f9894ef38bc79781451df5288e23b86210c3a3da451184d708fa11dc53b445b882a116a53bc50503120de453b8a7994fa0f1c53c4a77879a0f2454b4a2388ee134c23e84d70c42187450d80d70a0a140c51189f5079a29da511c9f51505286e23b86210c3a3da24f8c4d908ee134c26b86210c3a451c511837913e127d614d8bd093e31874310847d08ee13648a38a1b1ed214144fa83c71ed214140c489f093eb06244fa4a1b89ae134c26c8a1a9447035c5118a1b94360f3451c4a239446140c7b44a2394260f34511514b87263df24fcc50713f1451e26c861908ee18748a288bca1b70a6486d82e8a28b0a7432b4d9183aa36428a1c1c705b144f620a8291055e1fd621787f50e9d44ee14881c70a0a472c16c51398b7a438a28ec29d0d221472895c2cd0cdd44962528210a237144c8c05115851a0b5a887c06323613cee79d834106763ce2803c103020a001c221813298df0914637412180820482613c2a3200d1fae0b987ea8813100c204438d8572309a0efc1df071909ce142800509fa09cc0c5443b880610ea884c3cd078e2d2a883c3bf079a0f1c5b75101855e0aac1548ab4a1fb0f341e38a14a1f70a5c325448b8202122a87ac2ad0a9543a6026908c89d341cc27450e78966117a872c3cf079a2e327adce29066638aa79dcf3b066a3cfa7a9cf53066a3d6a70fce1f1c360ccc70e50e38542197222dc45b085d436e13b826d0411436620a82af207d435e343825e80df01bc03e50c581be431286ac1431a05431e1578780a0ab415469547e5817e1f9282acc0d0296355a658ccb120a943160718186a17f10041ff8ac899c70a4467150bd890614ca859c0870769429e27e800494d729ac17c8a70a10b11e423e8208844b42141125093851e235a4b1c3c712c52d561e383bf16a92f1e1e383bf178d423e20083ff1281333e14f8ccea10f0a8490d865c996332c484381411c19421e6588e2ca0e7037c83948038886200a83ec7e703721f8a83dc40307fe2582839c0e102a9261e24083089307260c4c3506f86c229da836c29105ad419e147829111b1419632081d722853c7678e911b027a05247064f1d9df23c7409d8e2ca0ab3c3c70c81431e593f161e783c7079a2dd24e4c403080227227dccfad208933a67dc825e9903113c22185c2973b037c0728b9c93ab0f3c1e389d4973b11742258c80930f261c4cd81b713250c3e18782911f891b1e20b82ad019710bc36380ca930b100c20083ff1739260e67489850372260a674c1bd0386263a5f6c20b0b1e33a45f65051877e0f3c1e38bc4a07b386405c8ea09077004441d4c0b9f5205ac1628c0aa04f0adc05e902698670b3c6194071817e01c4068503788fe14ba6e4c0e9038a3a5a058c3e71b9202c281ac0e9038a3bd2813cfad0e021c24063819d04353f367e6864c844f0a2c11381aa9a6311dc23f862c937734c44dd4be385662f8a80bc4771fb9403e24385c498d3121c2e5407180e20a2a119c2cf18d2482c0564071846601c2803c5250b76195a619c0bf0c823f2c619407180e216540f0421f8566087a417c10f105e46da800c0bd113d3ffe23f85ca9fcb3ee482e4da9811a36a27efc1431e3536361628d8c9f6f46348f68656815317cc0544c73857a31ca6ccc29d057a3662551c50515453ed60cf8f1a9f630a443264fa79c3e0cdc70e4c638326086a2c9c4af0b25307e62f85d517c71b2c38286e497430acc15d8b48973f058c149826a9547169c32446e583aa318a327c2950c9d0796162811b0576108435e8c1f0475060e3c486490dca09ac0f28182953f2a0c5d08aa30a0e2f8a541ca9f0a062a0a54fcb9f153d0bde15182f69f370a8c2da86589f1b0a8c1454c7d89aa31f25fac70901ce2fd27c3c4830a553dee28a852510253d1e07a85270311371616186831b89165e2cb838b03c134f615d8d3c9e4b046c16290628ccb0abc332438d871a166238ac1d50e293c26165845308b215546964eb588a611642aa4e8d9f52302a731c5af080e01e47ed4df9883210745d84df3851a37326f8c07912b51ea614a87a89bb3037c07081569b331a34639c24905d1074e13481d31b312ede5db8c7315c937463468dc4976f2edc5718ad58a762b525dbc53d176d36460488d909b9b0abc16b421d8baa08726e0c2a9055e2d22386c40d1b81087615a81d5017a1084331870d0f320584382821d0355372627e92009b8b094c1744dc18a4616ec32a4c4f8592313a354c40d0d521964289852322ad36f615e824705d107be2d481ee9b73129422f4c7398e62f920f6c59b03d936d633b8c6899af) (ReplayFast.packedGroup 6 0x6b468d85670d560d1480a818b0e4e07fc128824d1a3e0ddc3078b5e897f018460284bf004230fa25fc061026e11440368d03180a0cec0208eff02a6190c31f872b00ae1be469190a31a2e12a43af83651a361dc440190291a3e280c3b1436b87263092032cf97182101860368065181201843ac8fb30e862fda030c45100ca01b4030860d06a6185461243538c8618fc299406180ca0d4c608848900da125409b86450c7e0dac85884c5183a1584030436b80ca0d4c6088c0900da125409b832f0d6a12fc231836a8d6b15a41b5c36b18390d4e032806d092a0d4c612813709e31854826435380da125422881370c8618fc0ff9147201d01962288c8500da0d4c7d9875900ca0cec09b845109e21ad436f90a3007e27d45e48777010231723bbc06d06a63ecc3ac813700ca0cec24a84c10ac24254306803f08a21ad43c286df214627d43bb8c61095231623bbc6450c8215547af8dca8d6b321435a44f180da01941a98fb30eb2114409b8c7f09e21ad63b88d4289e3114403683530dbe428c7d9875900ca0cec63f803f026e27d43b88c5c80cb0d4c7d987590db63fac0368451026e01946428bc909e2167c013834107960c022cfc6151afd13c61a18a82896b119c1a090ca80cb019463f84b480cb31fc24a80651f2e13c41a28d3280cb1aac1b58d97065e0192278cf97065e0d143bb8d8e86a701b41a18352896b118c2328dbb0d56365a1a9c451190a04dc228806d096a456c1a9875f2146459409b845100da12d48ad874318ed0d4e5e48137007e42ac24a911f042604240c887770982130c2b0860d09e202042cf802705d604240e08193026e00fc8558495223e037451186b521463fac09583532195167e32186411b063f446bd44f18c82156c6e343538c7e19042d485a50b3e1c2c1a984f10f2e31045b1824d1649456e24a803f1a5e119c6428d4300ca442e013910a990b190c31f8c7b83fe31a225ac06d08a204dc32283f70c860a241f683e50c7e037c1778489096a31ec64285931a8e02046a181ff201e18946a54c8598f634cc3b88d4318ff1224321863f03fe172a63dc75f214631c48cd8c428ec71834807453383fe403a25ac137007e42ac03687431dfe32142558c7b1dfe04dc0368743007e42ac25a8759190a12a482c90d3191512d609b803f21563bfc24482ef00da11440a9864507ee190c14483ed07ca18fc06f8777096a12a42c98db71b260d9429987711406371c30d900e896b1ddc01f90ab1dfe12d42558762896b3bfc25a86ab1b6d1dde2b487768ec73bfc08481910c8212d42ad85610afe15e43bb8dc280db11440a98d371832344c8ad806d1dfe12348b086df0ec631fa8b0c03f22c101b68b1915b08a2054c60c8d13007e34dc09b8645050e09f43208d73004e06ac63f855f091a01b28b7c7350d76288a8b1d15b08a2054c60c813722c545960138a22a2c7344c01f8d371b4e42ac36f9161a14627d4628515b88a2054c60c915b067e35ca8aec645050e09f432084ab0356157a8adc32f1f2d456619f8c18a2af187c6d95151850e09d4355818aa29702e46574f5f8c86190430086030736084c7af4067807e0db403345d38ba6376a840c63f0c822f327afd0810ecd36e630e8d86990318746164bff8b0e30b241fc6450c860bc46dc44d18c8a0fdc14483ed07ca360c6b782f10b2511462288d4f1dfe13446a98837894a0572418c63f0c1a183c6408d6289a311446a78eff181a04dc1898bff1aae128c2508d2b1ace3d7c36f873321a511460ae8c0d2296354c19a8d07026e0a1c13e864101be11f469584510996134425081ad1abe066402984df958a14ec56044519a56341c09b8645050e190c13e864108be11440d68d5f0332014c41f88310a76137c41b445188a215ec6b544518c8211428a5c6450c86037c1788bff1aae11f46dc40898c8a190404451478c1a413283bcfeb0ea93eee7dd8c11067235ba7ddc331067e30527afcd071abe3d7c8554f99866e354a7b4c6131acd2d7e5538ae703722d7a1bbc377211216227afcd530096341a77fc6450c86037c177848908bd39a632286411a0e353c24a9113214a357c2b0808897a336dc8898d76979b10dc34c40538332014a5e4c46708ca35fa5ccc17d20ad2e26008835c96971a5c1278d709533140c21d4a9788ce0ccc84a45b3872611c42d94a83892a130a53ec4a10af6139a50dc619212101a624a806894270ab414681d505a6409c388466788420ae482185470d9e199a4f8c53d0f011bbe03186ee8e530a5c282843a8deb105c20180ca8dbb0a8420591e28da70a7c7dd8c030ab11b0636987291c8d18f631e86f50d821b72394c33f1ee91b4e19883391c790d1e1a386210c3a0cbc71983391ebe441450943478c421874719861d0c420d1c509406780b2067c03343478e52188430e86d31ebe0d1c88246d38c3a188402086d313e23c7a369c6210c3218747b59003029e3cdc77f8473004a1b4c73449f18c42187450d86b31f66127c310861d13e1286e0208e691e6e27d60108a1a93e33a243b18f368e5318743108f371eb218647b58e330eaa1ca435d802713e2288c78f89f5008200f47af8ed9220a138480149f580ae04dc4fa4a23807e286e09f8056942702dc76c49f5816e400c76c4767893e41da286c36100561d9c28649f18c4218744fa405d9436)) (q (ReplayFast.packedGroup 6 0x47400fc06500c247e4016801f039d0466000806501be35dc6bd8d2f09061ad42688d0b06a61e0c01f8c1081030bc4032864507ee0a241f683e501be04641b18bd12226120c35a85931cd2372c64280811b8d0d8e23382f100ca19141fb828907da0f9406f8d3f1a76123c24184c30b26184c6a3411980ca1d6c7f581191a76310c015812b06be003c2c28d4a82331d6c7f5806500c2046462c802b0e8a0edc31e41198eb63fac2338065091e159c08c811d0906003c25f835f004e0bfa08ec061183a1d14061836282331d647d9811905e20a1c321827501be12cc8ef818a82330a1c13a81190b0a062a08ccd2703320424616402d8c8a18fc85e400f8c8a18fc7c3400180c200042388493001e06a4016860d023204848938bfa8233003c03081a9194e02e4608400f88e2124c000800f062601945e4836b0b3e130c3ac905902320474608436b88e20004090836b0002003c189811980ca018408c44718002003c189806500c235cc2388dab07260462238c00f1ae60004189806500c206a4657839502330d3450a4001801e01840008c190df2046400780011ae63064189834d00ca36ac1c9875516ea1c7c82c90d31b5e455c6ab4119801e00046b98313069a019431f860d005a36ac90283930c222bfc6ab8daf03fa046465740018626190c1f6864107e6000430686150c2600b46128dd302861e2c68f402d890e1aaa000c0011822052c6974001801e190c31f905518f6003c189834d09264154233806500c2190c0008483005a11c46128c0917f60e4c0a086b910b630147f5881b0eb644bc6104471829602e464d4001801e0c4c1a6849320aa0bb40328001184a052c6a1400188d618fc1c98b7510b22ddc2388c2d1812187c2b48001185111c6233814b01861d546a584ff0e3e187c352858d1a8d11ae60e814b1a7504666b98471096a344c025849f01ba0bb431f864107321ae438f8fb320b211ac3b3907909520e6c6d38605042604642a3854517a616745ea44b58c861904258822d0c0511ae32186410c02180c1cd822d0ece344a17dca1f142a16bc506400188ce163430784bd0eb63fac3b984b506020bec2d8800118390c6e31f864105ce10dc34e402d8062462a007c47d0f0a003c1c083750efa11ac26680df0c86191423e845f0c821554020802d0ba2186418d8877072636e46c1431b892e0bb4032863f0a1614ec29c831b10e221b43d0872d0b56168230cc63f1af636dc1c9886910ee140c43e45d18ba2187430c8dd68ba3374c3118dda805b0c4c1f6864107e6173c1ce83af005a220c442853b10dd11ae007847d07020184272864106fe18fc34c84a31bb6003c23e86ab07020184272864106fe18fc34c83750efa128c3bb878520c200b4277846b07da0c4c1f983af091a17442b28d4a88d711b42358d7e8ba30bb41ce90d317ba2f7c44087330ba21c2a3bbc3f307da0c4c1d78dbb1aee20c402f46ab8c8618fc2e1402d80ca01846bd8db71b96009c23690d30e5a3fac1db802d0c7b371c0d48cb68a17018431f864110d6222443f85031aee0e541c98363996606a46dd4021804214fc2a38b8a80432db429e8b68801f018423e877704fa0a1c0d88065001e310c62c8c3103360db455d400f80c211f43bb827d050e06c43c280650c8a0fdc321827507da0f941f980df0042062c8b3800f000e117c3eb848d06c634fc80c8d7b1fde36da010c02100c211f43bb827d050e06c4032864507ee0fb41f2863f07e6160c3be86ab1a2240b41af848d02ee0d8c69f8d1b203204fc31e43638a16340c6388059033e0d8a285c50b18da04fc401c19913fd1e1623e831300c20fb41f98c1117fe1e14612880309ca128c1d78c2910630e4c308839d1789200e4018c811851200e6128c1108fa0c4c03286450c860fb41f980df0b9e0ebc1c9839d16de21cc266845e8f0b11f4321863f0b86189c606477d8c8a18fc2c1852a8eef1284729406580ca0cbc030828704ea3eec3be80348d57160c273406580ca1aac1a283431ae601848a880348df306a48a543538c1a183c6a783531afd0196355832f00c91aae19e9159068b037c23e883e80c301841a2832f1ffa1be21a2c34500c205343558d528ec715fc6cf46ab80c205343558d2a8dbf191432085610ac6155469f46ab81be018435a8487090612cc36f86ab029a053c09b86450c82355c3b185610ad2159c2aa8db68ec7009c6b18615229e0eda36fc6df00c205346a746df868a01840a680df0dbd1be61a28061029a354a36fc4891aa61ad6322864305e2439a355c061029a3032299c5550afe30b21a2c061029a0d146064501880644f225fc6450c7e14ac1af8bf3005604aa000c50100021d4a1a2c061029e0d140a68d5688a315fc6d9434580c20d1477f84b10c8a190c24482ef20e20cec0a681371a56357c6b38567106213143ac905921a50d1619d8493008201840a681371a9e442c54b90a50c1a15848408d6a80db190c32084b10c01018609b845100da01846818c05068a342c1bb81211a1d0dde17883410c8a0fdc14483ed07ca037c1bb8d230b26120c2438d171a3e15a43aa8615229d0dde1a08467004e190c31f84910c262a1c893875b192e3fac0fe83b718d2347a1a2c06108a2340c03681530c8a0a1c1fb828904ea0fb413e83e501be0bbc2448eff097e343c2c984ab1a46) (ReplayFast.packedGroup 6 0x184c19e8119224e375c65c82011ffe063205dc0bb094a36cc3c1877d017612cc252878f1bb636cc3098d2707da09f414183f319aa0ecc11f83a104322d0c05a85c30c5502ee3be8ddb000233fc1f683f3017636cc2348785150e1d647d987a119aa0ecc84d832b1a4d1e863be80bb0f0a1e3e616800119fe376c6d98469150e1d6c808802501da078c05c8a8919711e1605d8db30f070d0c61640bb8c8a190c23d80bb20091df66169105016e33522e1c3dd19710fde321863f08f2170a1f2c4a90c8619047e8860b07360c7419b83471b650d9e6a5800119fe0514616418d9b0e370c0008cff050e0fdc13a83e518ca06341b3818120dd1dde1398fbe8ee70b0c692476384fe09c41034089811222b23b0c76114660efc5184761878e0ef451b475f96aa1c8a3a2c0170906206a399c00b21391c8e5ab83bd16b11c86469850712dd1c2e1c68fab20851be61658ffa8d6b0abc8364017802e1ad236fc2cb03611afe14782d68d6b1f241e387c08d671094336422583aa08922d8c2bd0b611aae12090208d4b10543b4466f857227c2278c2c309e118f67428fb51e95186615f8fd88c1f13740ae46058cfa40ea2e8c68d087116c6120917e8b57100c87d45a185ce3cb22cfc29d1ba11676161866e8a170a1c28545939dc23b9409f8e0288df0a642374545856a1e02199ce3d0666391a29ccfcd23f90c9619286708a670ab48a1452b9ed63d8c3078f6c86670ccc726402380721b44011450d8cfa0bda285c001030d13fe15091e089e30a7433e82e889df0a3462d44bd853212f2268c2c30bda092411e826f0d0631ca262c67705ed130616880d8897f0b3c90544bd849e0ba217ac24105e912be60382e8891f0a8c28f865688e70a8c8d9445788ae3d4c71644718d22147c900446f8482454a236c29117d511ae206832888cf16f4150820a88af3d6c19d83411ea1087e0ea85d7043d11261488c5a86fb1a0c17442f3859231ba00bc46706fa005a0e7cfed0caa0a842e44017802e073c01d863f05e5073e0e78641002e11b20e7c1cf08ae112423583790a5511ae00b846b08db00ec179446b80020a1c13a80d706fe061c426885d10ae218c433878f1019119e0e787b888c7108c1d844519e823ba40c08e64876f0afc831437788de2e62011c17d00450dae1648cac86c70ce41a1833f1edd0d4e21383fa868b0cc419b8e3685eb0a6466941cf8792073c1e6887485e30cf471f41cf839e0bc417a82f3086e0cc46ce42f5839e0bc421b83311b3d0bce17982f5086a10cc1fd430183ae0a7c8ea42ef85363712175c299169508a60e0901e839f10dc21a82ef1b0a361c2198fc08283189c2e2412b845244b206ec4f309ea06c2061c443089a14ba044c079116901a62be906080cb41cc3f740619e76387a028c2970a0a100c326403588e605ec3d6916c805b3fb420580d8805700bc180400180c2000401a9195050e09d43914003800634aa00fcd93073a372a007cd33073a351a001c1411a0d0006000800f000630641a28c148007003c001800100ca018400f8d6f1b160bac236847d00a23e4c6428cab1b2e1ae438f802b1b3e161c31484e48057123425084a3094e364c6cd8d0f09de163406e86a4803f0d140078d57001e00b41a28d37003e369c6b98c85005636ac689803f215641dc36d402d868a34dc82a813f0056344a00fc00f068a191432084ab08a21552007c001001e007c6b78d7b011215fc6c3401f801e007c3228641005a30842558532805b000460a401f801e12dc0008065003e364c0168051190a365c1a683930ec62dca028c0011aa500b600180010ad234ca00fc00f0006118c030801f190a00b46e380510ac20c6c6e7405180a2346c24a80c280a343c41168dcb0922030a016c6450c8212ac2af855503221584015802d02964352016c065005a0ddc681402d807e01a200fc2f10006191432180df005a123422f84871a5615a40288feb003d014625b905500ca1d6c26286151ac500b625b90550006118c032801f1fd61d6c26090b10ad21b7c2579032803f1d54016400f801e007c695402d80c2353c6b187450352328a00fc01f00ca30240158d030286456a00fc0011a65003e007848f0006158c2318065003e30440a584c10eb23ecc0168d0b0056353a016c199021100ae03083ed07e612cc8788051233a08b41d98ff8803f000c23180650a1a007c5f9806508c6143427e814b22261d6c7f5806500c20a1c13a818b0ec2317435c8c3503fa45c200fc00300ca118c2868c46801f000c231800100ca35bc2868c4c800700040168d6f1b1e3054626802b039e362c69980650c8a19040a580032226364c2bc800f003e0d7c687812b0e42288a00fc5791aa9000e626802b00ca1d6c3af8feb0d7e428c00f805702ee000a0e7cd33090601943be8583182a073c68783752059073e3228641027e00fc51186b31f6642ac6548d92805b0194322864301be0bc41a2802d1ae6368c2418c510d6a117c69b802b1a2612342558da70332306409f803f22f2288a016c2f10c8a190c32080df005a12ac22f8555090615fc6e1411d9ffa457208cc3b71fc213c2016c0df005a046435a848308d504660408d0302863022040c14102963012016c119010200b469d83631fc2007a016c6450c7e04746db8d1106f600b208ec065091e159c889875b1fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x484606415b8c860fb432083f30c1a1e2c7b440ed9ffa000a032c78720a50126007801f00063ff47cc4003803e003c00183431819000e00f84b7001e00040ad8003116101163588c5a80730004670401f807218fc3218023001e0d5418b86450092011400f847b1a56019431f8d6307220bea032c31b1819007e3218645008a0004143827504fa29f400f80e108a634b427385810d2e061c695806501b7036c18d8c0080cb41f4032401f802e190c322804514fa187431f883f08be063408b8d2b031a0a1c13e84a7035a13241f983ed075e190c32280450c8203b4084831b13f627a44fb89f30a7a007a18dc001028a3382022c01720e60112024c63f0046003c320831b009213545e643919a9e0cfc606431b802e0004322864306350d5600082750506082431183f686370c6c22f84a706aa055427543558996012218dc45309d10c5e3118d7485db00046708d6303d2328a08bc47700d90426000811719ba310c0c08d3a81b704e4683406d8b0214b2022c4cf21fd00e66ab800f804601b40078c191a6e00e40848daf1ffa362c0008ceb028a00943954039807218946d580450afe0c6a022c00119d6344c01f81451b4e42ac36d901123223142007c0db0686008c022800f000201b40ac80810c7e190450f83e51441036e022800f00da008c06d811d050e09f40d68081000209d460281591842159c0cc8a070b0a061c18b89e881b71194007804500da008c01c80810c1a189430f839507221d647d980db1a461d0c64540db87e60fb41d7800102b20e8460a839d142d01160078023000204241d08ffd076230046148c1501b611a424882ed08ca00e43068625212a30943ad87590b1a0e7482c87790ea617842ef831d20b60ad4022854106aa1cea232c33718290ec67fe834307620434232802300020a1c13a863f0c820b9c18d8437007216141258251030e12545c78b31169e2c2c14880910e29125624a82af0b9a0b5c3888fa90d6e0efc596449595e636445934465804604241f6863f0c820fcc1d78b8116fe0b9c21b8b4d0a022dea1d8c641001e008c1d08ffd07620d0c510863f143e0f9617384371432140450743b1874200041438275182a0c6c2c28187062e0cdc4f543a18002051c0a58c00801f01b4011800f1a06302408483b1074205246a38343150e1d6482c90d31ffa34ca084c61f0969003e1d880db07420004320810d092a04f4604815900721834312861f1a86351c2c683430fe62884261875b0eb21d4c7d9800f0212150c69f403985ce10dc844400fa0b2191408e857f1a6600e43b384a9001d0ec60008cdc874300042348cdc85ab417c16a4395800211a42328cf687232a0c26184911a450d9e0a381391a250cae3e987d9036e1f5218bc001180205f460e411780020c5c08b8cee862f05f40bd8c54831b000414382750309045e0bf8c3a80db01b401140ed800230146008c21183a06642b2817d149902ee0008d0319ba04ec604406d8b0e0c6a029c05300da2b7c29d8ae080db151c29f8bde80a72ed4569853d1765008601084df157501262c384ea80470d9c011402b8272352a011c0230176367c19c8c2c8047045c6d980bb1b3e35ac3208049073606340118d2702a201b451085d31439008e00b8d6b0176367c08b8db30092063432286430c82014c6e784a10056352c011845f01da21920c6c621073a376a076c39b0c86190430085d310bd008e250800119fe191423d847709aa361c0118dc28057005c08b8db300a6373c2508049073602ec6cf8d6b000233fc32286430c7e19043f88a1f1442428422f8dd708c211ec6c3802b0db6430410985dd0c16376a029c0530a6e0434143827d1a9606b44014053802e14dc08681171b6602ec6cf8645050e190c13e86411a9606b40cc8053105a2b1429d8c7d1581012608b8db30176367c6b5831701da373c24b80490e6a1b840c68d27009642ac6a5418d87da0fcc81583b080931d9c18e8d27009240ac66a40ed802e0c5c08b8db30176367c6b5800119fe191432183ed0c7e0fcc250818d0fe2287c850845f1bae118423d8d8700561cb43b38d2720560ee402e84b4805700bc7f59011005616bc076418d8002063467f4317822e36cc05d8d9f1ad6000467f8a17031b05446938c2d1a961d9c012916e822f02ec6cf82ed1ad6000467f80db07da19041f98469066e045c6e7818d1bb60ebc1ce861317022df41958a17062e092c29d85410bb62caa0c6c00119fe063408b8dcf0176367c6b58391096a349c05d8d9f022e373c19b800119fe11a41d04391866e124c0008cff08d21834261875920b243dc64741178176367c19b84931ad6000467f864307da19041f981171a4e12b41c8878b045a186c3058c2d1bae0e6c0a4875d215a1dc21c8c0170c86191405d8d9f022e349c8388337096e35ac1f6863f07e6376c1d7839d0c262dfc5be862b0b7e166c2428b0116de361c1c883951fb607541b38b2b0496285a08bc337000233fc234813d0096045c6ed8a87215a126a08bc04b000233fc09e8337092611a42548f5f0c1a2a0c08b8759042641641f243a18cbe352a195c00119fe06360a38d4a81770d9c3be8ddb07da09f414183f30176361c0c68cd507660e841958d27047e0864595833f1859063605d877d1bb606348c28db2831b000467f8d87005e35ac321863f0922) (q (ReplayFast.packedGroup 6 0x3b3a0a0cf351d920864787413d80da037c015826d01ca04f209dc06d00560af413680e501be201c09d87ed049a04f6103800d003601f209dc2bd057e209c0db80e101be0b8466541099dfa3ccc0be8f6481b7151c03191f2817714dc31e819b03323a02036c02b057e0af416182c1054e1e9c3e887af0f461ec43d581d5017a18ec5cf86c918bd00ae09d806d0056035c05d844b08ba18fc2e285a51bad02ee00d800d00f6112c22e863f0b8a0b9c1768849079e2112015c13b0176094c06d810900561f8a084c13b01b601b40c980bb04a60924084802b81c2037c693802b19fd042631b863f0c82037c3f487fd0ffe1fdc3f682950806075415a8bef19fe352c0bc817d0e1233c206dc2e70177064c09d82750c7e19041748697017602046ec81410ffa1ffc3fb87f9082a1ca205dc459089618fc296800309c2042407080df0fc6036c695406d827609d407280df05c601b412782e90c460822036c13b04ea18fc036824d173901b609d82750c7e2e74171813b01c2090409e806d103a02ec07080e3036e06ac41c406d827601b4320882301c2038c1b381b7035620f2036c45d0c82114c301844b09ca038406f836700da349c09c8cfe80db18fc22c844b01c2038c06f857b00da06b427d8cf319b233ec0cc85d5104d13ee07081391a46345c2ea817d100d0d9e07080ba827b090409e87fa85c70d9c171813a86cf09346ec42e381021e9209ec7ed08ba190422986030ffe17541738dda8103038406f80811a6e337409e8d028103038406f808106ce33aa09dc0e3002a039409d829d00760a2a0abc44b08ba17220a0c0e101be055a09dc6db02820b8c839829902761f8c3a18804827741cc3d2813b01c2037c0c085928277038406f813b02fa164a09dc0e101be39846ee813b1cb50e1e704813f1dc5050639586db08960384071845d01ca037c14582e9070e1d4c3d28159049a050406f8d4919fa37540be84fa8ea7094c3d2472b81c60394172828b05ce037c07083870b5341cc3d245a58b4a221c42585a910f5169639588430b4a212236dc0050db63f2a39dcefb1e5e05ec73346db85321b6c172873b0e870b8c3a147459c3204ec787474381c2037c2c980e90f4d1cee06f80e1100a332c07080e3036e06ac412472b8b4e16bc43c46db81c2037c3d282e302a91ade07180e505364314853828a8d531a0425f46a7855a0abc3f0465b855e0b5634a875683cf1ef403c87ae83271ef41e4837f0f6902a632d87af0036003432d807b01521a9c16a87b3032635ac7e5419383aa038400a801b01be0a9c16082bf0586029c3d187ab0fa202f40468c5f0c763a4c7608ebb0d92079c13581931d910b56353801b001a196c03d80a901c2038c00a80e51ad60a2c16a87d1059e0b3405387a30f5602347608cc3021e284c3d281c11bb213743e542d5851a34f43d182a9051a075407082cb059e1eac3e8863b0f7a01e464e8e9f1ce606740cb82d48d4f07543de8e630f9e1a2c1e387c48d2b1e4435891148cbf1a0406c40a9801a005400d80bf0cb601ec05480a70cbe1a543ed808d19811a5600d8015017e02a405380e101be341466f8cc1193e08640f48d651ac2185c6b4465f8f6202a613d80bf01c2005400d80e50151196e006801b01ca037c03e82068be3212c28288468bcf1c441ea90a88bbf1a7c7f644fb903a20142d3881e87d7105c210841f177502a611c80a904750f8e28783e30ce60f7c1f58fed04e213ea1f1c26d04f23fb41f184fa8bbb0bec81245db8bf2126a2e9c54f0ce9173608d90208b8709cc2e1427d836209f40d545c3853205ac15f89b9095e1c722c2c3451c6916062c085a11a323b922c0cd6d1df2052c701415782ae3c743f1454394f603222a0c173223514062f48553225513ce7d7904289d306e482e44df88be19c21d9c38b01360eca265c5f90bea008a261c291239912d629b859c895f05ac25744b382d63fec257c1ab1f921d140c2449b884e19b224acfad2085124e887904288d319641ef83e70ce23f2c1114225889a09140eb844f08860892232c2a31f36309c7f685150045117e2548fed09e600e220cc5ed0d4d0fde30390650c010fb6242865c802f005c84343e5802e3dea1eec0171a010ec600b86a88743005c6864395802e20521c8c01714890d5600b8ab28443005c110431b802e30f217dc0171025088e00b822284fb005c40d41cd802e0732112c0170be1063600b85e682b7005c9104147802e4872090c017243503b600b907e810b005c8384049802e196a01cc0170109008e00b845e803b005c00e401f853212ba007c4270bd619b2001c003003e003c000814719c1000e0018ffd001e00e4007864301da008c242863f00020a0c13a83dd040e172a011c017003e11a4007800302b603b402480e1021a12dc00086450c8609d41f6864105060fcc10480230902117c24684b109860ebc318875916fa28745c68b0720b210640918d5322322cbc1ce82b50449008e0078d5b00020a0c13a800f0412007c234800302b603b402480231aa60bb4249909500661d6482c911921163312011c001050609d40078209003e000c0ad8049096e2c1c31885cf0046142c52a40238c820124585863f1612008c0be8505160a1a5434b8b0315e6105415789cf23b903b600f800f01da00e46a78d530242051e0a38d2a8243) (ReplayFast.packedGroup 6 0x20609e802b0432005409b8179027a00ac12d862903f2020430f8255017e20847e582a101aa1a720fcc5cb046607e475a4219832603620fcc179027a005409b802b0cbe096a09ec593002904ee09e813a805705e400a813708a600ac14d81f9218a101404041f982f20b7c2d64179802a038406f8ccb002a03840bc813903cf051470b4179802a038406f838682ef04fc704413d802a070c11f413b802a20a40db823e819f0b14911407b816a02e46fa40158d8e04f417181770f4a005422c845301c6117407280d9017e08cc03d854307b60a8c2f8813b058e033c2ab8603043101ee17180d9027a003400d81e70d3605e42d4813b03f201ea0f3c0bf05c61e9400a80e301ca0f6c90a85f082f30b8c06c813d02ee1e9400a844b08ba1a6c09d829f0b8a079c2d28ea4827b05dc0bc813d1e6d05e63d280e3002a3f0c36380df030a0a8c195800d003601ec07082b502b104f63d280e3002a3f0c36380df030a0a8c195800d003601ec0bb817903ce04f475288550b5e213a15ac17701be18a431382b485c7037c07187a5002a0b8c06b854282ef1e9400a8177047d1d762f588208d8f038c06f90ed005516ae279901e84c714fc03182630d8d09ee14685aa80b309ec1f78672805301640144745855244ea2e5c45908a615622c9c0e101be164c2e587448eb7103432e4759a386480c33642358d1644fa118c23504620a2a3a9c4a11db50d1e31783470c691d0e0ff916a8d73002c00380ac87470e8c85b86b88e7b0a5c0e38ce90c99179e15691430bce44ea395c57f0d3912ce151863f058a05ac13981dd09651c6e2948fc7035206221d0c24507410d1619c83448ddf06ec37746a583761a921f1c67907c51c562ba9016876710a41d946f1853635c22e9c2cd0ba51aae15e86aa8a1711e450d428784f20a1a20cc681083109d613a850a844f0b1411346e5856220ba0e9c26503a50e8616283a08db70a4c55146b7851a1c52353c2b3183d1a9614b8bfc8637091418d465385661b921aac2491b590a1e1438354844319fc110463b884e40c42a084ca8c6f109c26586708c0b109c14e82c309bf19f426f860486e30b0c341920a84c70aac1ea83d706e21bc439e82630e35125624a87468b470a8c294818a87b70a8c2d1423f847e038c06f90ed07b5173605d8e8f032e3c9a1edc23f07b643141518543827a1eca1edc3db047e1ecc2a185cd0f5517c631f8f8c8a87147c09e43db87b608fc07083b70f650f6e11f80e301be04f4171c2a303090a9e166828a847f00ac40480150fc607240de8819100208cc0158809054e1a9c41187d501c2038c11f881d07b60b140d5423f8be2205c21080e101ca0b8c69e8543100e021c2f9823e8be30b8c5f540298052296482b45cd83821f2a2e5c0e101be164c09c81451c1916b635b802a8b570ab445587dc8abb07042ae91fe8b47147c86242a781c2038c153421981c23c6c7688f4f0c7a086441344fb8402095a1c7c38f22ed08fe162823e888314f460d432b827a2102153c2cd054d0bb62d685a308810b86340920a85ab090c2e6413d827a1f2c1c187c5079a0e043da42a585a245520fdc291102104f60c987cf01be1f1415281c103f61eac11987a3055a04f40c442a58f9e1f14201825f0e321c3c16d87ba83f71e9c0e180150f4905e631186251bb1055e16a82651cc501b620b9044802b00543e6802b0f6600ac036819301b205e43d3406da0e6005403682510f9901b6036844b08ba172a00ac06d0b3641cc015844b08ba183400a85c50486055c3d9859b20ce0ab416b87110e263eb43c487a70f621f3c82283d521f5055e3d990670f4603543d387b118b61c4c3c487cf0b561f1209dc0bf0275005615282e10c7e1834036907300560bb40ab824303f600b427e80051f96006c00a80a706560b343d187a70f621eac04681b91da10bb601582e120e6036433d82ed04860caa1edc8070faa0e5c411432b8f461ec41cb87d085db01b4306815685c300ac3d980bf0c1a01b4839802b05c204ec167842b03f6194c3388257045e0342170c23305c10b8e14787a685c31e9c3d587d10372097c3888fa9071a1eea15acea71e9a07a477a42a78a9e06b2036c06d0f9a0f2c3de42a580561eca036c02b00da1eca119c0e101c60b2c0d5406d80da064c01580d880db1e9c0368179a0e608cc0c9824b01c2037c0bc82a50f8908ce00a801b0cee08cc0e842a5851e3c2488082d70e223ea43d587cb0d4a1f42036c01b20e60034128807b017e064c01584590896037c152813b054e14b434e8f0900da3d347538ef51e9207a42f842a781c2037c0bcc4dd02b1050631d81630a7a0f6a09ec4fd0ed504ee32082cf1f95033620b80a9852e2a62036c06d100220a40e3883480db01b440481c1103101b60dc81bb10a500ae01582bd00da0334136824f015204ea066c13b00da00ac15f82bd05860b0422980150036117430180cd10461f8441e813d014e03840a0824d05c21ffa09ec1b70ffe093483940cd88ba00ac16182bd08a6180c09d806d057e0b0415380e1002a006c09e824d014e05e41958421056a1f9c3fd85d5011a3b1c0cb819901990ad607080df056a17540468ebd02723b1a15ac81d036e20e20bcc0e102f20ad42ea87df10720b86087808d1d7d0ad60708f191d9e043c04687d882f31f4c3fd85d5011a))) (q (q (ReplayFast.packedGroup 6 0x10bc3a38fa90f821fbc2008413085e1d3c35882ab0bb644544bd890b03820cac7ce891e8fdf23bc6ac88f48f8310041e787c084eb09d43da878e84eb09d43f747fb879e2b3a3f7c7b50fdd09d62008413085e335c3a786b10ffe1fec13a88df11820a3c62d42758ffe1004209842f0e8e1ce466b877f0e9e1ac416787b5100619e41f19049043214dc28c87fd04ea095c12f81971e3d200e3ff87b51005201e0e081b911a91fee3fd87b5100b0f3c47847fb8ffe1ed42098401085e1d3c3588cd70ff6200e1e78801923625dc0e08f9c8ff70b3c33c83e30ff6123c24382188ff314fc3fc47ff878e24923fec2a10b82195a3fcc5070ff113a614784e88ff714440c443b185220ec23fcc1bb0add1fde554850315551fc665285bf00390ed630f83b4827f3cdc78f813f1c6505260a48ef48fc717cc3f141b3836615623d8c01d0eda1ec2321c14b027e3c8a0a2c14b028a3c1a095c16b0252190c09547838a921fc231ec7831db117362e6863c8fe70f341e78ac284eb104c8da41f184ea0a6c0f882e88fe30b0c10c47ef879e0f1c5cd41b382de2b6a049c55b012606ca0f0d2190cad002e00580f303c11fb62fe86aa86a719041a947e988ee36223f0d0c90fc11f9e2138c4e8ec703c43b18fc28fc717f434c47df8fbe23c202dc16d00b51f863d885588fbf23cc3a588dc8fb73ff43ed43f380e20fcc1d747db906e1ede0ae87b702a91f6607a81588c370f1c4ae45e58bca186a321c6430a2e09d230dc5ef0c361f620a1cf631c66050c78f47d98eda195a3ebd185075d1f560b5829b23763f8a3e9c44322991f4623e84e68ed30f1c5b9471d955e3f0a09acff5026a0ed205dc0bb0f01021615f829b0e3a0edc3b48fd51fa634240424769857e05ac67a871d00261da2241c18b090606122cbc1dd0a2d0fce1f98597051508ae1a8806304551f3e03180ca892b125416d47cb8b7a1f2c23347cd83ae17cc162824522fe082c3e5cd4d20951f2684f904a8f8f1db421c47c5855e0aac56c47c192ee172c4bf4017881a005a3dfcfe705b51ef607281f88f77109c33b8cec88bf109c22f47b98d120bda3d0c67f097d0e2615183e1071219643d08fec8f6f11f427147b58cee12fa3d9c3c713811ec60b7818a854f19040b582a68197105c065409d814a027400d414d8312062c0a690ba8a230b3c288851b031a08642bb88208f5f06f412f41e183c2113c099432b848a0caa293c3e122d1145e293851700391eb62de8fc68f57185c30f820a8f4f18ac100863286b7016c90b835b09951e96050804901da016a199c3cd078e2de2171c2e306651e8e00c838b22ed1e8629285c88f230f3c1e38bd28f1f0f3c1e38bac8dcb1754372478b821e086a0f3c1e71dc51e160788fc303121944557478381663aaa3bec3c717851d467d6828d0ea11dee1518ff28ef3309c0674771819e44aa2f1c677209210f438685e28bd319dc613815b1f3603942f4912a8bc7178c072476d8a4a145400e47699faa07823b3c44722690fde1fb827f0da51cf634292088deb391c19b8e4c8bcf02342f3441d883a1992363c2af05522d120eec64303b90cee35682ed86760bb2356c33b0d591abe19d877a8c9f0a6c2c945af880e16bc32743f793720fda34ac29515311a1e34b84bc8ae712ec2b9465f8b6243a4355463b8d921b2c135870518c518de20f853f00c6410c35791b48c132f8c8224605855e07047d087688c070abc147838d03723e822d6c4030b5908ce11982288bbb0704155903e8bb7151c86345cb8a76431a131c1c104c5171615b80630de916b67fb874c8b5316f434690da83cb075c12181e48b4b08cc67145998d921e5c3318d410b9e021c2d845938d2e31ca2abc29103821db22a1c08722fd143e2fe85b089bf18fc1948439054216f41f083df0a32143c23480cf04ee1664336854d008d132e2f785e50039126e06190c8890b0a7433e865888cb0e2454543e38a920f8a22fc5fd0ba5068e29f82b70345114e214804901a10cee229833a88bb05bc0b6917688b31a547d84453878e1efa225c18d0432126c16684ab0ab11016282873c87cb1a1c22443dd8a9a176a1edc5d30d410ec63a681b91fc90e862a6800e872b10ac006433b86761f1a1c3c10f02150d9e00183fa86830c244c384850ca90cee1bf87b707921efa195c1d718cd0c6e14c907485f7072412f42e385c63de419a8f8485c70d0419d8f7485bf102c32e42b58c4e182212ac5831fad08fe1628247240d0036161829d081a0032119c7190e1e1054201842e844b1a0c2ce42238d021aca089c1970086044a0f4c1e919a1003600684de844300343024219801a18da0fcc00d0c75064e00685dc831b00342654179801a117a0adc00d08c9051e0068224802f003400b413d801a0f9209dc00d07b9048600683b081df00341d040e5801a0e52071c00d04410386006831a81bf003417d40cf801a088a040c00d03190126006815a808f00340a34039801a0482015c00d0091008e0068038803b0034011401b801a007200ac0472185003600d800d027a00ac0bc8015026e038c040862904ba0d9c0c980d90fca0a842a14081802a037c00d80e11991006e006813d0056033c09d400d827a00ac00a813704b605e400686890a85003600a8137001a037c0bc813d0056096c312825500360394040826d01dd) (ReplayFast.packedGroup 6 0x1a8a052c29d0a3e0e048af848f0b6a11c41ef83e1184e0a741748ff10bca05bc1d787d70956007200fc01f04ea0ae40528ad106e21fea052c2b9014a007c13a845b07fa100c28d80d307aa0ff41eb82590a7e124c4e582211391146e5d28221174d116e13a801f08b6034c44b445b856e1f3c12c42b9814a007c13a851b158e2b3485f86f308b5029600f88e504ea007c28d82b901a6029215cc3fd05722522052c275003e029428dc01f04ea034c49f870b112d116e069899c857308844c24259878e2e42052c897082e0adc065842f00c61d1c5cb8fad0d0a41142ab4021879a232200fc021003e146c13a402184ea02941b8801f0042034c20081f5914e19bc15c87810a8e2732052c01f04b209d200fc0a508b6100420b842f0e8e3eb401081f504ea0dc400f82bd049215644738417080223bc37987f315d515660eb8c1711e9029622d8401082e10bc3a38fad014a105c0fad04511bd029613a801f0042116c3c18401082e10bc3a487890fea17f43f3827503ea02942ac47f58bfa16c40fa4783885a1a6423787f488b7100420b842f0e8e3eb40108275056e410c06580c908b60dc42ad9045016e1e0c59d866f16711e0e1248e19033638c222dc401082e10bc3a38fad20861e3a010c3810041096606989d481ff09643c1402181fe09d4010851a81ff09d47e2802106e223d4010845b0802105c21780ff0e8d116e2008417085e1d1c7d486630b9e3eb46a0808704ea007c7e2802108b616c43fac41711de23cc3f9c69511b9116e22d851b81a6223a22dc3710802105c21787470e923eb43c4845b15d61d348228a4f0c9e2ad222dc4010d2e105c2178747017603fe7d68c5f11bd02ee15e824918e609bc60b402184ea3f141b88401017600843f9866f01a603fa010c401056e032c031802108b502ee1b886970176146c3f9c0d3079a271228dc3710d2e02ec15c87810a8e034c1e689be81770adc06580630176116e1e68b6c8177105415c845b085e173c3a38fad017635047fe90b284b30a6c28d8cd304b203d40c447ed809a029a3efc15f0f6740541714559858609043f6917f026312b409840a5853202943f681230ab213e401d90648ed30a5444841f588021f7a0f9c3cd0f65007e200801f03e609d43f98333082a10bc3a38fad0ed20ae43c0854703ea1a4414e80d318e61fd23ebc471196a0f841ef87d70a4d1fd644c8c5f12211fce0f9801f21ca1fcc20082b90f02151c1e683cf16d51da61e683c715791d761e6876880430ae43c083cd004103fe1e689c281db1db40c5818902de03b407f801c83eb07cc216838483e7007c13a81f30fea0e040fa8d990802105421787471f5a1d741e389a118be2ac23aec415085e1d1c7d4838d0cde1d720fac8f50802255c209842f0e8e3eb482183c713b107ce00f82750702034c1e7840105ba10bc3a38fad1f5207d40f98801134e47f45744801880219bc4f38637177d07de4a888ef0a8e25ea0fac9e3177a410c57341f383e6024c56b86f315d107ce337853f177d024e4cf853b1351007e13a83711f8a09d4213867d058619c42fa822107ce40ec2548371053a18fc1c080932192111427c91450b920a2c0fa81f703e6007a3fac0d304e9179615185e48017001c005458185ce16023c1c6850f051de633b87788b53093c2d447ef88261ca218dc2bd06351f1614784c684ab11dc12a44df8cee137a1d0c67f07410b5616282d4828f0b140a344698cee11a208cc33d02311976151851f0cb91f0615489188a3319e41f185188f5f0f1c4a5475d878e2eaa28cc2a10d6a00e41f086570a32011c0c68a8a8d6b0a8401c86588bb7140c7d845a5851a19922abd047166514460b6816f06b90c663348cbd031909d613a914885b30f1c1e7895e84eb0b6413a83c7159109d616c82750ffe0c64209893e86332614155842f0e9e1ac4836894685b31ffc13a82d9063214444738401082610bc3a4878911e61d3446045118a2225544ab88cd03721692288c2ab20ce100420985db207e06e446d431985b20c644738401082610bc3a786b111e61ad447a431988020aac288895512ae169420a83cf037a10bc4a988b30e921d3c3c486b11f62314c88a84fd0b360c6447e45118556100420985db085e1d243a787890d621ebc88a8981117e242c7d88c53079e13f42cd831912fd0b6616c855711ce1004209842f0e9e1ac466b85108aaf419c20082ab0f820f3c4a987a10eba14dc2ab8955227625422abca930aae2a423e0c2ab0802104c3fa42d985b2239c3c787a10eba14dc4aa855712a10b662008413085e1d3c3588cd705b214443d087c112f2112448c47c1838208a47ce891c85b31004209842f19ae1d3c35882d90a2323cc22488de85b31004209842f19ae1d3c35882ab222a0f3c28887af10020b6445d45119212112457842d98a2230da13ac2750ffe0b64472893f1292151c84790c685b309d43ff87c108020b644738413085e1d3c35888c111ea0a3c6e642d988020b644668957051e06e486c42d98556100420985db085e1d3c35888db03720b623e0c40104ea1ffc3e087c511ce1fbc4ab8415085e1d3c358911511fa31143c747ef92a219bc4ab47c1880209d43ff8413085e1d3c35887c10fde201462288f51be623723f7c401082610bc3a786b10556176c88a8791188a242a3e0c4010826)) (q (ReplayFast.packedGroup 6 0x33444f842b038e141c14780f5122e1c4438b87010ede253c3fc856f11da14dc81881d10b9e290c0d740cd92de234c4b881c70a0e097c38b876f129e1fe42b780cd11da14dc90988b68bf71c844ba45198ea2152a279c28d07c713cc36c427d84fe076c13e438d871a2cda1eec9710327256c1dd8964815f19e41ee8518808f0f8c33c8193015e17ec02347478dde2e4a39ecab90c6e2d4a390c72111a61e344a745e98cee17a237fc2a31f910f5647688d307aa253a2f4c2cd0bd20f7c37f86710aa21de239cc1c111d91b960e481c114091b6640882d70556268a35ac53d0d691afe33f8cec8d6b1e6c37687990e0a1b921eac41f07a91a8e13481a48d2b19bc108458586c61612337c4ab0cdb3ff40d7461988fa083a307c681241917de2f5822282eb10f40ba8606896b09a42e784b50349064e33c83e30d6a110c0c940478bee037c02387fc8bf319f423741938a9a064a2cac5ed10420bcc25681d7017e0b2432086d28ae705c400d4545851a0b4a239c3e308e6123c613877907be15ca0bad0490a92303c21e82cf017e19042c78595091e0a2c2a281748bcb0a6c66945dd83aa117a2acc3e308e2147c24780af0ab2037a2edc9a5038e263a2e8c3bf11a116b6215854f0ba607440d79213200515ce2da866d0a9a00722acc4870311155e20985dc8a8b20ec0e844758d0612f2234c90100f2256222fc2b10f1510e614f86410cee16f421c8c270a2a11a2217c641053e1f940b680fb0276074207ec1d7058e02fc2f8816d053e300c07e4417877e002c207c3c712b11006125811b0c1d0fce2e885bd19c90ea6094861886df062c0c4827f02da03cc09d823c81fb09142de80fd1a9a020409d917e869f175c1c34313877e25b2144c3bf12d1098607082890eed0866823845f0d4102a6156898a8017002c05440f585ae03d412f41738d1a13fa054c3c71281008686b82da803f141c5b0400b82e609840108401003e335c1d4800b0f6a02a483382190552316c38987190f121c3c21784130ab211d43b58a928433086448884130b5a247210cca6914c2299c2098a9881530744050808719ae0b2c0b58cf503563f0c08680a90d6e086422489088433100438987190f121c3c2178413162a176c58940a98802244420986d90e921e2420b400b8752008466b81730016155c1e780a881eb071c3e040a992a6104c36c874f0d6225dc054891a80170084130801f03a2028404d80d319ae05cc32082cb017e10b40b591d919ea06ac29b85511f86095c07a86a1054617c40c2800b0f4a0d3c3c78cd7085202fc20986d90e8e1ce41b7831307e503d610c87e901ea057a1d4c02106a7034c3ff417384c2008400f842d0852174c2a78d5d059602fc36f81d1243e05cc1d4835d081e0d4a0f7c29303aa01e40f743e581ee057a130c01f004215142b983e512c60b2c66d808719ae100420a82af218e10bc29b87470e9e1c0435882611232450c4624261989609821f2c2cb080205ac7fd81ab0a6e03b486383e481db12b466d809b014203b21f2ccd702d60b2c66d80a119ea3f0c0d5810d010e0f922b9c02101a624b4010854501a6335c2008415085e1d1c7d4890d125235f449140ed85463f5407645598e9a25522a2c559003e008466b80d30596336c04380a10a8a258c0438401082a0abc863842f0a6e1d1c3a781af0e021ac408682610d7e2312130c2af043609846e645598042034c1c091088a8b0b2c200816b0ef63fec0d58cf50a6e04347e18545218e0f9648f86b712ae2c9420983e50db11516200892d0a8a24322abc3cf11ad146e1268d7088eb2a4c2818a9088b70b1483a40218042452220bc9190bb624721ebc2cd084e1bfc33885f50aa605ac151876d031502a6154914280430b64054801f00420f5c1fec3c711350f5e1b88963082e0afc23a827f07ae366436c841708020ff437987ae87af105c36c87471f5a116c822891c80430b64054801f00421a5c17582bf114a224414e877b0b3e223403f889b11163edc03c80e91d35008616c837112c60b6434b801f05d60dc405482bf07ae146c14e8d990b3e3edc3d782bb082e100436c80cb0f021d1c29b836d1f5a06bc1c0904521e2008445788f701d23c1228dc3cd070224ea1fec7471f5a411448c40cd838a15ca05dc3cf12f902a605d80cd003e0dc405488a71142105454c87290ed2170c44640a986e2105c28d83fd1f5a41142ab82491b1a25ec05488da8aaf246405488c48a37105c1b882bf02d6170c23a897b0d2a242a23ac4171d1a0ff222dc249182d02ee066801f06e20f5c05d88a7111a10542d640bb8d2e0dc420b86d90e8e1d247d68789208a1d3446280bb11b50f5e200864f07ae229c44984750a890f5e15f816b0c9e105c1eb83fd8e8e1b621ebcfad1d1a411448f40cd803e0ff41eb83cf08b625dc45180cd11ad116e320840102d60b7421787471f5a25dc45185030d2a411400289070636246a1fec01f07ae0f86213873c87af0f3c00f83d707c225fa1f3ce8d1b010f8620a85ad11ad0f5e16e82bf0db205ac3a3897f1d1a228a1eac1bb02c60adc1a8853f23ed0ebe0cb8e14863303a48f842b98a0e46a213ac50917d107c621382c30ce217e42fa822107ce40ec18c876d02de07c212cc4ff07be0f841278ca50b7a0a743e384bd0bde09dc31687cb094a0ee207fc42701fe) (ReplayFast.packedGroup 6 0x622076c63f05461f940b682c70a3e19741ef818901f604ec06840af814a028c042869f015e096c06dc77f1e1e02c65f88916815f005c038869f014610bc0c480170d3e13f409e80a3104214dc0528085124e25bc45b897104be12ec2b58716814b005c03880f106ae16f4128871c814701c400b80d90b86005c06c80a300e2029405780b10b52096412784bd01f602ac4dd827708ce01f4009812d1d923b0473c8df7032e320a058c0710146036405280b1002e02bc48b889f12e20fac82286cb0e0a02344ba85d517e2042a058c01703e20f72057c2a3049a0ba413c8fc2814b005c06c80a300e202c434686910cfa245c05289a313c2277c4c480af13b902c61268784814b25c41cb8974814703646cc8356810b02143728ae3037a28e2042cab916b606fc5084071814601c400b80d3014a1a3415f859f1b3217a43bd88b701620212052c071002e028c05280db15de2c7c4d88397164619f41eb8b1b07762c5a06dc0db014a05d206dc0a50146005c038867d07ae25c448b889f043e2592052c0170966028e00b807101da1a346cc807f01a6028c23980a5015626ec74a8df108d22ab457789b11622036c59140ed80e203b40a68903002e03fc069817582ea25d207fc47107be0a8c348851f03c2123c07f84f105860c920c9c6b9211505d61ea891681db005c03882a3057a03b40a6851f0d22123c0f08dbd05d245cc2af8691091e32d41c090a0829b01c406980a281db005c038867d01a61564051c94312de23b444f8637129d01c6493801700e21dec481801700e205342f480a3122e37040b580d90dbe0b2c0d5810d01da0b2c146896f05ae1adc388809102ea3ea46be8bb0829b01c40518257029a1a7c48b80d9002e05ac36f82cb1faa3f440d58f6d01da2f9a0a6c0710146245c4818071059a005c0b580d903a206ac0a0c08701eb043435b40a38966005a038c92712060884051801722aa227c038897511da03d44b740718cee0a8c31f82cf085610f43bc816f00e1028e0a080a304ae005c4f7807f1be23aac33c8ca1193a23b428f828d0546445438887131f521bf40a681d517ea07aa0a6c38d16910506051896f11da095c03f81c11be23a82051c221124e028c4b788ed120603d60e0828d1f46253a051c0a301ea25d46da87bb13a60ef44ed40f5814603d45ae87bb0e4503d60a087bb01e905065728be5177618dc5d140a3924e25c447689030556050488a8975002e25bc38b876f129e3e7c25d88b70a7e07042b784fd113e0a8c1648193014617f40a6836e82830f8c0a08b5a87c7104447683f3018a0a341f1894e882303145c98b0d09e62b2a1f9cb1d0c6e2c4207ac0f50e7225ba057cc41037e1ad2023c679008e02ba0bac0870122336c5ed40af85424124057854d02e90f66337900487ab227c3538970802f005c110c95b07920882194c0ab1db10b4e1c08ffc84430e0449a4017802e25ba0f7c24103ae42142728cbb09461aaa00bc01701a60b4a0c6cf2d1d863b9200bc8d3113e03641948541057e005c34684bc802f005c0c68ba1044207bc5a38c5f0d9e1e748de8bb88653063406c829d002e150415f83290d1a167c7db807f116e240c6f88dc8865325d44b881ef872e245a0c6c0d9057a06340eb824103de0d5a110c01712e907be14e859f07e5063606c801703de240c4ba8db1053a06344ba8db100fe37c417388b7038a3a820fccdf11d5107be00b80d903de0a74110840d065219646de918d07b2156c0fc851901d23c32194c0d9002e07bc173807f07b237c42ad8ea903f314f456a41ef95ca1bbc5dd401791a6227c00b82d30cfa0b0c0f781f9084e482c8fd800d0ce214dc2fa89710442039427887fd049a13f448b894f116e107c0e284bb0ada34d4822422187aa131a0fcc2d3058619f400b8193097a25c20f7c0170bf20b4a00bc8d303f2103400b81ef06522bdc11083d9163604841e18b1e8653036444f840d001a1044110891712ca150430485d7024225c2169c017124d07e64698017113e240c0f789271286245c33e82c307aa253c20f86090b9e1674338855107be480481b848483df240c00b8927053a19f46de818d9f6e40d445b41418e7a2d42066cfd50dbd005e4b788d3189207e40a0818d189203344a1812103de005c1ee41ef8242245c4b8890318b61c4c37e81ee8283063462482d313de450c38881c712ea23b40a0891685a716e4169840d06520d5e4b883cb12b50b4e2dc840d098210ac05f863f05a619dc3da843d20921c3425480cf21920d5c32a807303a10b4e0c689ef038e312416987130dfa245c481897103df07bc4ad45b9819a250a0c6cc49098203344a1818d0b7207e22e0c3c10b8116e62f185b4831b13042dc8c4919ae06322dcc5b9098117061e18b828b7336d42dac97119ae064a289c0e91311131e4e3874715950f661ec89b088cb0a8489c85de831b25d46fc818c83f325d4263894e831b25d430288ec802f005c28985230f7a06342dc8464802f103487187eb002e17042a981f88a8323b4377894e8a3328143778a2882430b3433b870d0a32048413785b501ca150400e45b58cee16d481c4519889a154c3b843d9955a1bbc58840cd92de234c28381c7019a25d43c9894e854b1c441ec8fb8819b033426087b512ca0ef44ad40f5855a240c28c8964819b25bc46985fb054a)))) (q (q (ReplayFast.packedGroup 6 0x16dc31840f984a203e207bc1e3001605c40e8804905b20b2c67c827101ee09fc31486231a9a354207bc1e3001605c416c82150fd607441658ca514c6028404d855301ca03dc3f88307091508e626691a3094e06d2119c107041d08861df840e82e305c410a41df8c3a133c0ef801c842b0dd4883417183c6002c165842d01a61a7431f80bf05421034232852304fa0a2c16c8ca519b60a1c3e582510c5205c427e833322121d7487e83c7079a0abc0e486c316cd05c61908a8e813f0b2c66d80a101360eb407b83050699026604c809e81ef15cc67a409f8486369204cc11b087e027c121809902e2006c07b815483fb22f445c88b30fde22a20fcc2990a35012616580bf02d60a7c02486f883eb03743cf41f382d60a7c39b41e982e20d620f0c4470886182a005c3bf001505ce38882fa801705cc00581e1008e227414c83cf12d2093c34b8593015624540468ed883c303440238173001607a40f9889d03c212544a641f3913a105c28681f283d3011c068800b03b322744b388d10dde2532065cc6b1e35002e0b981d901a2032c00585c50f5d002e00583c703d1002e00581f3829a1e3c38587908197002c213800d06e20adc83d80cb00c61e3a0f8c1f10a8e14fc4f241f183e227420ecc17301a2011c0fc81d900160dcc0f941d986e2002c0a681d903e907e602389d483070a640c141f18a7a27320d2c215034907a65d7870b17a9003e652867f0bd60e8400785490fe20074269862a83c3100c4b541d988060ffc4eb41bd837a07040dc8998837b26f40dd8992831b0b0c1be4183849a334a0b9c047229105b646081c711dd05362068172808f011c1a940fd85821a1a023c04701b70f1c47f4047808e03461e388e8808f0f3c0688417029a011c06d82d1051214a461b871b01b60b3c66b825b0a5230e407d85a302da114a023c14d0306424c02382ab100e254c20980fd207d060e02382a10b7a19dc32b90491866126a023c4df008d053620b814d053e03fc167864105a202fc21681830d42412421e84a907ee10f482484a905a2335c2fa877f0a2e30dc12d891b18ea22ea0c1c18d030506561df82db12990636201861b04521c6438782db06ea252c1e2892e830716544bc891d03823e7438c870f02eb41ec16d8954829b03fc155907b0276186c1e3913b119d04f61e383bf0efa44ec54a40d1827a03fc06882d1085a053434f82f7082d05363d6841681ff0dec20b40d181fe034420b82d1085a103423288db12f613f40dc84e912ae1c5c29f8fce81a3105c068897e81ff053407f8415212618144bb40ff854216f420b875b09fa105415581750382181436180fe82eb23543018950829b053446b860312a505360688416827b04f44bf83131302100c195891f08921c6438782db12ad04f620b813b04660dec30d413b878e2582097c3c717a904b61e388ce8217100c48440ff851e233207ec3ff12bd03b6201913b14ad036e167843881a31a24063c40d09fd02c605e808d0c76031c0cb81950e0502be6988fdc814b142c848847f0b11028e8f68ec30b11025e0c68ee5096e38446584095852a18e40c1409183aa043c3ee80971a3901c6019830c8073144c4cb401780e2005c15180391f8e14a40c4809103fe08147e4850d0a3a2edc2ad8084812301c40698017007201c415185291f92143428e8bb70ab60bdc173807f03f22c4455689b10e162c8a038c039081a005c294807101220dec2324091802e00e47e3852900e20a8c7e482f701221ee4312855b176e01fc0424091802e00e403882f706f61a7a042cea9017238c2038c01701b200e417b82a30a523f247e38679031201c461b842f03fe021406d4071802e0a8c01c8fc70a523f2406c82f70cee19e40c4848700e101f62e0809517b101c690c85c90fc2163c4104039802e0a8c03880a3017e00e40b586df059601264dc84ae8073028c069807d002e028c0388039188a03f40528049122e021447688b7021e389c78d91ef191101f6052801700e2028c01c80fd009242e40968c45122e02144768833116d01ee03d8e91016e379a024c039014a005c03880a301fa311404288ed122e22dc087804900fa46541888525031101f600b8071014a00e405180fd0b7a3114042867711da22dc48b810f0092078c048807d015e3fd40979203094e04b4026806101620ed41a68b7b077a2dc2058cf331e523b247508f2b07463cd2057c60d1e1e3c5c7888e9d0c52187c1cc8f151e322f3c19e85d906d101f603e81fd00263332048c017054601c40528039014603f42de8c45010a23b445b8917021e01243068091041a18a430f80af1fea01841a68934815f3b7c78b8f111d3a3c5478c833d03d10246825807d0026076409682091e2e3c4475f861f01220ecc1c98bc08093001c07d812d1e1e18a4664403980720294051804904b602c41ee8f1f08523fd4901812d009a0ee40038e3300de18f2024c5b5014500e600b8071015e147c01c80d101f601c400b8ccf0546457c1ee80a3017e005c2f8816d0092336c1ee40d18312005a01cc017014a01c4057803904b6147c15180d1041609fc0c540d180e2005c05280af0072096c28f83f901f60a8c825915f002e19741ef80d1014500e605180bf00e2005c151863f03ae0b1c3f28c0302da03b401c80ff01f61d0c09d917f096208e207fc0170a3e) (q (ReplayFast.packedGroup 6 0x34085800b212e008409680ed05b61fbc3a7804514a103b608080ec825b047c09080510216002c010812d19ae0652010c05114be008458a412d821604f448482ad2276230a005c00b00a20484085811f12120a4447e82db0e9e1ac417d8c5b115a3c9447b41218016105c090805103dd047e028800d11f1002e028804701a2047c005813f136605d44db8403025a08a20bac05101a2047c0058047027e26cc0e0841705560f3c4da84c5132226b41478413207e0ffc4d7413f8016014409f83c7163104fe09f811e81db03b458a413f80160144068826311f9047e02880d1008e003409f841700162be44d5817515fa100c08f4175898a07b209fc051001a002c1e78afa80a3105c1bd83c712ba07841e3840300a205d40e8808705b2105c09082cf03e20a340ec894b02d6104c16d843b03561d3c27e810d0d623f2435b82fb04de244c09f88b483c305d416c8417024204ea0bac1f1051a05d420183c711d225742ab894a82eb07d40f8841703c205d20fac05105b21ed411041f1801a1ffa0ecd07b03b20f1c4ae8405119d07664bc89550042236205dc1c10b5501468a4800d83b2105c006806d00a202ec0f7c3cf120d0146028816b00da0b0c17787d5000e33d205dc00d03b205ac14d818b09fa02ec20182950c9a1efc3c740bb882e003428680ba80a30b0c0f78553075100360288417001a109c0ec812120a106561df804914b61fbc587405183e20dc40fa813b08060f1c0ca87490f12014446741f581fe186a0f8c0d301fe02ec0f883cf05ba0f3c39488d6827b04f44c841ef82d60a6c7f182730b2d07660f781d9072a105a0ecc41703de19f4006842705ee03fc1df81d883df0efc0f781f506e223ac0698371113a17144a641f581a607bc3c78403079e23c424a88a283e30f3c4bb41ef877e25ac1b880ba83b3076447541d38a6e074a0f6caf50dde294a048c2b7012107a603c892483c30a343a4874f0dfa1ac488a825f04ca0aac07c88f30a5206240f68fc683bf14a437f41db864e06d6275809882e31ecc0c4409383e2024c4d2416d858a47a20a6c29903dd052620f8492827f092c09f41479f8a2f2a005c1e30015030606087a2812707c4049401f8a12007a0a2c29301d247920a1c505175104fe16685ed184504f64d989ad0fde26da097c63714dd04b638c870f05b626b208fc0d1092a2bd2063c0c7119d045e0de85da8107020c06091228043071c010410185522bb207cc80702d90386061906a81bb3fa4815834c819f19fc90440cd8fee2a32063c7c5129502b621583db087901b6166829f00da09cc153406d853e05ac0c5848304f9012621681e30016012403685c301b101b6066806d03c6002c17582d880db012421680d90c36078c00582d900da0afc23a406d80da1744036831300da031c06781e300160afc05685990f1201445e340ad877e2f1c02882970f0e085c1e38b3c80db04b416c8ca5018e078c00580cf01ba02b409780510f0e3eb403683c7167d037616c8ca503c6002c07080ad828e17cc06e801d0c8a02b2070c0cf20f61bcc07080510f0e3eb41e3806d166903861e38bae81bb0a642df87cc818f012444680cf0092031c45240cf882e0b640a680cd80924522063c7ef113102b60eb82bf05321aac094812700760e4204fc1d708b6000410440998b0a0d8c1a282f08093105c1bd80ad00920b6425f82148093078c005804901320b6405681e3001601240a38245013e0dd427385bf068d027e16c80ad018e078c00580bf0092038416581fd028e075c1228d6b068e41a42df8391040603da026cd0901dd012602682d9009203340f1800b04a20dd48d186df035e09fc13884a7205a04cc85c820e809303340f1800b05b201340248251015a18ac04f81e122821b7c0d7827f04e2433400390b90465027e3158251049e0b2c6528cdb01ba17bc67c9003050e040404f80ce81ef03dc0a28c9481ef3d140a48e2681cb324c3218fdf1e8903360f1800b05b20134127804904a202b4063820103fe088483d80dd006e0c1487e910906661d7483381c921b101360f1800b015a013416c80c720f6039426780f901ee18bc3058117029e2abc06641179faa06ba07bc2d909c2136426781e3001602b40fc85b701ed03e616c84d9099e13840f1800b015a031c83d81f9194a03de14386df0a6e4424863833281cb01340f1800b015a0b641f280dd0c6a16dc0ae811f0c1618ca06ec2cb03d2114a026c1e30016012416c80ad03c6002c165804d01ee336c08b80dd01f209fc13880e4822f0b64056804d0c6903de31a81170d72412c07b4117859602840f4845319ea09fc1388d4c809b078c00582d9015a034c063907b059610b40268cdb0ebe2f1c1df86c70279013608b804d05b202b4063813f03f901360269022822f0b642db81e3001602b4165842d022e336c3b086330c1612c40a1411785b202b408b90030c65045e16c80ad018e050c0fe40f9836a08e40998007217203de8b3820c81cb421454240dda28218ba056c2d9015a0cac10a40ad815a078c005817103a20b64235804901a60b2c0fa80dd0a5a344408b844301f233e45578dbf06ea033e884875d21fa072466440ad83c6002c0b887eb03a20b6407b8251019e187431184cf09b2077c00e81db194a2a2c35c80ad00de484410540cf84a203e4067882101ca) (ReplayFast.packedGroup 6 0x241201dc2e50075027604e80ef13f2289a077c5050a0627b204ec94513ee142451f4081858a46fa01dc0d7002e027c0008081013a00ec077811b03b2041c093857f05b5049e7978f61029638ba083c1d9007607b42bd8ec305b63bec07481e481df0b140d5809f834e42ba04ec08101ae000416281ab087e04a404e810506f60dd422281470d06155204ec43f01ae15fc1ba81d90b0213ac34191a281030b140b5827303ba12ba01dc5770a6100062e18299048211bc06b800101021aac16a803b034e027c0d48f67009b16040ec403b81021aac09380d30002197c2d880d7002e11bc12082c5243e1dcc101809d0d3200c401d804c810311bc2e18081046e05340f2409f8236049c0eb82091016027a040c00101ae005c069846f0482075c14c85c3058a324407781750cd2082c88e908d0e66082402781ab09f2041c34c861d010212240ca41078cd21a5c2bd860102ba111c083420b8cd2005c2f9857f0d3105d6069800101ae005c2378d2904061f8c84640ef895217fc694908c80030a6423781d700021eac12080d7002e05d2000c2990482075c105800101ae005c069846f0b860b1435585b105aa049c68a803b0e66342418d80ef034e1dcc34c820381ae080a0cac34d0329053606b829f029a080e34b82fa82eb075c5f6414d81ae034c13180d7029a1a0c0fa85990f1204ec2828312829b09040eb86bd01ae005c2e182c5029a1a64287817504fa099410181c5198d05d600b8299011e0f0c0968175038a141465f8ecb1a1234e214fc0d70689090e0d780a31e1a39fc1b682d31e0905061658cdb028206ba110c499224107a60f488f883cf24ec49089310cb624f20d0c6f506720d0c7c241698612261c1f641578a1207ba09ec1e71e3502fe1a380bf027e0d140b482ab0a0a034c05f8157027a0c44261416983ca055e06981f902ae07b414f8345017e04fc0e0901f0e221ba415581f10522034c00b856102b63e8c29f81f504421f84246844d095a128425484ab10561a84179860d054e090c128862503b2043c78a8f171e323c4c0d084b90b1a05a41ce86ae84872adc5fc81d8844310ac16783251e61055e0ab834481eb090c18040bf81ea079405f8347068a1be429b829102b610740fa40f5868e02fc0fa87c502b502fe1a980bf068e074404382cb054e07940b58221035603d40f64353868e0d1405f82a706221d1205fc345068e02fc0f28311080902fe1a283470c8202fc7df81ed02af055c0f0434781a607e21a2c01705810cce27e81888127024c1998a010a7a28ba199c0630a76282a06fc0df04750bce35082f30d390cae5038a2b0a8e2902192c675193219ca163ca25131a28b451e863714110a2e142845c844708448d784ab044501e6482807912b904f609e821503820b1a110c1d1059e05ac7e18cf882170964085828b1b22088209ec1bb038e04f2190c2510c650c560ad853b03e90a960ad83150511091653f833f06723ce20fecfa706720d0c79f41fb81aa031a0f2c173111a03540fe417383fa05cc06b88c682e70c940fe817311b61a040f2417382e607ec46141e583ca233a0fdc1fd119e079432d88d90d160f2c46b41e58796235c19088d503f6236c210817311860a34332853b119905ce19088d5084207f436e90670c0a02a446088c5058a079412281d71152305c0b941fb8796235c19088d503fa109467681fb118a234430788c101f2097c46186dd11b202ec466425f811a097c1528a12864b235c1e588ce86430e0c0fe41fb83fa10943408ced118a0acc20d90f51f5a1c440fd88d90dba230c30485450b9e03b407c4313852e1934188c40703c109d60ef813b0dce07b2026c2bf0532075c0268208828737dc05c8e92819b033413a8507028509d613a8ba68573232c28289468507235415c894480030a0c0008206860f005c35040b381663ada182c7a105f7077c1e581e0832b02640ae8cb103290bde00d8189101e00da03ec1f50e16056a005c00b00f900e60058038802f002c00b42f1801626ea16ec00b20010b6e0058a9e85b3002c6e042c78016292a160c00b12e50aa600583d2854f002c48b42a180162ca2145c00b15390a260058964850f002c5ac427d80162f62132c00b17ad098e005889e84b3002c52e425780162bda11cc00b163d08ce0058b208443002c53242178016265a10ac00b14e508360058aa08407002c51b41fd8016234a0fcc00b124d07d6005897483e3002c3e141ef8016250a0f6c00b12050786005895a83bf002c4b841d9801622da0cac00b143105d60058a3a82b7002c4a7413f801623b209ec00b157104ee005896e825b002c5f0412180162e1208fc00b16b9042e0058aa48203002c5b240ff88ee44c2022c40b008903b61668e6e81b709b48af40d18e7605f40bf8e5c818f002c49a4051861e24c2024cc0b0e21011e0e08a46808b1a2c0ad402180162d02006c5050a0629b2005c04901b6008420b837b078e04ec14a8403001a002c4ae841512961fbc2e5843b119e249427e8fe28043003401082bf053a105c0ef851d05b21a342cf8fb7078e186c45a9035119d0086005800d082e077c1bd861b0ffe0f1c063400d81a20034069800b001a011c20a83c7124a00844a5400d801a0ff2010c5470b490036068800b0e161eba005c96301fe012400580511209002e090811f00a2))) (q (q (ReplayFast.packedGroup 6 0x5fc781400b81aa02fc09d837b01aa02fc09d800b070200aa005c0d5017e04ec00582cb19b6028419783d9004200cc197844309920c2404c403381aa02fc09d800b0596336c050832f07b2335c18280d3002e00cc09981af03b21cac2be80f68067035405f813b00160b2c66d80a1065e0f640108cd7068a102404d830501a6137402a80bd03f20b6416b87130f12192c2cd809f0afe026490f81b1202a006c13f82710066083c0f68141054d027e26e81a080ab0cbc00b8ffb0e5615e40b8402180160b2c66d80a101aa02fc09d838100560f6406a80bf0276002c66b82cb19b60284010857d0b063fec0d784a7026640ac0a780d103c9008606a8017017e04ec005830501a61a6c0d0400b81aa02fc09d838106f600ac34a800b0b5a10ac607866103a2174c2c386b9132a040a005c0d5017e04ec1bd83810d2a00ac06982cb004201541a2800b09ba027c2bf8ffb03f20294128815f202a0262052c2d90812042c0f6815708b1027e204802b0fbe0b8c1289015014a027c16c82d70e261e2432684fd0312042c3a681ee80ab008406a80bf02760e04200800a8043035405f813b06f60e0434a802b01a60b2c010810f03b2015407b857f1ff607e415281e503863872087c02b0b0e134c18486c081ef00ac171901501ed008606a80bf0276043c01040ad80aa00aa010c0d301aa005c056825b0041027e12b8287013e047a010c69b00423512056c0bf0276005c2a780ad03a2400c0d740cf813200aa063c2f9005502ee205863f010e02642198211089e113400940878612261c090405180a20d0c19f8eac80a337b419e8dea80270c9c0088013071d01261c18016805707ec44a80511276031c0968939009224f4212802b124202ec04389370d1e05cc06781b911c502ee063812d1272012449e8419121e014449d802b124207ec44a86dd11f6097c13d88e30c1e24ca043c0511276031c0158921025a24e40e381c1119217a4471404983f62254028893b018e04b449c86dd11f60aec043812b124202ec4878129126e15740e3911511c6012446440bb80a224ec063812d12721b7447d812b12420a340fd8d3d1129021e06380bb03f6225415d80511276031c09689390dba23ec2a287111f5a350403f808700f504b61e589308257035c0634051818e014405dc0d712410146095893d0176243c06380d50c8e3ef444a8421025224dc30288e300a224e415782d11262079c20388fb227609844644051825624f415780508257031c05d890f083224e406a8895055a014205dc0bb126e04a61c180c68177191c7de81fb112a02ec69e893c817704a43898789017623ec3ab8930817707ec44a80bb0bce05ca05dc1fb112a01b447180bb125d04a60fd889509de08a409488fb00da238a094c5331191049e1a88148824316ec11a410f80020e0406c8cd7001504261738ab6820f07b41538263043e077a080c0d904c60a9c0468163027e09a41338161057e005c6ca810105821bec0ef85a7028904060b1813f057e0a9c046816502ce09a4133816103e203a414980170582365437d814503d6040438386cf0a96317c144837103e9041620f815a820301d403b81d5011a194c10d849d02220cea077c2a7021e04fa05ec291052e0852052c1ed051a07e2051c2b3017a1c240b08da8813f3644150403b82be474c0aa400181ae027c0698263000207d41a2803b0b9e198c3cb80818f120402026c1c503c900060828345007600042f6804d01021bc4077804d01021bc401d85ed020a0d1400b80010a9e029405181d903ca07b40ef80e9226d0206026803b045a0edc0828001045a02040ec40ef83b209d40f2404d807619ac33486850bda04141a28001057e0b9417380ef23b20b9c00b81d9009a47b409382db06ea051a077c0170a1631e423e84771f92076453b8107021203bc12c41098b4e04240f24107841a14140964105848e04140838120820b091c15f810505d10486123803b002e046c909815d0c3a15ec34c4107820a0dac6de410584e210fa01dc0d7002e00ec1604103861a0262057c40b002d02060728ec3027a332c09c81768077035c01d8081015e0a040fa800103da091c0ec82c50492077c08181e501d20a54069826302b60dec0f784090a1214e429b8242820705ac069837b020a098a057c03b0492077c00081ed048e0764162827501a60794131816b053609cc05781f520c60f9c0958408815f05ac14d827300761904113408185ce00ee00080d703da020406b801701a600ec0b6823f058a000416081d904c604ec05781f50c8216743f38675044a0b9414483ef04ea077c04781e50976169c0b5823103ba3b4c18b8ed6815f035c0698263002e040c160408181ae005c06980810d0a02bc160826303ea040e6c6878702031d5c0f040af81ae027e00081ec8103035c01d823f00021bc405181e503da35e40ec403b80020b1401d86f101ae0ba414e826f047a027c040823b02360764057810303ca04046bc81ec81a30344690410588120f9a080c72723da3b0c1c09133024e115c0908a790a120402081c0d701a6041c08181050e66411c7e941078a620b6c53b40af858a00ec174826f0476046c00086f106f60ba4137823b053a035c057918d1d860dd43168146815f02bc6bc81e4815f09640778a770ece02bc38a81cd0a5608e2077c2330a0a) (ReplayFast.packedGroup 6 0x9c01e8eeb069a185405e403d9c023b9405c8e97007a3bc410082b4807b00f401f8ee9004e0f0c70080b71d723b948158edf093e02c43968feb0eaa0d2c773403f9c0202dc75c80b91d2e01ac772803f1de60eb41178ce6807f009c3098100807b009c700803d007e010475c8edf1dd23b948158eeb0c2603fa013ce01004e02dc75c40279c0202e474b8ee500ce015c01340679c02040c77480fd1dce0374775839b073a3bcc2518621031e3bc43aa87250eea03ec303858b0b66078c0c9405782063ba406e8eeb20563b7c24f8e01008203f4773802b01621cb47f58755216a3bc2013ce0102063ba406e8eeb20563b7c24f804101fa3b9c013802b1cb6026c1b08eed08ee02d480d839b1cfa02c4396872f0e6a3fac36286bb0eaa019c02b8ef11dde04dc3138068816b040c77480dd1dd640ac76f849f1c02010407e8ee70056084c07d822f01623bcc39687311fd61d043aa85e11de2162c31390d08137026c0818ee901ba3bac8158edf093e380402080fd1dce009c015821301f608bc0588ef30e5a1cc47f5874121de02ea04dce0101fa3b9c015802701ba3bac80d839b016a0e4c7788627040213ec04d85348207380407e8ee700560374080c3491dd5037670080fd1dce009c08080dd0232449c7788e9721ba3b9206ece01010a12dc09b8cc901ba3b92080c4b71c0202141a6849101ff0cb477940fd9c0202e48868e96817b444477840b5816a1cfc05e40fb873a0e7c779822f1d7103e617386a081e7161c77a40df81be03cc0cd81971d8903ce73a81991cf5037e75f8ecd033e39da068c697053612f413c852101ae093c2f280fd05d607d40ad813f0a8e07bc131815b024e04fa060c29703c9015e1978056817b0cbc17e40bb865e0bfa05ac32f055102c6197831c80570cfc01540a7867a00aa052c3d1005502661e0802a812f0ce40154093866e00aa044c3350055021e198802a810b0d0c01540338d0600ca040c2c901bd01ce007821880c3003c111405b8376068a021c043044101562ba80fe80a302bc871404d8dba005a023c2b1016100ee09b8096806f0014297401b88f601c200cc02b048a40bc0fe401392ce003e00c8013001e0b8413c826d0d52183c2fb8681084e0dc42f5837906fe0e0c55f802b2262062c01b83c9003600ec0e38046803725145d5822b15b9006600982e104da17dc340840b1fda471c2dd800506f2433a007c013001e00641bf802b00fe0de4817807b230a091200cc0130c1e17dc007807f00320e0c1bc8abf003500661bf801386e207e40098263055a003c1a281ed222a02043894013817e1e8409d400f801e004c33f813b06e20132009c4bf001e0dc406c400f8bd61a0400987a7001e0dfc2fb84a105c209b413b8019210a139c31782050d52183c20c87c92172011609a8154803317ac34080130f4e0dfc2fb84a1001e183c128910280270de42f583710d02183c00782e104ee09b413c86a90bee1b7400c804500a218ac31985bf002644c47d2898301f200ec494405186fe128427385bf0c3101162f5868104a20c841bf902f005602848c286c0807723840dd812f14d900de0de811713350066170827904da09dc007860f0bee1b7420c8681084e006410782070b7e189c12891310eb23e94664809d1d4602e4710401b80560c2403084ab200a013c03d4019801e17dc2f5903d00271a0412881ff0c560dfc25087d080130f240154005802e10cc0578017054627f400b8437015e005c1bf82a306f205a4009800900561a3c31f8fed09fa145429280d5000a0064050807f040a42e436e803b03b50066039835d00224072009c009002e0dfc0158379015e0a8c0b484371fda14542928013008a132c31984a50d81004e05782a3002e10dc7f685250a2a09cc32c837f06f205a4211800900561a3c31f8013002242e41ae83fb209e0e243d88763064606d2009c01706f202bc211863f054610dc7f6851501821494139865901aa0dfc0b4800900561a3c00983fb0712015407d81f3007613ac04c8ffd1e3a0f4416340138a22061480580130fb63ff48069133089640143378cb1010a0cac0498e88802700ac87082550131002600b80af054627f40098009002e0de405782a30c7e14942438fed030e10c41454009802e10cc057801706fe0a8c1bc8169002600ac31f828b04e60fec00d8fed0a2a03541ae81850012004400c81ff0e86054c04c8327200a48641ad824b014d006e15186510315004e00b80af0546004c21b8fec8027004c1f8801707d202bc02d83790b221db428a83f501360dfc015868f0c7e1b74043862700fe02ec04c805101820e9c191807b05ee006c07980888027005c05786510b221db429285150c7e0de41f4859107ea0dfc015880f0b9208040ff80370026015419186c0802700ac00986c08143050c05a80b71bd1027e6f780b51bf9026e06b8016811301e40f481c9011101561f8838b00b6006a026c0bf01b100ce0008032807307b41b88137017e0154000850105e202ac04d8133000e1f5409b80bf200e00e402680e902e501360268eb8807304dc01c8217038a3ae204dc0bf00aa00041db8263052a0b7431c82a7056607540f281c50a0a040418c405586e204dc16180bf00660bc40558c6b027e06fc0778ebe8067171c1aa813109a1008622880211cbe05f4736402182f6)) (q (ReplayFast.packedGroup 6 0x1fa428381e480db00ac0438e4080d7135426d835f070901a633d913e80cb1acc0768abe80c7135426d80c712b9000606b8000807300e45ca85071525016e7b980971c7501260248093010a3902024ce49012e3e02023ce551f1202247be403b807638e40538e48807700ac0428f76807314142818a80806702d47bb401f8506079428382b8801b24ac0068a750a0a007c4a2400f8072056c005813f001e07d42a3800103f2005c16082910839003e05f813b0016003c0f280331b4219fc071877f09a61f6407281d88067077c00081f9001604fc155801705820c3c0f0400f800207e400781f50072002c09f860302b5003e00b82c1001e0a9c00081f9006604fc039800b051211b413140338066098c00081f90372005c16085ab02b500ce00b82c1001e0a9c00081f9017e10ac09d86bf03be00cc274403980020362007c345000207e4147800f04c6041405440338e261e2401d400f800207e4005813f076201a40f7400180020a9c00b82c10066079401c813f0016098c00781df011a011c3c3803a808f0acc7d68105019100ee5c381e0801f00e409f800b04c60004153800f03da023415f82eb097a04ec34181f5062a306a007c03b001e056a01dc001054e07540f18039027e002c13182bf002e0b0401980c103ca18e40ef8107051208740fa83e10276028c3c386da801f00e409f800b04c6107c00082a703aa00e409f800b04c60acc16e82bf002e0b0401980c103ca18e40f8808d0c12411405186c90d961b3c37d826b0e0a1e740b0816702ca086c086849d035a00ec29b81d923fa094c0fa8683001e0ca201dc1d501d2051408881eb05da01dc03a86ac80730004153803903da075401981e50562005c160863901a60b741318b9f0d92025201cc00101a6098c01c81df007612f434b8683027607d405884408077034c13182dd006607940b18001054e0ac400b82c1018218e416181f518be1b24366826b0dda056c0318547034a199a01cc60d01a6098c01981e5000202ec09d86ef02b500ce0698001054e00cc0ef829b002e0b04131839703ea0b0c01c813f02d601b40f681d50b4e023c6d48064807300040528263054e00cc0ef8017058218e401c81ed03aa0a542d390270df61e1c8f2864901ce0cca01cc03303be00041538263072e07d405d813b0076093401c403b83220b0c00082a70066077c0ec80ef097606fc06585a12332042201cc03304c6000405d813b0322077c153829b00d6076401c853f02b500e607880a50f2a473c04d84a703663b52019c29b0002034c13180a5006603442e1824f027604fc220818d03e900ce00080d3014a098c16e8017058218e415381ed03aa0a54019813f056200e40fa803b008e317c0ec86c90d96094c135870504360674741403b854e098c0528c5f238a177201cc033027e07b400082a705de003c06981d9051202441314033802e0b0401981f518261a0c177813b00720762019c001054e002c13182b3014a0afc0f681d518be1b2c382821b021a418a000c0170066000409f40338076012401982fa8093034c03e82628077034c131807d0582016c0f682470092079414d8dbd0322034c01d813b04c61a0c0ef85a7017a1e1c3d4905303de023c7a3827f02de02040ad812300c614fc3f08e86817b3eb404ad04302b5023e27e818a80b701240f2829b1b7a0af40698263058200ec12381d70eca016c34181df011e17f41e18288811f19040eb80f5057a1aac32f81230fce09cc369405b827607d434c853d1836185c2a14049848e034c13182b7058200ec09d863905ba0af414b81bb02c6016c0f6829903ae01247d686e9182e1c242a581f5051217f40e987e680b7058c09d81bb0582141413182b705ba0254375805b02b5012628286e30f0e1a9461786488077000409f82630076077c0ad837b011d00ee15e8697097a07b432781e50492034c0008263027e056c024803b03b1012626e90430d921e24024858906f614dc09381ee809307b402482c109fa16bc0f0403b81d206dc01d40bb856e03140ef82a7014a0e5c0fa82c30d0a056c031841f20861b3436586ed0e0a02ec0ec818303da041c3048c8d051102ee153819101de0e1c25a845e811f410c36587050d9a1bb436487890e1607d403182b703220314204874b03da0364047868505ea060c14482a7014a07648fd845f01de14dc351408f818a023c06c82f503060a9c1a781d8816b029c0438f80816302fc052c2a7011a098a04dcc570fd901ae09b84bb037e30aa020c4370082025c72380851f0901a605f837b0275019e13690de80af38f40438e46809739340538e3c808339340498e46807b1a0407640218042461403d8027894a445a010c021012e021c70d847b004e160c1b2803d01c2138c01fc0050fa500f604b803e804f008404b80a5004e38840c4803d007f18a4713403d812e021c70d8ddd030211ec3a98e23092e00f47eb8aa709c613ac71284a7026e0e7470580eb00961b447d99059063e0452010c0211c3900f61c1820c804300ac79c80a5101e06240108f430c5210dc10640279c02009c306803d010a025c0158eeb1dd23b9c25280f3213100f6013860d1c0202e405b8e971d723b9401f8ee9007a3bcc309861121a63bac77a8ef10e6a40ac17382010dc23b7c27d825d042604dc860403d807e380477280b91d2e) (ReplayFast.packedGroup 6 0x7d000a000403a8309000642e48998086800701f4001800100ea0c24039800a800b000c03e807500020c24021800500e600fc0358057000e007427a800900fe002e00a918500c500260268fc30a61001e03a8043006d0016039807d00ea00041848005000e005c0108046800f000c03e801a800701f403a80010612002a000c0050086001c7e980730002000c03e800d00123e3a006c0050086001c7e980730002000c03e800d0ace00247a4400d800a010c0038fd300e60004001807d1f2a0026407800a8007000c2b185691e95000e7c885651e8900060398007096e11dc23c87e900060234006800100110036000847700e601f400187e908fa11ec00280751e163df47388f4902f600bc0e48a6b14d9002600280750086003404e80cd007207240194007888a110c0218081000e01cc032867304da002405780228013010c003807300ca0164040867304f209b4241801100fa003c00280750a620022008c445088601d403e91af200a2e2403b40098012009400b400f8886017402b4009a05e00a400c400780e601b403e8043157e002403a801109ee01941668641000e3ff489481ab050a0eaa004c07d2266001e003804300fa0024009805e8013001c0218abf007a017402f400780ea01f41858007226601f403a902f0081001603a804300fa00140049015031201cc036902f06120c2c1a08443000e401400f8048801301f40438005001201d4021807d225204748998083002201cc03684f7001e156c8798abf00c2004c01d81cf003e09cc06d83ab0ce1003e021800900ea01f4899806900e6013c7fe800500020644033802d1f92007c01d800f002604dc85c80a100f6054c313825100f23acc72c80351d3100160048075008601f4039803f219240241668089000a43e42988861015e05e413884d700bd001603e80750086002401f90c920120b3400280552262120402f8ffd20c5004e25080568013002403a804300fa009c80a8073002601447fe81af02b2173450340278012002a009c07d0081002e03e804a8013010c03e800b0946129c03980850012133c2764009835e004c0048a35035e02b40fb8de3075e388a009c00915b9002e021807d00ae002c03e80430132004a005c04300fa002c273847b00e6005400dd00d230a42e4031400b8006002c021807d00ae01d40398069003600ac02980a1004e022c875806f217200c4022405380ea01f48c28309002900ae03e804300ea0944817807f00f200ac8c2805a8057010c03e81f71d6200ac04f401b80064494038824b02a202ac029801b00b707dc02d405380a6027c04c80b701be2b7a029c09900a501c600a8071061a1ccc050400b811e000c03e866d001601d403981af02a2046c00a8071061a427c050408f80fa19b402184e708f6021e039801480b7023c043805a806f115401b9174811f016c0158e42805301242b485651f06025c7254025804a15a47c280871ef1003e014800e80ef01dc007406580ca003a046d13f001d022e231800e807b00f4007406180c2003a044c0ed001d0216359800e8107108c0074081884a003a03ec37f001d01d61bc800e80e710dc007406d886a003a035c03f1491012e0078437009500fe01f80c280d30354007406380c6321c6ff4063817202dc74a405f869a033a020c041001d015e275800309c5012e025808500563de2028c0f71ffa0392021c383001d00ce6ac853b0ae100be42889ec8053128427584e72346410402e8064804b02d401980931ee100862b28f8b010e3dfa00bcf3d010e3d0a001c00308f611dc26d80291ffa005c7178f5d01123d5200bc02f08fa1354001847b09b204dc010801702763d647148ef71e521a8401283770aca05f416886d51eae1bdc55f81910395008626d80291ffa000c010402f89b600a47fe847b086e0052014c00309aa136c26c84430f6d008601580871c55005602b809700563dd2001c05100d600a4031802102a211f423b847909b6136409b91850006111c230802b1c0e384c6fd8e51005e0e4c181871f1f66010c08980151c9e084c02f90831ca9014626a84d900d201b4014802108fa11e423081371c12014472b406d8052136c015406b8052136c0158029004211f423b847908c204dc6ef8de100a23792014c4d909aa11ec010806300d204dc0148e3d09b611dc23c913f08f6110c1bc90050fd242e400f80b91d5d00a623e847b08ee11847be8f011d1605f400b87e91cd60b6c1af802880d30b9c21b830680c7018c21b801709aa018c26c80f880c7136c23b847b08fa00840318069026e011c7ba8e3d1e0200941bb86d11f660494745406982a23c8404b8e0e80c7136c015802108fa11dc23c8461026e018c7028e451c820146017805080c7136c043405186ee0e4c36b901300060c0a010c47d09b60082001c00300c6136c063806908ee11e4028806c80d301ac26d843708ee00ac72a400380ea136c1af847709aa1114221806900e6022c1c29005230a0044003835d00ee10dc00184230a4e020c72a80b31db901de21183a5086a0d9a036c5030a0e01da034c06309b6031c1af815108ee11e426a806d0a0e01f400b80050d260b7c0348a7104da09c47e98019038206b4523407d80c601b4283850309b6031c03bc7e9153501b623b84db00d901d623b84db00e64494036407380c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28069 : (runProg 6 (evenMask 217) (s28069,get4 s28069 0) p28069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h64 h72 h76 h78 h80 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28069 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4314,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1349,(R Z5332 u103 103),Z1349,Z1349⟩,⟨(R u45 Z2331 45),(R Z5976 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3046,(R (R Z6794 u68 68) u88 88),Z3046,Z3046⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4677,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1494 93),(R Z5473 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2554 113),(R Z6150 u71 71),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3296,(R (R Z7106 u64 64) u71 71),Z3296,Z3296⟩⟩,⟨⟨Z929,(R (R Z5121 u14 14) u78 78),Z929,Z929⟩,⟨Z1736,Z5611,Z1736,Z1736⟩,⟨Z2742,(R Z6402 u88 88),Z2742,Z2742⟩,⟨Z3572,(R Z7530 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z1114,(R (R Z5192 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u104 (R u72 Z2075 72) 104),Z5778,(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨Z2877,Z6562,Z2877,Z2877⟩,⟨Z3861,Z7782,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4364,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1384 u28 28),Z5381,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2398 45),(R Z6016 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3087,(R (R Z6824 u68 68) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z556,(R (R Z5069 u14 14) u78 78),Z556,Z556⟩,⟨(R u93 Z1533 93),Z5500,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2602 113),(R Z6191 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3316,(R (R Z7227 u28 28) u88 88),Z3316,Z3316⟩⟩,⟨⟨Z970,(R (R Z5138 u14 14) u78 78),Z970,Z970⟩,⟨Z1799,Z5645,Z1799,Z1799⟩,⟨Z2776,Z6442,Z2776,Z2776⟩,⟨Z3633,Z7588,Z3633,Z3633⟩⟩,⟨⟨Z1170,(R Z5228 u106 106),Z1170,Z1170⟩,⟨(R u44 Z2199 44),Z5809,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2952,Z6654,Z2952,Z2952⟩,(R Z3942 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4426,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1440,Z5414,Z1440,Z1440⟩,⟨(R u49 Z2505 49),(R (R Z6054 u70 70) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6851 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5088 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5547,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2651,(R Z6250 u28 28),Z2651,Z2651⟩,⟨Z3375,(R Z7321 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z996,(R (R (R Z5158 u14 14) u78 78) u106 106),Z996,Z996⟩,⟨Z1834,Z5693,Z1834,Z1834⟩,⟨Z2801,(R Z6482 u88 88),Z2801,Z2801⟩,⟨Z3733,(R Z7655 u88 88),Z3733,Z3733⟩⟩,⟨⟨Z1210,(R Z5270 u106 106),Z1210,Z1210⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5838 u106 106),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2990,(R Z6686 u64 64),Z2990,Z2990⟩,(R (R (R Z4164 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4580,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1469 29),(R Z5446 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2522,(R Z6096 u70 70),Z2522,Z2522⟩,⟨(R Z3233 u64 64),(R (R Z6959 u70 70) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5104 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1642 80),Z5576,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2674,(R Z6360 u28 28),Z2674,Z2674⟩,⟨Z3506,(R Z7490 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z1042,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1042,Z1042⟩,⟨Z1943,Z5748,Z1943,Z1943⟩,⟨Z2840,(R Z6522 u28 28),Z2840,Z2840⟩,⟨Z3800,(R Z7718 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z1304,Z5306,Z1304,Z1304⟩,⟨(R u109 Z2314 109),Z5863,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3023,(R (R Z6743 u68 68) u71 71),Z3023,Z3023⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4326,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1355,Z5337,Z1355,Z1355⟩,⟨(R u45 Z2337 45),(R (R Z5984 u68 68) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3050,(R (R Z6805 u64 64) u68 68),Z3050,Z3050⟩⟩,⟨⟨(R u12 Z513 12),Z4732,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1498 93),Z5478,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2558 113),(R Z6162 u71 71),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3301,(R (R (R Z7127 u28 28) u64 64) u71 71),Z3301,Z3301⟩⟩,⟨⟨Z933,(R (R Z5125 u14 14) u78 78),Z933,Z933⟩,⟨(R Z1759 u106 106),Z5615,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2754,Z6410,Z2754,Z2754⟩,⟨Z3589,Z7559,Z3589,Z3589⟩⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z5203,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 Z2121 109),Z5784,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2888 u88 88),Z6578,(R Z2888 u88 88),(R Z2888 u88 88)⟩,⟨Z3874,(R Z7790 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4378,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1391,(R Z5392 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2421 109),(R Z6024 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3096,(R (R Z6829 u28 28) u68 68),Z3096,Z3096⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5073 u14 14) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1554 29),Z5505,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2612 113),Z6198,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3320,(R Z7244 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z980,(R (R Z5144 u14 14) u78 78),Z980,Z980⟩,⟨(R Z1814 u103 103),Z5658,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2780,(R (R Z6450 u28 28) u88 88),Z2780,Z2780⟩,⟨Z3641,(R (R Z7633 u28 28) u88 88),Z3641,Z3641⟩⟩,⟨⟨Z1192,Z5234,Z1192,Z1192⟩,⟨Z2231,Z5816,Z2231,Z2231⟩,⟨Z2962,Z6662,Z2962,Z2962⟩,(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4458,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1446,Z5425,Z1446,Z1446⟩,⟨(R u113 Z2509 113),(R Z6062 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3180 u64 64),(R Z6869 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5092 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1592 93),(R Z5552 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2659,Z6258,Z2659,Z2659⟩,⟨Z3462,(R (R Z7332 u28 28) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z1005,(R (R Z5164 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u104 Z1850 104),Z5701,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2815,(R (R Z6490 u64 64) u88 88),Z2815,Z2815⟩,⟨Z3759,(R (R Z7681 u64 64) u88 88),Z3759,Z3759⟩⟩,⟨⟨Z1219,Z5283,Z1219,Z1219⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5843 u106 106),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R Z2996 u106 106),Z6694,(R Z2996 u106 106),(R Z2996 u106 106)⟩,(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4596 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),Z5452,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2526 49),(R Z6114 u71 71),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3242,(R (R (R Z6991 u28 28) u64 64) u70 70),Z3242,Z3242⟩⟩,⟨⟨Z894,(R (R (R Z5108 u14 14) u78 78) u106 106),Z894,Z894⟩,⟨(R Z1654 u88 88),Z5585,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2678,Z6378,Z2678,Z2678⟩,⟨Z3536,(R Z7503 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5180 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1990,(R Z5764 u103 103),Z1990,Z1990⟩,⟨Z2853,(R (R Z6530 u28 28) u64 64),Z2853,Z2853⟩,⟨Z3823,(R (R Z7726 u28 28) u64 64),Z3823,Z3823⟩⟩,⟨⟨Z1327,Z5313,Z1327,Z1327⟩,⟨(R u109 Z2318 109),Z5871,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3030,(R (R Z6753 u28 28) u68 68),Z3030,Z3030⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4336,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1359,Z5368,Z1359,Z1359⟩,⟨Z2382,(R Z5992 u68 68),Z2382,Z2382⟩,⟨(R u44 Z3055 44),(R Z6809 u68 68),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5060 u14 14) u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1504 29),(R Z5484 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2577 49),Z6170,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3305,(R Z7176 u88 88),Z3305,Z3305⟩⟩,⟨⟨Z944,(R (R (R Z5130 u14 14) u78 78) u103 103),Z944,Z944⟩,⟨(R Z1763 u106 106),(R Z5627 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2764,Z6426,Z2764,Z2764⟩,⟨Z3614,(R Z7568 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z1148,Z5209,Z1148,Z1148⟩,⟨(R u44 Z2147 44),(R (R Z5789 u103 103) u106 106),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2927 113),Z6586,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3879,(R Z7839 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4384,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1400,(R Z5397 u106 106),Z1400,Z1400⟩,⟨(R u104 Z2469 104),(R (R Z6032 u70 70) u71 71),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3102 u108 108),(R (R Z6835 u28 28) u68 68),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z564,(R (R Z5078 u14 14) u78 78),Z564,Z564⟩,⟨(R u29 Z1564 29),(R Z5525 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2616 113),Z6214,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3339,Z7253,Z3339,Z3339⟩⟩,⟨⟨Z985,(R (R (R Z5150 u14 14) u78 78) u106 106),Z985,Z985⟩,⟨(R u44 Z1820 44),Z5671,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2784,(R Z6458 u88 88),Z2784,Z2784⟩,⟨Z3647,(R (R Z7639 u28 28) u88 88),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1198 u71 71) u88 88),Z5242,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R Z2237 u108 108),(R Z5823 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2967,(R Z6670 u64 64),Z2967,Z2967⟩,(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4532,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1454,Z5431,Z1454,Z1454⟩,⟨(R u113 Z2513 113),(R Z6080 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3195,(R Z6875 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z5096 u14 14) u78 78),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1606,Z5558,Z1606,Z1606⟩,⟨Z2664,Z6282,Z2664,Z2664⟩,⟨Z3488,(R (R Z7342 u64 64) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z1024,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1024,Z1024⟩,⟨(R u45 Z1873 45),Z5720,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2828,(R Z6498 u28 28),Z2828,Z2828⟩,⟨Z3765,(R Z7688 u28 28),Z3765,Z3765⟩⟩,⟨⟨(R Z1227 u8 8),(R Z5291 u103 103),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z5847 u106 106),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3000,Z6702,Z3000,Z3000⟩,(R (R Z4186 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z4644 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),(R Z5457 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2530 49),(R (R Z6124 u71 71) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3260,(R (R Z7030 u64 64) u70 70),Z3260,Z3260⟩⟩,⟨⟨Z920,(R (R Z5112 u14 14) u78 78),Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5595,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2705,Z6386,Z2705,Z2705⟩,⟨Z3543,(R Z7509 u88 88),Z3543,Z3543⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5184 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2001 u40 40),(R Z5769 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6546,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,⟨Z3830,Z7736,Z3830,Z3830⟩⟩,⟨⟨Z1335,(R Z5320 u106 106),Z1335,Z1335⟩,⟨(R u109 Z2322 109),(R (R Z5954 u68 68) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3034,(R (R Z6763 u64 64) u68 68),Z3034,Z3034⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4354,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1380,Z5377,Z1380,Z1380⟩,⟨(R u45 Z2394 45),(R Z6008 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3080,(R (R (R Z6818 u28 28) u68 68) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z550,(R (R (R Z5065 u14 14) u78 78) u103 103),Z550,Z550⟩,⟨(R u93 Z1527 93),(R Z5490 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2588 49),(R Z6186 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3311,Z7210,Z3311,Z3311⟩⟩,⟨⟨Z962,(R (R Z5134 u14 14) u78 78),Z962,Z962⟩,⟨Z1787,(R Z5634 u106 106),Z1787,Z1787⟩,⟨Z2771,Z6434,Z2771,Z2771⟩,⟨Z3618,(R Z7576 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z1155,Z5218,Z1155,Z1155⟩,⟨Z2156,(R Z5798 u106 106),Z2156,Z2156⟩,⟨Z2942,Z6594,Z2942,Z2942⟩,⟨Z3883,(R Z7847 u64 64),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z88,Z4410,Z88,Z88⟩,⟨Z1407,Z5408,Z1407,Z1407⟩,⟨(R u49 Z2490 49),(R Z6046 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6843 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5084 u14 14) u78 78),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1568 29),Z5537,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2641,(R Z6232 u64 64),Z2641,Z2641⟩,⟨Z3357,(R Z7308 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z990,(R (R Z5154 u14 14) u78 78),Z990,Z990⟩,⟨(R u44 Z1827 44),(R Z5683 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2789,(R Z6474 u88 88),Z2789,Z2789⟩,⟨Z3680,(R Z7643 u88 88),Z3680,Z3680⟩⟩,⟨⟨Z1203,Z5248,Z1203,Z1203⟩,⟨Z2241,(R Z5829 u103 103),Z2241,Z2241⟩,⟨Z2979,Z6678,Z2979,Z2979⟩,(R (R Z4152 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4561 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1463 u76 76),(R Z5436 u106 106),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u113 Z2517 113),(R Z6088 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3207,(R Z6912 u70 70),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5100 u14 14) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5565 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2669,Z6352,Z2669,Z2669⟩,⟨Z3498,(R (R Z7352 u28 28) u64 64),Z3498,Z3498⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R (R Z5172 u14 14) u78 78) u106 106),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u109 Z1906 109),Z5738,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2836 u103 103),(R Z6514 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3793,(R (R Z7696 u28 28) u64 64),Z3793,Z3793⟩⟩,⟨⟨(R u93 Z1286 93),(R Z5297 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2304 45),Z5854,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3012,(R Z6710 u64 64),Z3012,Z3012⟩,Z4198⟩⟩,⟨⟨⟨(R u12 Z475 12),(R Z4662 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1490 93),(R Z5466 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2550 113),(R Z6134 u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3292,(R (R Z7057 u28 28) u71 71),Z3292,Z3292⟩⟩,⟨⟨Z924,(R (R Z5116 u14 14) u78 78),Z924,Z924⟩,⟨Z1723,Z5604,Z1723,Z1723⟩,⟨(R u113 Z2720 113),Z6394,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3550,(R Z7516 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z1096,(R (R Z5188 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u104 (R u72 Z2071 72) 104),(R Z5773 u106 106),(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨(R u104 Z2869 104),Z6554,(R u104 Z2869 104),(R u104 Z2869 104)⟩,⟨Z3850,(R Z7758 u64 64),Z3850,Z3850⟩⟩,⟨⟨Z1345,Z5325,Z1345,Z1345⟩,⟨(R u109 Z2326 109),(R Z5962 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3042,(R Z6770 u68 68),Z3042,Z3042⟩,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4316,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1351,(R Z5333 u106 106),Z1351,Z1351⟩,⟨(R u45 Z2332 45),(R Z5978 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3047,(R (R Z6795 u28 28) u68 68),Z3047,Z3047⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4680,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1495 93),(R Z5474 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2555 113),(R Z6154 u71 71),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3297,(R (R (R Z7107 u28 28) u71 71) u88 88),Z3297,Z3297⟩⟩,⟨⟨Z930,(R (R Z5122 u14 14) u78 78),Z930,Z930⟩,⟨Z1737,Z5612,Z1737,Z1737⟩,⟨Z2748,(R Z6404 u88 88),Z2748,Z2748⟩,⟨Z3574,Z7534,Z3574,Z3574⟩⟩,⟨⟨Z1117,Z5193,Z1117,Z1117⟩,⟨(R u104 (R u72 Z2076 72) 104),Z5780,(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨(R u104 Z2878 104),Z6564,(R u104 Z2878 104),(R u104 Z2878 104)⟩,⟨Z3866,Z7783,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4366,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1385 u28 28),Z5385,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2409 109),(R Z6018 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3089,(R (R Z6825 u68 68) u88 88),Z3089,Z3089⟩⟩,⟨⟨Z557,(R (R Z5070 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1535 93),Z5501,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2603 113),(R Z6192 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3317,(R Z7233 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z971,(R (R (R Z5140 u14 14) u78 78) u103 103),Z971,Z971⟩,⟨Z1811,Z5646,Z1811,Z1811⟩,⟨Z2777,Z6444,Z2777,Z2777⟩,⟨Z3635,(R Z7622 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z1172,Z5230,Z1172,Z1172⟩,⟨Z2209,Z5810,Z2209,Z2209⟩,⟨Z2953,Z6656,Z2953,Z2953⟩,(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4442 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1441,Z5421,Z1441,Z1441⟩,⟨(R u113 Z2506 113),(R (R Z6056 u70 70) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6852 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5089 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),Z5548,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2652,(R Z6251 u28 28),Z2652,Z2652⟩,⟨Z3382,Z7323,Z3382,Z3382⟩⟩,⟨⟨Z999,(R (R Z5160 u14 14) u78 78),Z999,Z999⟩,⟨(R u44 Z1838 44),Z5695,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2802,(R Z6484 u88 88),Z2802,Z2802⟩,⟨Z3738,(R (R Z7659 u64 64) u88 88),Z3738,Z3738⟩⟩,⟨⟨Z1212,Z5273,Z1212,Z1212⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5839 u106 106),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R Z2993 u106 106),(R Z6688 u64 64),(R Z2993 u106 106),(R Z2993 u106 106)⟩,(R (R Z4169 u14 14) u78 78)⟩⟩,⟨⟨⟨Z320,Z4584,Z320,Z320⟩,⟨(R u29 Z1470 29),Z5448,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2523 49),(R (R Z6098 u64 64) u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3234 u64 64),(R (R (R Z6971 u28 28) u70 70) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5105 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1644 80),Z5577,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2675,Z6362,Z2675,Z2675⟩,⟨Z3527,(R Z7500 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1948 u40 40),Z5752,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2841,(R Z6524 u28 28),Z2841,Z2841⟩,⟨Z3803,(R (R Z7722 u28 28) u64 64),Z3803,Z3803⟩⟩,⟨⟨Z1307,Z5307,Z1307,Z1307⟩,⟨(R u109 Z2315 109),Z5864,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3026,(R (R Z6744 u68 68) u71 71),Z3026,Z3026⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4330,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1356,Z5339,Z1356,Z1356⟩,⟨(R u109 Z2358 109),(R (R Z5986 u28 28) u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3051,(R (R Z6806 u68 68) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z5057 u14 14) u78 78),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1499 93),Z5479,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2574,(R Z6164 u71 71),Z2574,Z2574⟩,⟨Z3302,(R (R Z7136 u64 64) u71 71),Z3302,Z3302⟩⟩,⟨⟨Z934,(R (R Z5126 u14 14) u78 78),Z934,Z934⟩,⟨(R Z1760 u106 106),Z5616,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2756,Z6412,Z2756,Z2756⟩,⟨Z3591,(R Z7560 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z5204,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z2122 109),Z5785,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,Z6580,Z2893,Z2893⟩,⟨Z3875,(R Z7793 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4381,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1394,(R Z5393 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2424 109),(R (R Z6026 u64 64) u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3099 u108 108),(R (R Z6830 u28 28) u68 68),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5074 u14 14) u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1555 29),Z5508,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2613 113),Z6200,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3326,(R (R Z7247 u28 28) u64 64),Z3326,Z3326⟩⟩,⟨⟨Z981,(R (R Z5146 u14 14) u78 78),Z981,Z981⟩,⟨Z1815,Z5666,Z1815,Z1815⟩,⟨Z2781,(R (R Z6452 u28 28) u88 88),Z2781,Z2781⟩,⟨Z3642,(R (R Z7634 u28 28) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R (R Z1195 u71 71) u88 88),Z5236,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2232,(R (R Z5819 u103 103) u106 106),Z2232,Z2232⟩,⟨Z2963,Z6664,Z2963,Z2963⟩,(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4462,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1448,Z5426,Z1448,Z1448⟩,⟨(R u113 Z2510 113),(R Z6066 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3181 u64 64),(R Z6870 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5093 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),Z5554,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2661,Z6270,Z2661,Z2661⟩,⟨Z3463,(R Z7338 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z1008,(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),Z1008,Z1008⟩,⟨(R u104 Z1856 104),(R Z5710 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2817,(R (R Z6492 u64 64) u88 88),Z2817,Z2817⟩,⟨Z3762,(R (R Z7684 u64 64) u88 88),Z3762,Z3762⟩⟩,⟨⟨(R Z1222 u8 8),Z5284,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5844 u106 106),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R Z2997 u106 106),Z6696,(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R (R Z4174 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4620,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),Z5454,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2527 49),(R Z6118 u71 71),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3243,(R (R Z7000 u64 64) u70 70),Z3243,Z3243⟩⟩,⟨⟨Z906,(R (R Z5109 u14 14) u78 78),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5586,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2679,Z6380,Z2679,Z2679⟩,⟨Z3538,(R Z7506 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1995,(R Z5765 u103 103),Z1995,Z1995⟩,⟨(R Z2862 u64 64),(R (R Z6532 u28 28) u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩,⟨Z3826,(R (R Z7731 u28 28) u64 64),Z3826,Z3826⟩⟩,⟨⟨(R Z1328 u28 28),Z5317,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2319 109),(R Z5879 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3031,(R Z6754 u68 68),Z3031,Z3031⟩,Z4265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4338 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1360,Z5373,Z1360,Z1360⟩,⟨(R u45 Z2384 45),(R Z5994 u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u44 Z3060 44),(R Z6813 u68 68),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z524,(R (R Z5061 u14 14) u78 78),Z524,Z524⟩,⟨(R u29 Z1505 29),(R Z5486 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2578 49),Z6178,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3306,(R Z7177 u28 28),Z3306,Z3306⟩⟩,⟨⟨Z957,(R (R (R Z5131 u14 14) u78 78) u106 106),Z957,Z957⟩,⟨Z1765,(R Z5628 u103 103),Z1765,Z1765⟩,⟨Z2768,Z6428,Z2768,Z2768⟩,⟨Z3615,(R Z7569 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z1149,Z5211,Z1149,Z1149⟩,⟨(R u44 Z2150 44),(R Z5791 u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2933 113),Z6588,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3880,Z7844,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4388,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1402,(R Z5398 u106 106),Z1402,Z1402⟩,⟨(R u104 (R u80 Z2470 80) 104),(R Z6034 u70 70),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R Z3103 u108 108),(R (R (R Z6838 u28 28) u64 64) u68 68),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z5080 u14 14) u78 78) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1565 29),Z5527,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2617 113),Z6216,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3351,Z7284,Z3351,Z3351⟩⟩,⟨⟨Z986,(R (R Z5151 u14 14) u78 78),Z986,Z986⟩,⟨Z1821,(R Z5672 u103 103),Z1821,Z1821⟩,⟨Z2785,(R Z6460 u88 88),Z2785,Z2785⟩,⟨Z3649,(R (R Z7640 u28 28) u88 88),Z3649,Z3649⟩⟩,⟨⟨(R (R Z1199 u71 71) u88 88),Z5243,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R Z2238 u108 108),(R Z5824 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2970,(R Z6672 u64 64),Z2970,Z2970⟩,(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4538,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1457,Z5432,Z1457,Z1457⟩,⟨(R u113 Z2514 113),(R Z6082 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3197,(R Z6876 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5097 u14 14) u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5560 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2665,(R Z6290 u64 64),Z2665,Z2665⟩,⟨Z3489,(R Z7347 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z1030,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1030,Z1030⟩,⟨(R u45 Z1879 45),(R Z5727 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2831,(R Z6500 u28 28),Z2831,Z2831⟩,⟨Z3767,(R Z7691 u28 28),Z3767,Z3767⟩⟩,⟨⟨Z1254,(R Z5293 u106 106),Z1254,Z1254⟩,⟨(R u44 Z2263 44),(R Z5851 u106 106),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3005,Z6704,Z3005,Z3005⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z4652 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),Z5459,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2531 49),(R (R Z6126 u28 28) u71 71),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3261,(R (R Z7042 u28 28) u71 71),Z3261,Z3261⟩⟩,⟨⟨Z921,(R (R Z5113 u14 14) u78 78),Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5598,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),Z6388,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3545,(R Z7510 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z2068 104),(R Z5770 u106 106),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6548,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,⟨Z3843,Z7737,Z3843,Z3843⟩⟩,⟨⟨Z1337,Z5321,Z1337,Z1337⟩,⟨(R u109 Z2323 109),(R (R Z5956 u68 68) u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3035,(R Z6766 u68 68),Z3035,Z3035⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4356,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1381 u28 28),Z5378,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2395 45),(R Z6010 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3082,(R (R Z6819 u68 68) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z551,(R (R (R Z5066 u14 14) u78 78) u106 106),Z551,Z551⟩,⟨(R u93 Z1528 93),(R Z5492 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2589 49),(R Z6188 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3313,(R Z7214 u64 64),Z3313,Z3313⟩⟩,⟨⟨Z967,(R (R Z5135 u14 14) u78 78),Z967,Z967⟩,⟨Z1788,Z5638,Z1788,Z1788⟩,⟨Z2773,Z6436,Z2773,Z2773⟩,⟨Z3619,(R (R Z7577 u64 64) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z1158,Z5224,Z1158,Z1158⟩,⟨Z2189,(R Z5799 u106 106),Z2189,Z2189⟩,⟨Z2946,Z6596,Z2946,Z2946⟩,⟨Z3884,(R Z7848 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4416,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1408,Z5409,Z1408,Z1408⟩,⟨(R u49 Z2492 49),(R Z6048 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6844 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z618,(R (R Z5085 u14 14) u78 78),Z618,Z618⟩,⟨(R u29 Z1569 29),(R Z5543 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2646,Z6238,Z2646,Z2646⟩,⟨Z3359,(R Z7309 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z992,(R (R Z5155 u14 14) u78 78),Z992,Z992⟩,⟨Z1828,(R Z5686 u103 103),Z1828,Z1828⟩,⟨Z2795,(R Z6476 u88 88),Z2795,Z2795⟩,⟨Z3684,(R Z7646 u88 88),Z3684,Z3684⟩⟩,⟨⟨Z1205,Z5253,Z1205,Z1205⟩,⟨(R u44 Z2245 44),(R Z5831 u103 103),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2983,Z6680,Z2983,Z2983⟩,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z4564 u106 106),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R Z1464 u76 76),Z5437,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u113 Z2518 113),(R Z6090 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3208,(R (R Z6947 u70 70) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5101 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5566 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2670,(R Z6354 u88 88),Z2670,Z2670⟩,⟨Z3500,Z7390,Z3500,Z3500⟩⟩,⟨⟨(R Z1039 u68 68),(R (R (R Z5173 u14 14) u78 78) u106 106),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u109 Z1917 109),Z5743,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2837 u103 103),(R Z6516 u28 28),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3794,(R Z7699 u28 28),Z3794,Z3794⟩⟩,⟨⟨(R u93 Z1287 93),Z5298,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2305 45),Z5856,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3017,(R Z6712 u64 64),Z3017,Z3017⟩,Z4202⟩⟩,⟨⟨⟨(R (R Z506 u76 76) u78 78),(R Z4666 u106 106),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1491 93),Z5467,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2551 113),(R Z6136 u71 71),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3293,(R Z7064 u71 71),Z3293,Z3293⟩⟩,⟨⟨Z926,(R (R Z5117 u14 14) u78 78),Z926,Z926⟩,⟨Z1733,Z5605,Z1733,Z1733⟩,⟨Z2731,Z6396,Z2731,Z2731⟩,⟨Z3563,(R Z7517 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z1107,(R (R Z5189 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u104 (R u72 Z2072 72) 104),Z5774,(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨Z2871,Z6556,Z2871,Z2871⟩,⟨Z3852,Z7761,Z3852,Z3852⟩⟩,⟨⟨Z1346,Z5326,Z1346,Z1346⟩,⟨(R u109 Z2328 109),(R Z5964 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3043,(R Z6774 u68 68),Z3043,Z3043⟩,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1353,Z5335,Z1353,Z1353⟩,⟨(R u45 Z2334 45),(R Z5980 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3048,(R Z6797 u68 68),Z3048,Z3048⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4692,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1496 93),Z5476,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2556 113),(R Z6156 u71 71),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3299,(R (R (R Z7117 u64 64) u71 71) u88 88),Z3299,Z3299⟩⟩,⟨⟨Z931,(R (R Z5123 u14 14) u78 78),Z931,Z931⟩,⟨Z1751,Z5613,Z1751,Z1751⟩,⟨Z2749,(R Z6406 u28 28),Z2749,Z2749⟩,⟨Z3575,(R Z7538 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z5194,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5781,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u104 Z2880 104),(R Z6566 u64 64),(R u104 Z2880 104),(R u104 Z2880 104)⟩,⟨Z3868,(R Z7786 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4370,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1386,Z5387,Z1386,Z1386⟩,⟨(R u109 Z2411 109),(R Z6020 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3091,(R (R Z6827 u68 68) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z558,(R (R Z5071 u14 14) u78 78),Z558,Z558⟩,⟨(R Z1552 u78 78),Z5502,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2604 113),Z6194,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3318,(R Z7235 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z972,(R (R (R Z5141 u14 14) u78 78) u106 106),Z972,Z972⟩,⟨(R Z1812 u103 103),Z5652,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2778,(R Z6446 u64 64),Z2778,Z2778⟩,⟨Z3637,Z7625,Z3637,Z3637⟩⟩,⟨⟨Z1174,Z5231,Z1174,Z1174⟩,⟨Z2229,Z5812,Z2229,Z2229⟩,⟨Z2958,Z6658,Z2958,Z2958⟩,(R (R Z4126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4450,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1443,Z5422,Z1443,Z1443⟩,⟨(R u113 Z2507 113),(R (R Z6058 u28 28) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6853 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z724,(R (R Z5090 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1590 93),Z5550,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2653,(R Z6252 u28 28),Z2653,Z2653⟩,⟨Z3385,Z7328,Z3385,Z3385⟩⟩,⟨⟨Z1001,(R (R Z5161 u14 14) u78 78),Z1001,Z1001⟩,⟨(R u104 Z1845 104),Z5697,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2803,(R Z6486 u88 88),Z2803,Z2803⟩,⟨Z3756,(R (R Z7677 u64 64) u88 88),Z3756,Z3756⟩⟩,⟨⟨Z1214,Z5276,Z1214,Z1214⟩,⟨(R u44 Z2253 44),(R Z5840 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2994,Z6690,Z2994,Z2994⟩,(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4586,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1473 29),Z5449,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2524 49),(R (R Z6100 u64 64) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3235 u64 64),(R (R Z6973 u70 70) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5106 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1648 80),Z5580,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2676,Z6366,Z2676,Z2676⟩,⟨Z3528,(R (R Z7501 u28 28) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u104 Z1962 104),Z5756,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2844,(R Z6526 u28 28),Z2844,Z2844⟩,⟨Z3813,(R Z7724 u28 28),Z3813,Z3813⟩⟩,⟨⟨Z1316,Z5309,Z1316,Z1316⟩,⟨(R u109 Z2316 109),Z5865,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3028,(R (R Z6745 u68 68) u71 71),Z3028,Z3028⟩,Z4257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4332,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1357,Z5342,Z1357,Z1357⟩,⟨(R u109 Z2363 109),(R (R Z5988 u28 28) u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3052,(R (R Z6807 u28 28) u68 68),Z3052,Z3052⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5058 u14 14) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1501 29),Z5480,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2575,(R (R Z6166 u64 64) u71 71),Z2575,Z2575⟩,⟨Z3303,(R Z7165 u71 71),Z3303,Z3303⟩⟩,⟨⟨Z936,(R (R Z5127 u14 14) u78 78),Z936,Z936⟩,⟨Z1761,Z5620,Z1761,Z1761⟩,⟨Z2757,Z6414,Z2757,Z2757⟩,⟨Z3596,(R Z7563 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R Z1146 u70 70),Z5205,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z2128 109),Z5787,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),Z6582,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3876,Z7835,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4382,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1395,(R Z5394 u103 103),Z1395,Z1395⟩,⟨Z2435,(R (R Z6028 u64 64) u68 68),Z2435,Z2435⟩,⟨Z3100,(R (R Z6833 u28 28) u68 68),Z3100,Z3100⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5075 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1556 29),Z5516,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2614 113),Z6210,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3327,Z7251,Z3327,Z3327⟩⟩,⟨⟨Z983,(R (R Z5147 u14 14) u78 78),Z983,Z983⟩,⟨(R Z1817 u103 103),Z5667,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2782,(R Z6454 u88 88),Z2782,Z2782⟩,⟨Z3644,(R (R Z7637 u28 28) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R Z1196 u88 88),(R Z5239 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2235,(R (R Z5820 u103 103) u106 106),Z2235,Z2235⟩,⟨Z2964,Z6666,Z2964,Z2964⟩,(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4516,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1450,Z5427,Z1450,Z1450⟩,⟨(R u113 Z2511 113),(R Z6068 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3182 u64 64),(R (R Z6873 u64 64) u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z750,(R (R (R Z5094 u14 14) u78 78) u103 103),Z750,Z750⟩,⟨(R u93 Z1594 93),Z5555,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2662,Z6274,Z2662,Z2662⟩,⟨Z3464,(R Z7339 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z1017,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1017,Z1017⟩,⟨(R (R Z1868 u68 68) u108 108),Z5711,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2818,(R Z6494 u28 28),Z2818,Z2818⟩,⟨Z3763,(R (R Z7686 u64 64) u88 88),Z3763,Z3763⟩⟩,⟨⟨(R Z1224 u8 8),(R Z5288 u103 103),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5845 u106 106),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z2998 u106 106),(R Z6698 u64 64),(R Z2998 u106 106),(R Z2998 u106 106)⟩,(R (R Z4178 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z4624 u103 103) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),Z5455,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2528 49),(R Z6120 u71 71),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3258,(R Z7004 u70 70),Z3258,Z3258⟩⟩,⟨⟨Z907,(R (R Z5110 u14 14) u78 78),Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5590 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2680,Z6382,Z2680,Z2680⟩,⟨Z3540,(R Z7507 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1996,(R Z5767 u103 103),Z1996,Z1996⟩,⟨(R Z2863 u40 40),Z6534,(R Z2863 u40 40),(R Z2863 u40 40)⟩,⟨Z3827,(R (R Z7732 u28 28) u64 64),Z3827,Z3827⟩⟩,⟨⟨(R Z1329 u28 28),Z5318,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2320 109),Z5935,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3032,(R Z6758 u68 68),Z3032,Z3032⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4340 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1375,(R Z5375 u106 106),Z1375,Z1375⟩,⟨(R u45 Z2385 45),(R Z5996 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u44 Z3066 44),(R Z6814 u68 68),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z525,(R (R Z5063 u14 14) u78 78),Z525,Z525⟩,⟨(R u29 Z1507 29),(R Z5488 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2579 49),Z6182,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3307,(R Z7187 u64 64),Z3307,Z3307⟩⟩,⟨⟨Z959,(R (R Z5132 u14 14) u78 78),Z959,Z959⟩,⟨Z1770,(R Z5630 u103 103),Z1770,Z1770⟩,⟨Z2769,Z6430,Z2769,Z2769⟩,⟨Z3616,(R Z7572 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z1151,Z5216,Z1151,Z1151⟩,⟨(R u44 Z2151 44),(R Z5794 u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2934 113),Z6590,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3881,(R Z7845 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4406,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1403,(R Z5399 u106 106),Z1403,Z1403⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z6036 u70 70),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R Z3104 u108 108),(R Z6839 u68 68),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R (R Z5081 u14 14) u78 78) u106 106),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1566 29),Z5531,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2626,Z6218,Z2626,Z2626⟩,⟨Z3352,Z7285,Z3352,Z3352⟩⟩,⟨⟨Z988,(R (R Z5152 u14 14) u78 78),Z988,Z988⟩,⟨Z1822,(R (R Z5680 u103 103) u106 106),Z1822,Z1822⟩,⟨Z2786,(R Z6470 u88 88),Z2786,Z2786⟩,⟨Z3651,(R (R Z7641 u28 28) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R Z1200 u71 71),Z5244,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R Z2239 u108 108),(R Z5827 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2973,Z6674,Z2973,Z2973⟩,(R (R Z4150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4546,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1460 u76 76),Z5433,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u113 Z2515 113),(R Z6084 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3205,(R (R Z6877 u64 64) u68 68),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5098 u14 14) u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5561 u103 103),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2667,(R Z6292 u64 64),Z2667,Z2667⟩,⟨Z3491,(R Z7349 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R (R (R Z5170 u14 14) u78 78) u103 103),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u45 Z1885 45),(R Z5732 u106 106),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2834 u103 103),(R Z6510 u28 28),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3773,(R Z7692 u28 28),Z3773,Z3773⟩⟩,⟨⟨(R u29 Z1255 29),(R Z5295 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2297 45),(R Z5852 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3006,(R Z6706 u64 64),Z3006,Z3006⟩,Z4194⟩⟩,⟨⟨⟨(R u12 Z462 12),(R Z4656 u106 106),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1488 93),Z5460,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2532 49),(R Z6130 u71 71),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3263,(R Z7055 u71 71),Z3263,Z3263⟩⟩,⟨⟨Z922,(R (R Z5114 u14 14) u78 78),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5600 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2714 113),Z6390,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3546,(R (R Z7511 u64 64) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z1091,(R (R Z5186 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u104 (R u72 Z2069 72) 104),(R Z5771 u106 106),(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨Z2867,Z6550,Z2867,Z2867⟩,⟨Z3847,(R Z7740 u64 64),Z3847,Z3847⟩⟩,⟨⟨Z1342,Z5322,Z1342,Z1342⟩,⟨(R u109 Z2324 109),(R (R Z5958 u68 68) u71 71),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3037,(R (R Z6767 u68 68) u88 88),Z3037,Z3037⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4358,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1382 u28 28),Z5379,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2396 45),(R Z6012 u68 68),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3083,(R (R Z6820 u68 68) u88 88),Z3083,Z3083⟩⟩,⟨⟨Z554,(R (R Z5067 u14 14) u78 78),Z554,Z554⟩,⟨(R u93 Z1530 93),Z5494,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2590 49),(R Z6189 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3314,(R Z7215 u88 88),Z3314,Z3314⟩⟩,⟨⟨Z968,(R (R Z5136 u14 14) u78 78),Z968,Z968⟩,⟨Z1789,Z5643,Z1789,Z1789⟩,⟨Z2774,Z6438,Z2774,Z2774⟩,⟨Z3620,(R Z7582 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z1160,Z5226,Z1160,Z1160⟩,⟨(R u44 Z2197 44),(R Z5800 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2947,(R Z6598 u64 64),Z2947,Z2947⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4418,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1409,Z5412,Z1409,Z1409⟩,⟨(R u49 Z2497 49),(R Z6050 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6847 u64 64) u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5086 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1580 93),(R Z5544 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2649,Z6242,Z2649,Z2649⟩,⟨Z3372,Z7318,Z3372,Z3372⟩⟩,⟨⟨Z993,(R (R Z5156 u14 14) u78 78),Z993,Z993⟩,⟨(R u44 Z1832 44),(R Z5687 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2796,(R Z6478 u88 88),Z2796,Z2796⟩,⟨Z3688,(R (R Z7651 u64 64) u88 88),Z3688,Z3688⟩⟩,⟨⟨Z1206,Z5264,Z1206,Z1206⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5832 u103 103),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2985,Z6682,Z2985,Z2985⟩,(R (R (R Z4162 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z4576,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1465 u76 76),Z5438,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u113 Z2519 113),(R Z6092 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3209,(R (R Z6948 u28 28) u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5102 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5568 u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2672,(R Z6356 u88 88),Z2672,Z2672⟩,⟨Z3501,(R Z7391 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R (R (R Z5174 u14 14) u78 78) u106 106),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R Z1920 u103 103),Z5746,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2838 u103 103),(R Z6518 u28 28),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3795,(R Z7700 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u93 Z1293 93),Z5303,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2312 45),Z5857,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3018,(R (R (R Z6719 u68 68) u70 70) u88 88),Z3018,Z3018⟩,Z4213⟩⟩,⟨⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4668 u106 106),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1492 93),Z5468,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2552 113),(R Z6146 u71 71),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3294,(R (R Z7083 u71 71) u88 88),Z3294,Z3294⟩⟩,⟨⟨Z927,(R (R (R Z5119 u14 14) u78 78) u103 103),Z927,Z927⟩,⟨Z1734,Z5606,Z1734,Z1734⟩,⟨Z2734,(R Z6398 u64 64),Z2734,Z2734⟩,⟨Z3564,(R Z7519 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z1108,(R (R Z5190 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u104 Z2073 104),Z5776,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2872 104),Z6558,(R u104 Z2872 104),(R u104 Z2872 104)⟩,⟨Z3854,(R Z7762 u64 64),Z3854,Z3854⟩⟩,⟨⟨Z1347,Z5329,Z1347,Z1347⟩,⟨Z2329,(R Z5966 u68 68),Z2329,Z2329⟩,⟨Z3044,(R Z6775 u68 68),Z3044,Z3044⟩,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1354,Z5336,Z1354,Z1354⟩,⟨(R u45 Z2335 45),(R (R Z5982 u68 68) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3049,(R Z6801 u68 68),Z3049,Z3049⟩⟩,⟨⟨Z512,Z4722,Z512,Z512⟩,⟨(R u93 Z1497 93),Z5477,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2557 113),(R Z6158 u71 71),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3300,(R (R Z7124 u28 28) u71 71),Z3300,Z3300⟩⟩,⟨⟨Z932,(R (R Z5124 u14 14) u78 78),Z932,Z932⟩,⟨Z1757,Z5614,Z1757,Z1757⟩,⟨Z2750,(R Z6408 u28 28),Z2750,Z2750⟩,⟨Z3578,(R Z7556 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R Z1143 u88 88),Z5197,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),Z5783,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u104 Z2883 104),(R Z6568 u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩,⟨Z3873,Z7789,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4374,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1388,Z5388,Z1388,Z1388⟩,⟨(R u109 Z2420 109),(R Z6022 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3093,(R (R (R Z6828 u64 64) u68 68) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5072 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1553,Z5503,Z1553,Z1553⟩,⟨(R u113 Z2605 113),Z6196,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3319,(R (R Z7237 u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z979,(R (R Z5143 u14 14) u78 78),Z979,Z979⟩,⟨(R Z1813 u103 103),Z5653,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2779,(R Z6448 u64 64),Z2779,Z2779⟩,⟨Z3639,(R Z7629 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z1187,Z5232,Z1187,Z1187⟩,⟨Z2230,Z5813,Z2230,Z2230⟩,⟨Z2959,Z6660,Z2959,Z2959⟩,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4454,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1444,(R Z5424 u106 106),Z1444,Z1444⟩,⟨(R u113 Z2508 113),(R (R Z6060 u28 28) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,(R (R Z6855 u64 64) u68 68),Z3158,Z3158⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5091 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5551 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2654,Z6254,Z2654,Z2654⟩,⟨Z3460,Z7330,Z3460,Z3460⟩⟩,⟨⟨Z1002,(R (R Z5163 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1847,Z5699,Z1847,Z1847⟩,⟨Z2807,(R Z6488 u88 88),Z2807,Z2807⟩,⟨Z3758,(R Z7680 u88 88),Z3758,Z3758⟩⟩,⟨⟨Z1216,Z5280,Z1216,Z1216⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5841 u106 106),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R Z2995 u106 106),Z6692,(R Z2995 u106 106),(R Z2995 u106 106)⟩,(R (R Z4171 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4588,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1474 29),Z5450,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2525 49),(R Z6106 u71 71),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3237,(R (R Z6987 u28 28) u70 70),Z3237,Z3237⟩⟩,⟨⟨Z883,(R (R (R Z5107 u14 14) u78 78) u103 103),Z883,Z883⟩,⟨(R u80 Z1651 80),Z5581,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2677,Z6368,Z2677,Z2677⟩,⟨Z3531,(R Z7502 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z5179 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1975 u70 70),(R (R Z5761 u103 103) u106 106),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2847,(R Z6528 u28 28),Z2847,Z2847⟩,⟨Z3816,(R Z7725 u28 28),Z3816,Z3816⟩⟩,⟨⟨Z1324,Z5311,Z1324,Z1324⟩,⟨(R u109 Z2317 109),Z5867,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3029,(R (R Z6752 u68 68) u88 88),Z3029,Z3029⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4334,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1358,Z5363,Z1358,Z1358⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5990 u68 68),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3054,(R Z6808 u68 68),Z3054,Z3054⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5059 u14 14) u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1502 29),(R Z5482 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2576 49),(R (R Z6168 u64 64) u71 71),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3304,(R (R Z7169 u64 64) u71 71),Z3304,Z3304⟩⟩,⟨⟨Z941,(R (R Z5128 u14 14) u78 78),Z941,Z941⟩,⟨(R Z1762 u106 106),(R Z5626 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2762,Z6416,Z2762,Z2762⟩,⟨Z3613,(R (R Z7567 u28 28) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5208,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z2133 u106 106),Z5788,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2921 113),Z6584,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3877,(R Z7836 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4383,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1396,(R Z5396 u103 103),Z1396,Z1396⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6030 u70 70) u71 71),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3101 u108 108),(R (R Z6834 u28 28) u68 68),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5076 u14 14) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1557 29),Z5522,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2615 113),Z6212,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3335,Z7252,Z3335,Z3335⟩⟩,⟨⟨Z984,(R (R (R Z5149 u14 14) u78 78) u103 103),Z984,Z984⟩,⟨Z1818,Z5669,Z1818,Z1818⟩,⟨Z2783,(R Z6456 u88 88),Z2783,Z2783⟩,⟨Z3645,(R (R Z7638 u28 28) u88 88),Z3645,Z3645⟩⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R Z5240 u106 106),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R Z2236 u108 108),(R (R Z5821 u103 103) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2965,Z6668,Z2965,Z2965⟩,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4526 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1452,Z5430,Z1452,Z1452⟩,⟨(R u113 Z2512 113),(R Z6078 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3183,(R Z6874 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1595 93),Z5556,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2663,Z6278,Z2663,Z2663⟩,⟨Z3465,(R Z7341 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z1019,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1019,Z1019⟩,⟨Z1871,Z5716,Z1871,Z1871⟩,⟨Z2822,(R Z6496 u28 28),Z2822,Z2822⟩,⟨Z3764,(R (R Z7687 u64 64) u88 88),Z3764,Z3764⟩⟩,⟨⟨(R Z1226 u8 8),(R Z5289 u103 103),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5846 u106 106),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2999,(R Z6700 u64 64),Z2999,Z2999⟩,(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4628 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),(R Z5456 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2529 49),(R (R Z6122 u71 71) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3259,(R Z7029 u70 70),Z3259,Z3259⟩⟩,⟨⟨Z908,(R (R Z5111 u14 14) u78 78),Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5593,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2682 49),Z6384,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3542,(R Z7508 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1998 u40 40),(R Z5768 u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6536,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,⟨Z3829,Z7735,Z3829,Z3829⟩⟩,⟨⟨(R Z1330 u28 28),(R Z5319 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2321 109),(R Z5950 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3033,(R Z6760 u68 68),Z3033,Z3033⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4346,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1376,Z5376,Z1376,Z1376⟩,⟨(R u45 Z2386 45),(R Z6006 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3079,(R (R Z6817 u64 64) u68 68),Z3079,Z3079⟩⟩,⟨⟨Z531,(R (R Z5064 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1509 29),(R Z5489 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2587 49),Z6184,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3308,(R Z7203 u88 88),Z3308,Z3308⟩⟩,⟨⟨Z960,(R (R Z5133 u14 14) u78 78),Z960,Z960⟩,⟨Z1786,(R Z5633 u106 106),Z1786,Z1786⟩,⟨Z2770,Z6432,Z2770,Z2770⟩,⟨Z3617,(R Z7575 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z1154,Z5217,Z1154,Z1154⟩,⟨(R u44 Z2152 44),(R Z5795 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2939 113),Z6592,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3882,Z7846,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4408,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1406,Z5403,Z1406,Z1406⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z6038 u70 70),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3105,(R Z6842 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5083 u14 14) u78 78),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1567 29),Z5532,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2628,Z6220,Z2628,Z2628⟩,⟨Z3353,(R Z7286 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z989,(R (R Z5153 u14 14) u78 78),Z989,Z989⟩,⟨(R u44 Z1826 44),(R Z5682 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2787,(R Z6472 u88 88),Z2787,Z2787⟩,⟨Z3675,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3675,Z3675⟩⟩,⟨⟨Z1202,Z5245,Z1202,Z1202⟩,⟨(R Z2240 u108 108),(R Z5828 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2976,Z6676,Z2976,Z2976⟩,(R (R Z4151 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4560 u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1462 u76 76),(R Z5435 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2516 113),(R Z6086 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3206,(R (R Z6882 u64 64) u68 68),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5099 u14 14) u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5563 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2668,Z6350,Z2668,Z2668⟩,⟨Z3495,(R Z7350 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z1037 u88 88),(R (R (R Z5171 u14 14) u78 78) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5733 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2835,(R Z6512 u28 28),Z2835,Z2835⟩,⟨Z3774,(R Z7693 u28 28),Z3774,Z3774⟩⟩,⟨⟨(R u93 Z1281 93),(R Z5296 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2299 45),Z5853,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3009,(R Z6708 u64 64),Z3009,Z3009⟩,Z4196⟩⟩,⟨⟨⟨(R u12 Z473 12),(R Z4660 u106 106),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1489 93),Z5464,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2549 113),(R Z6132 u71 71),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3291,(R (R Z7056 u71 71) u88 88),Z3291,Z3291⟩⟩,⟨⟨Z923,(R (R Z5115 u14 14) u78 78),Z923,Z923⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R u113 Z2719 113),Z6392,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3547,(R Z7512 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z1095,(R (R Z5187 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u104 Z2070 104),(R Z5772 u106 106),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2868,Z6552,Z2868,Z2868⟩,⟨Z3848,Z7754,Z3848,Z3848⟩⟩,⟨⟨Z1343,Z5323,Z1343,Z1343⟩,⟨(R u109 Z2325 109),(R (R Z5960 u68 68) u71 71),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3038,(R (R Z6768 u28 28) u68 68),Z3038,Z3038⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨Z35,Z4362,Z35,Z35⟩,⟨(R Z1383 u28 28),Z5380,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2397 45),(R Z6014 u68 68),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3085,(R (R Z6823 u68 68) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z555,(R (R Z5068 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1531 93),Z5499,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2591 49),(R Z6190 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3315,(R Z7216 u28 28),Z3315,Z3315⟩⟩,⟨⟨Z969,(R (R Z5137 u14 14) u78 78),Z969,Z969⟩,⟨Z1791,Z5644,Z1791,Z1791⟩,⟨Z2775,Z6440,Z2775,Z2775⟩,⟨Z3632,(R (R Z7587 u28 28) u64 64),Z3632,Z3632⟩⟩,⟨⟨Z1167,(R Z5227 u103 103),Z1167,Z1167⟩,⟨(R u44 Z2198 44),Z5807,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2949,(R Z6600 u64 64),Z2949,Z2949⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4420,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1412,Z5413,Z1412,Z1412⟩,⟨(R u49 Z2498 49),(R Z6052 u70 70),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6850 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5087 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z5545,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2650,(R Z6246 u88 88),Z2650,Z2650⟩,⟨Z3373,(R Z7320 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z995,(R (R (R Z5157 u14 14) u78 78) u103 103),Z995,Z995⟩,⟨(R u44 Z1833 44),(R Z5692 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2797,(R Z6480 u88 88),Z2797,Z2797⟩,⟨Z3726,(R Z7654 u88 88),Z3726,Z3726⟩⟩,⟨⟨Z1208,(R Z5269 u103 103),Z1208,Z1208⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5836 u103 103),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2987,Z6684,Z2987,Z2987⟩,(R (R (R Z4163 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z4578,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1468 29),Z5441,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2521 113),(R Z6094 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3211,(R Z6950 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5103 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,Z5573,Z1639,Z1639⟩,⟨Z2673,(R Z6358 u28 28),Z2673,Z2673⟩,⟨Z3505,(R Z7489 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R (R (R Z5175 u14 14) u78 78) u106 106),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1924,Z5747,Z1924,Z1924⟩,⟨(R Z2839 u103 103),(R Z6520 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3799,(R (R Z7704 u28 28) u64 64),Z3799,Z3799⟩⟩,⟨⟨(R u93 Z1299 93),Z5304,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2313 109),Z5859,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3020,(R (R Z6734 u68 68) u71 71),Z3020,Z3020⟩,Z4242⟩⟩,⟨⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4672 u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1493 93),Z5471,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2553 113),(R Z6148 u71 71),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3295,(R (R Z7094 u64 64) u71 71),Z3295,Z3295⟩⟩,⟨⟨Z928,(R (R (R Z5120 u14 14) u78 78) u106 106),Z928,Z928⟩,⟨Z1735,(R Z5610 u106 106),Z1735,Z1735⟩,⟨Z2736,(R Z6400 u64 64),Z2736,Z2736⟩,⟨Z3566,(R (R Z7521 u28 28) u64 64),Z3566,Z3566⟩⟩,⟨⟨Z1111,(R (R Z5191 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u104 (R u72 Z2074 72) 104),Z5777,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨(R u104 Z2874 104),Z6560,(R u104 Z2874 104),(R u104 Z2874 104)⟩,⟨Z3855,(R Z7765 u64 64),Z3855,Z3855⟩⟩,⟨⟨Z1348,Z5330,Z1348,Z1348⟩,⟨(R u45 Z2330 45),(R Z5974 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3045,(R (R Z6778 u64 64) u68 68),Z3045,Z3045⟩,Z4310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28069 ok28069)
