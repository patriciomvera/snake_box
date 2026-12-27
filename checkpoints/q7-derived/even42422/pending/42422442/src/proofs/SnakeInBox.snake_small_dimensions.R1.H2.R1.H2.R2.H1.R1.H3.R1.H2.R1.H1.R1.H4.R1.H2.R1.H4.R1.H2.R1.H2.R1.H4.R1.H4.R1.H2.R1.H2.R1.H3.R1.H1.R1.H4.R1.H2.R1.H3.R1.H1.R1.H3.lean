import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s25558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144031964036055126) (lf 57349) (lf 57349)) (node (lf 96218744414351) (lf 7084369478396991160372) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 1044926383417786406) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099734106302) (lf 891803991053746214) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 9887797121270128132100) (lf 918820091125661724) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 94905178124558540946620442) (lf 8265105220901695832128) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 106994141370981130044981282) (lf 1130537662458789992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342661)) (node (node (lf 963870385950048390) (lf 774711500119310376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 137999716253732) (lf 1630403) (lf 1630403)) (node (lf 1621353597059530792) (lf 76971183046668) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 810737553593761820)) (node (node (lf 96218610196615) (lf 9371756731943835041836) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551661581) (lf 1062934733740933134) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980549813) (lf 140753058824296) (lf 16980549813) (lf 16980549813)) (lf 819754099167117364))) (node (node (node (lf 1335443) (lf 7527028272577902870556) (lf 1335443) (lf 1335443)) (node (lf 1369121227842879528) (lf 9371864822732938641460) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1810587) (lf 138004279394352) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 9002902928456405270596) (lf 3514795) (lf 3514795))) (node (node (lf 43433863667727) (lf 7895963155152276619294) (lf 43433863667727) (lf 43433863667727)) (node (lf 9224227824150015983770) (lf 117661166649416) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 108861584375878) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 14832345237) (lf 7084369471799921393704) (lf 14832345237) (lf 14832345237)) (node (lf 7822338331541218279556) (lf 138004682309742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792478797) (lf 738668407435853838) (lf 68726792478797) (lf 68726792478797)) (lf 107212987547678)) (node (node (lf 7046766631) (lf 954857684640317484) (lf 7046766631) (lf 7046766631)) (node (lf 61028331806735) (lf 138004548190316) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114783975) (lf 107762206507076) (lf 17114783975) (lf 17114783975)) (lf 963870386754863158))) (node (node (node (lf 13221798021) (lf 6715398554930970476572) (lf 13221798021) (lf 13221798021)) (node (lf 846776247694688404) (lf 7527136373262611120182) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832803997) (lf 1130531062973005892) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 1153052359779008582) (lf 3227941) (lf 3227941))) (node (node (lf 1171593) (lf 9297969747952281223198) (lf 1171593) (lf 1171593)) (node (lf 16980091061) (lf 9372081008709192351820) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 1062940780652232742) (lf 15906676933) (lf 15906676933)) (lf 3244397)) (node (node (lf 1843393) (lf 9298059825442386935848) (lf 1843393) (lf 1843393)) (node (lf 1035945575395639430) (lf 85221546786828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298226494919463764140) (lf 1153030365788028942) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 963877533915988008)) (node (node (lf 11611234443) (lf 7527091332868290822190) (lf 11611234443) (lf 11611234443)) (node (lf 14295916691) (lf 138004548206700) (lf 14295916691) (lf 14295916691)) (node (lf 140753999134952) (lf 1153012775078117412) (lf 140753999134952) (lf 140753999134952)) (lf 1144019869408149568))) (node (node (node (lf 11342520455) (lf 98966515908636) (lf 11342520455) (lf 11342520455)) (node (lf 1107989974220161190) (lf 123157516910646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114603743) (lf 1130538759688732742) (lf 17114603743) (lf 17114603743)) (lf 3260721)) (node (node (lf 810733704834072708) (lf 116558836432926) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953575583) (lf 138552827412566) (lf 12953575583) (lf 12953575583)) (node (lf 6912794663) (lf 82473305341964) (lf 6912794663) (lf 6912794663)) (lf 3219847)) (node (node (lf 99517413499013) (lf 9298113868637915480104) (lf 99517413499013) (lf 99517413499013)) (node (lf 127556839325892) (lf 137998642561038) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577896691) (lf 882796796362391590) (lf 16577896691) (lf 16577896691)) (lf 94568939372588)) (node (node (lf 130303739076749) (lf 918829986730311726) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364884) (lf 1130531060825522212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1711436586065690684) (lf 9076689887159191650340) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 963882483530252364)))) (node (node (node (node (lf 548871) (lf 1135030262339436640) (lf 548871) (lf 548871)) (node (lf 131403384938639) (lf 9371765743541136310324) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272585) (lf 1071947981182058534) (lf 6510272585) (lf 6510272585)) (node (lf 17249067261) (lf 140748629082150) (lf 17249067261) (lf 17249067261))) (node (node (lf 112711552835723) (lf 1134992876326469660) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548443) (lf 138551351017536) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 1130534364192292972) (lf 1876163) (lf 1876163)) (lf 3293511)) (node (node (lf 237595) (lf 94569274638376) (lf 237595) (lf 237595)) (node (lf 46734412161093) (lf 16845439024) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241481) (lf 8707754992490189996044) (lf 15638241481) (lf 15638241481)) (lf 900827138327379996)) (node (node (lf 127004935774343) (lf 9371765739143089799212) (lf 127004935774343) (lf 127004935774343)) (node (lf 130306960629957) (lf 140754333843470) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664461525) (lf 90170020200484) (lf 139104664461525) (lf 139104664461525)) (lf 98966985883700))) (node (node (node (lf 2483134469) (lf 92369446043676) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 1135006070466002996) (lf 12148170899) (lf 12148170899)) (node (lf 1826971) (lf 138004682096688) (lf 1826971) (lf 1826971)) (node (lf 3211535) (lf 1062957271447371844) (lf 3211535) (lf 3211535))) (node (node (lf 9961593105864873598986) (lf 9371702681051725103134) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389140541) (lf 9371954905720602493000) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 108861718593606) (lf 7047258149) (lf 7047258149)) (lf 3490145)) (node (node (lf 10551960982613777399822) (lf 8264961092519480180776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 138005219180662) (lf 1630279) (lf 1630279)) (node (lf 13429720636300764741676) (lf 8560027918612425900046) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 774711505823563816)) (node (node (lf 7046832169) (lf 9298113870836938735660) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644899552838074382) (lf 17181925524) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781943) (lf 127553416003664) (lf 16577781943) (lf 16577781943)) (lf 900825489529700416))) (node (node (node (lf 4765048839) (lf 783712102304301084) (lf 4765048839) (lf 4765048839)) (node (lf 9002857884217955877012) (lf 900819986267308086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 1130534361507938372) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 140753326932048) (lf 3162407) (lf 3162407))) (node (node (lf 12013707411) (lf 100066161770526) (lf 12013707411) (lf 12013707411)) (node (lf 9298023808193998979228) (lf 14362001486) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15369543845) (lf 127552476479536) (lf 15369543845) (lf 15369543845)) (lf 3285391)) (node (node (lf 1351843) (lf 7896125290236420390952) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 891797947766325260) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503516619794991923246) (lf 10067542064) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 11275624488)) (node (node (lf 15771984011) (lf 100067235512366) (lf 15771984011) (lf 15771984011)) (node (lf 8929188018558074372242) (lf 17181925526) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17181868264) (lf 1044925280483147812) (lf 17181868264) (lf 17181868264)) (lf 954873085252239432))) (node (node (node (lf 13490266249) (lf 7896026204447548293148) (lf 13490266249) (lf 13490266249)) (node (lf 9076653868811560468630) (lf 7896107289032050409536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587295) (lf 138004279394384) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 9298122870339612098590) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 17114325175) (lf 9372081019704308629600) (lf 17114325175) (lf 17114325175)) (node (lf 15638257831) (lf 738672811656380428) (lf 15638257831) (lf 15638257831)) (lf 3506557)) (node (node (lf 8412526040113757855906) (lf 123156577386536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127556839325832) (lf 1130493675953225742) (lf 127556839325832) (lf 127556839325832)) (node (lf 9224480056519836713138) (lf 134150351650864) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1144008874291871788)) (node (node (lf 1062952877763674252) (lf 963865983540903982) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 1130534359360454692) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131196) (lf 1071946878650286116) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1144026468625399884)))) (node (node (node (node (lf 1335429) (lf 17047249022) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260750) (lf 7896107282434980642868) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 696393) (lf 140754334040102) (lf 696393) (lf 696393)) (node (lf 17249067201) (lf 1062958370958917680) (lf 17249067201) (lf 17249067201))) (node (node (lf 11611119757) (lf 9371900838335818137628) (lf 11611119757) (lf 11611119757)) (node (lf 1564827) (lf 112163608428616) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 1130538762373087342) (lf 1892547) (lf 1892547)) (lf 3408207)) (node (node (lf 1269907) (lf 7527055300772736909352) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 138001997955142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 738671712278970382) (lf 7449976939) (lf 7449976939)) (lf 1144021518205829148)) (node (node (lf 8486322021408760414342) (lf 7527172396562072010796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 990904631520952460) (lf 137999850569766) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298262528114529304756) (lf 1044925283570614308) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1008905283517022260))) (node (node (node (lf 10000343173) (lf 7379472334386467536924) (lf 10000343173) (lf 10000343173)) (node (lf 16308920467) (lf 8265105214304626065460) (lf 16308920467) (lf 16308920467)) (node (lf 2056395) (lf 138005219033136) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 8781695121958818873412) (lf 3473693) (lf 3473693))) (node (node (lf 10671480967) (lf 7084333437505344225310) (lf 10671480967) (lf 10671480967)) (node (lf 8389107757) (lf 13690847308) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 90169080938532) (lf 7852564549) (lf 7852564549)) (lf 3195235)) (node (node (lf 14966579351) (lf 8265006128515753967656) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 1130481581190922252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127590605) (lf 1153011674090078222) (lf 139104127590605) (lf 139104127590605)) (lf 810740302842593320)) (node (node (lf 128104447385737) (lf 9298167914032467279916) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395977) (lf 10403102768) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204310323415) (lf 747687701318516772) (lf 140204310323415) (lf 140204310323415)) (lf 954868685058244672))) (node (node (node (lf 13355786375) (lf 9297942725255005323292) (lf 13355786375) (lf 13355786375)) (node (lf 11437512784544503578662) (lf 9371846809433940754486) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338079) (lf 138001997496390) (lf 6510338079) (lf 6510338079)) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 9371810767442782191646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523358271) (lf 117661971955796) (lf 8523358271) (lf 8523358271)) (node (lf 7986815079) (lf 1044942874817134660) (lf 7986815079) (lf 7986815079)) (lf 3228021)) (node (node (lf 1351717) (lf 963862685006020648) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 1044920335097200652) (lf 5436416069) (lf 5436416069)) (node (lf 1144045712696983726) (lf 747687708029403172) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 878297596391964716)) (node (node (lf 59926672416805) (lf 7896071250339426730030) (lf 59926672416805) (lf 59926672416805)) (node (lf 117112149942421) (lf 137999715532836) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072827) (lf 7305793448880598712356) (lf 2072827) (lf 2072827)) (lf 13423370312))) (node (node (node (lf 9597722763) (lf 7822284264148849655836) (lf 9597722763) (lf 9597722763)) (node (lf 4362526761) (lf 112163071557696) (lf 4362526761) (lf 4362526761)) (node (lf 17248821469) (lf 138004682096720) (lf 17248821469) (lf 17248821469)) (lf 3506497)) (node (node (lf 118209782145171) (lf 138549069316126) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 85221547507724) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 7231862344203410636812) (lf 16577781959) (lf 16577781959)) (lf 3408255)) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 137998239137806) (lf 13758980235) (lf 13758980235)) (node (lf 13724904574675183108148) (lf 1044942875622441028) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 900827139535339566)) (node (node (lf 26941189349415) (lf 7896161322331974303790) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804653068487) (lf 91269867372582) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089087) (lf 8781695104366632828964) (lf 2089087) (lf 2089087)) (lf 1597518)))) (node (node (node (node (lf 1335431) (lf 8264852999531353325596) (lf 1335431) (lf 1335431)) (node (lf 35737416622125) (lf 9371846808334429126708) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827037) (lf 138001997414448) (lf 1827037) (lf 1827037)) (node (lf 1157564759124213952) (lf 1099008059235991600) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 112710479093893) (lf 138548935098396) (lf 112710479093893) (lf 112710479093893)) (node (lf 2056371) (lf 1144024264971239496) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 882783601417551886) (lf 1925283) (lf 1925283)) (lf 3244369)) (node (node (lf 156132597514252) (lf 7084360464600666636328) (lf 156132597514252) (lf 156132597514252)) (node (lf 125908377247941) (lf 138004279656552) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943819) (lf 82472901935118) (lf 16040943819) (lf 16040943819)) (lf 878300893987373086)) (node (node (lf 2751782949) (lf 7822338316140471222316) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472097415308) (lf 138001998053446) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13798700558169410289718) (lf 1071947980846514214) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 1144013272338382900))) (node (node (node (lf 11074117765) (lf 8264916049926136627228) (lf 11074117765) (lf 11074117765)) (node (lf 103915996881045) (lf 9298167918430513791028) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305037) (lf 1130512371275055172) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 1107994367903793222) (lf 3408159) (lf 3408159))) (node (node (lf 96217938911367) (lf 9297942726354516951070) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953559197) (lf 117661435084876) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 91268592304166) (lf 16443580645) (lf 16443580645)) (lf 3228009)) (node (node (lf 1581215) (lf 7822320299542938452008) (lf 1581215) (lf 1581215)) (node (lf 1035945575462789314) (lf 738675560435449868) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1135037413930598604) (lf 882783597659455502) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 918826693899681832)) (node (node (lf 127554691580040) (lf 7527082325669036064814) (lf 127554691580040) (lf 127554691580040)) (node (lf 1513262256791060552) (lf 10403102800) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17249001717) (lf 8560036937906308562980) (lf 17249001717) (lf 17249001717)) (lf 1008911880586788928))) (node (node (node (lf 11208417415) (lf 810733700068573212) (lf 11208417415) (lf 11208417415)) (node (lf 135802505322663) (lf 1135007169977630774) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523604047) (lf 1130533262130511942) (lf 8523604047) (lf 8523604047)) (lf 3506479)) (node (node (lf 99516339626117) (lf 112160789856286) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523341871) (lf 9372081013107238862932) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 127552476479568) (lf 7449927751) (lf 7449927751)) (lf 3277175)) (node (node (lf 99517413531813) (lf 1144006672785195048) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 1071941932861472780) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696983726) (lf 90169886244900) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 900814494413422636)) (node (node (lf 95119232770189) (lf 900815588220796974) (lf 95119232770189) (lf 95119232770189)) (node (lf 134705007206549) (lf 1130512369127571492) (lf 134705007206549) (lf 134705007206549)) (node (lf 2072701) (lf 891802891542118436) (lf 2072701) (lf 2072701)) (lf 1144024269602144328))) (node (node (node (lf 13624270987) (lf 900805692616146972) (lf 13624270987) (lf 13624270987)) (node (lf 532533) (lf 7896161332227578953792) (lf 532533) (lf 532533)) (node (lf 942181) (lf 17181925456) (lf 942181) (lf 942181)) (lf 3195205)) (node (node (lf 118209782145159) (lf 6641602578033813061672) (lf 118209782145159) (lf 118209782145159)) (node (lf 140750441922748) (lf 10403086472) (lf 140750441922748) (lf 140750441922748)) (node (lf 1908841) (lf 9002749775282748817420) (lf 1908841) (lf 1908841)) (lf 756694358065217564)) (node (node (lf 88859811084653856798556166) (lf 95669054717996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1130512367651176462) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104664576213) (lf 1044943975134068806) (lf 139104664576213) (lf 139104664576213)) (lf 107214061289518)) (node (node (lf 61026184060943) (lf 9298122879135705120814) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108007568553951430) (lf 891803996086911014) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457101795695841518534718) (lf 140748628820006) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 14228414548))))) (node (node (node (node (node (lf 90117) (lf 1144031966183538774) (lf 90117) (lf 90117)) (node (lf 131403384971431) (lf 7379517383576880857140) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 1130531060959739942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 1153030367398641702) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10537246859) (lf 112160655638556) (lf 10537246859) (lf 10537246859)) (node (lf 1564861) (lf 117660629778496) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 1130538761970434152) (lf 1892581) (lf 1892581)) (lf 3162439)) (node (node (lf 963870386419851398) (lf 7822194198753371848744) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1663171) (lf 91269868093478) (lf 1663171) (lf 1663171)) (node (lf 1621353596925313064) (lf 1098955282677366796) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 878300893853155356)) (node (node (lf 127005338443943) (lf 7379517379178834346028) (lf 127005338443943) (lf 127005338443943)) (node (lf 12248998395249496195084) (lf 1071941932995690510) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16443547861) (lf 1099008061383540844) (lf 16443547861) (lf 16443547861)) (lf 864790095440904244))) (node (node (node (lf 1597587) (lf 756690504540028956) (lf 1597587) (lf 1597587)) (node (lf 1369129474381430824) (lf 954862082686828596) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1827027) (lf 129752774836272) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 9076689904751377694788) (lf 3547567) (lf 3547567))) (node (node (lf 9961448981879698046982) (lf 8264898036627138740254) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548349) (lf 9298122893429356281928) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 9933226064) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 7379517376979811090472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412634141899923931268) (lf 134150821576820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792478765) (lf 7231862345302922264590) (lf 68726792478765) (lf 68726792478765)) (lf 10940039198)) (node (node (lf 3288670245) (lf 11543363628) (lf 3288670245) (lf 3288670245)) (node (lf 61028197523471) (lf 138004682408046) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114783959) (lf 140750642921540) (lf 17114783959) (lf 17114783959)) (lf 12215148598))) (node (node (node (lf 1105927) (lf 7084333436405832597532) (lf 1105927) (lf 1105927)) (node (lf 1098981675319574692) (lf 7896071254737473241142) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980353229) (lf 1062957274601717828) (lf 16980353229) (lf 16980353229)) (node (lf 3260709) (lf 1153055658313941062) (lf 3260709) (lf 3260709))) (node (node (lf 1155209) (lf 9371756724247253647390) (lf 1155209) (lf 1155209)) (node (lf 12684992669) (lf 14227767374) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 140748629540902) (lf 15906676901) (lf 15906676901)) (lf 3309933)) (node (node (lf 123158188507292) (lf 9371846801737359360040) (lf 123158188507292) (lf 123158188507292)) (node (lf 1646665) (lf 137998104920076) (lf 1646665) (lf 1646665)) (node (lf 1135037413527748780) (lf 1044913185855504398) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 1008898686447255592)) (node (node (lf 15772000427) (lf 819750794927980590) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 138004682424430) (lf 16309215443) (lf 16309215443)) (node (lf 17181884660) (lf 882795691481890852) (lf 17181884660) (lf 17181884660)) (lf 1144021520621748288))) (node (node (node (lf 13490004103) (lf 9371756723147742019612) (lf 13490004103) (lf 13490004103)) (node (lf 1107989974220161174) (lf 138550679928886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321375) (lf 140750777180230) (lf 15101321375) (lf 15101321375)) (lf 3309873)) (node (node (lf 954848892909928580) (lf 9371900839435329765406) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17114341567) (lf 139652339056726) (lf 17114341567) (lf 17114341567)) (node (lf 16040927463) (lf 738671712144752652) (lf 16040927463) (lf 16040927463)) (lf 3375485)) (node (node (lf 125906229502117) (lf 8265105207707556298792) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514207752328) (lf 85222218645518) (lf 110514207752328) (lf 110514207752328)) (node (lf 16443662547) (lf 91269397872678) (lf 16443662547) (lf 16443662547)) (lf 107213927071788)) (node (node (lf 846771849111306380) (lf 7822338317239982850094) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098995421161226388) (lf 1062939682415673380) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224719085) (lf 1153030367264423972) (lf 141304224719085) (lf 141304224719085)) (lf 13691543628)))) (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (node (lf 855780147877691534) (lf 7896071253637961613364) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 794711) (lf 1130534359494672422) (lf 794711) (lf 794711)) (node (lf 141304359002337) (lf 1153049059096592422) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10537246853) (lf 1144000075715428380) (lf 10537246853) (lf 10537246853)) (node (lf 2056381) (lf 139650862661696) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 1130537662727225452) (lf 1876131) (lf 1876131)) (lf 3342663)) (node (node (lf 253979) (lf 9371720700947792756776) (lf 253979) (lf 253979)) (node (lf 97926681115943860034904130) (lf 107762542510148) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241449) (lf 1153030365653811212) (lf 15638241449) (lf 15638241449)) (lf 10940022812)) (node (node (lf 100617059360903) (lf 7379562415175108132908) (lf 100617059360903) (lf 100617059360903)) (node (lf 121509793800333) (lf 10403102868) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664461493) (lf 882795696984981540) (lf 139104664461493) (lf 139104664461493)) (lf 954862087988478004))) (node (node (node (lf 4630618117) (lf 9297915703657241051164) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 1144013269854961716) (lf 16308936883) (lf 16308936883)) (node (lf 1728715) (lf 134150821412912) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 1098986069003206724) (lf 3244303) (lf 3244303))) (node (node (lf 9961593105864873598982) (lf 6715389548831227346974) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094074909) (lf 138551887888456) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 10067443792) (lf 7852630117) (lf 7852630117)) (lf 3514795)) (node (node (lf 10551960982613777399822) (lf 100066832859176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217821735768226848834) (lf 17181139080) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104127639757) (lf 8781388847497343172622) (lf 139104127639757) (lf 139104127639757)) (lf 878296496611885096)) (node (node (lf 92919941079177) (lf 9371900847131911159852) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523156041) (lf 137999716368420) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577650871) (lf 130851950936144) (lf 16577650871) (lf 16577650871)) (lf 900827140743299136))) (node (node (node (lf 9597689991) (lf 7822203199355556839452) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675319459988) (lf 7896107283534492270646) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510338135) (lf 1130538759554515012) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 1108016358136594512) (lf 3211559) (lf 3211559))) (node (node (lf 14161191059) (lf 864777995108745246) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 15033172046) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 17180983344) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309935)) (node (node (lf 1368227) (lf 8265060171711282511912) (lf 1368227) (lf 1368227)) (node (lf 5436416071) (lf 1130512367516958732) (lf 5436416071) (lf 5436416071)) (node (lf 140203773485231) (lf 107762207064132) (lf 140203773485231) (lf 140203773485231)) (lf 13087604776)) (node (node (lf 8633859947400709554314) (lf 7527136368864564609070) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 747687708499165220) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1062939679261065252) (lf 2056315) (lf 2056315)) (lf 963880282359513160))) (node (node (node (lf 900812293645844612) (lf 100066027552796) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362526773) (lf 109964048269376) (lf 4362526773) (lf 4362526773)) (node (lf 1843297) (lf 129752774836304) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 954862087519248516) (lf 9371909846634584522782) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819226783) (lf 139654889193596) (lf 12819226783) (lf 12819226783)) (node (lf 16577847527) (lf 140747555831820) (lf 16577847527) (lf 16577847527)) (lf 3539325)) (node (node (lf 8412490009117514285188) (lf 9298167911833444024360) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127556839309448) (lf 747682759824424974) (lf 127556839309448) (lf 127556839309448)) (node (lf 2007157) (lf 17181081648) (lf 2007157) (lf 2007157)) (lf 810743601377476654)) (node (node (lf 8707709974640019669132) (lf 11677581358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7986667591) (lf 1130537657895387172) (lf 7986667591) (lf 7986667591)) (node (lf 9445872513900345000124) (lf 1098968476817162276) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 117658683621454)))) (node (node (node (node (lf 1597573) (lf 6420178592157042720796) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 8265042163909842763828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794697) (lf 107762541953072) (lf 794697) (lf 794697)) (node (lf 17249050849) (lf 140750776483888) (lf 17249050849) (lf 17249050849))) (node (node (lf 13758603405) (lf 117658213859356) (lf 13758603405) (lf 13758603405)) (node (lf 2056383) (lf 963880277192065096) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 140754334629998) (lf 1892515) (lf 1892515)) (lf 3457359)) (node (node (lf 1269899) (lf 783718699374067752) (lf 1269899) (lf 1269899)) (node (lf 117111747322053) (lf 10402988112) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040960235) (lf 140747421630478) (lf 16040960235) (lf 16040960235)) (lf 756694358199435294)) (node (node (lf 8486322024707295297670) (lf 900814488709169196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062962225558880396) (lf 10403086384) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 91269531828262) (lf 2023543) (lf 2023543)) (lf 12080930868))) (node (node (node (lf 11074084997) (lf 774704903049543708) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (node (lf 1663131) (lf 17181138992) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 1044943972181082182) (lf 3490077) (lf 3490077))) (node (node (lf 11745222791) (lf 7379481342685233922078) (lf 11745222791) (lf 11745222791)) (node (lf 8389107741) (lf 1135019264605536332) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 1044925282631090212) (lf 7852564517) (lf 7852564517)) (lf 3342691)) (node (node (lf 122606218043535) (lf 105564391079976) (lf 122606218043535) (lf 122606218043535)) (node (lf 127008023060679) (lf 85222084411404) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590573) (lf 1153012773601722382) (lf 139104127590573) (lf 139104127590573)) (lf 819747502097350696)) (node (node (lf 92919873962120) (lf 138550008840236) (lf 92919873962120) (lf 92919873962120)) (node (lf 12396644407632502292552) (lf 16845553712) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140204310192311) (lf 7231871364596804927524) (lf 140204310192311) (lf 140204310192311)) (lf 954870336271843392))) (node (node (node (lf 10134610055) (lf 9371729701549977747484) (lf 10134610055) (lf 10134610055)) (node (lf 100617327796375) (lf 112162400469046) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376054863) (lf 1044943975603830854) (lf 6376054863) (lf 6376054863)) (lf 3326247)) (node (node (lf 99516339626131) (lf 8265042151815214858270) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309023) (lf 123159530176596) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 108860778610758) (lf 7047274567) (lf 7047274567)) (lf 3277173)) (node (node (lf 88255274414894044227608610) (lf 1008898681950814248) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874309) (lf 1130531059214909452) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407344877742) (lf 90169885982756) (lf 131407344877742) (lf 131407344877742)) (lf 810742501865848876)) (node (node (lf 59926672416781) (lf 105564793733166) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704470319253) (lf 882795697320525860) (lf 134704470319253) (lf 134704470319253)) (node (lf 2089211) (lf 882795692287361060) (lf 2089211) (lf 2089211)) (lf 1135017068199903304))) (node (node (node (lf 11476770955) (lf 7896071240443822080028) (lf 11476770955) (lf 11476770955)) (node (lf 532535) (lf 963875879145553984) (lf 532535) (lf 532535)) (node (lf 140752589668572) (lf 138005084799056) (lf 140752589668572) (lf 140752589668572)) (lf 3522881)) (node (node (lf 100615985488007) (lf 139648580960286) (lf 100615985488007) (lf 100615985488007)) (node (lf 1441187619047702576) (lf 137998105640972) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781927) (lf 7305649320498383061004) (lf 16577781927) (lf 16577781927)) (lf 3441023)) (node (node (lf 30239724199943) (lf 9372080988917983051816) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772246155) (lf 882790748645785614) (lf 15772246155) (lf 15772246155)) (node (lf 16980549875) (lf 1062957274131955780) (lf 16980549875) (lf 16980549875)) (lf 918829992434565166)) (node (node (lf 34637904994343) (lf 116559910174766) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609976533143) (lf 137999849750566) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529118) (lf 9076843009546522525732) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 139651063988302)))) (node (node (node (node (lf 1597575) (lf 86871887822876) (lf 1597575) (lf 1597575)) (node (lf 35737416622121) (lf 918833285265195060) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810643) (lf 10402529328) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 140753461166128) (lf 3187075) (lf 3187075))) (node (node (lf 112711552966797) (lf 139648446742556) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400987) (lf 7896161336625625464904) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 10067542152) (lf 1990851) (lf 1990851)) (lf 3293521)) (node (node (lf 156134677913626) (lf 7379508369780556333096) (lf 156134677913626) (lf 156134677913626)) (node (lf 117111747289221) (lf 129752775065708) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943787) (lf 1071939184216621070) (lf 16040943787) (lf 16040943787)) (lf 864780749256523806)) (node (node (lf 57727112241189) (lf 112161729380396) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139655) (lf 16845537360) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114783987) (lf 130851950936112) (lf 17114783987) (lf 17114783987)) (lf 1144021519816441908))) (node (node (node (lf 13221601413) (lf 94568469331996) (lf 13221601413) (lf 13221601413)) (node (lf 134702859460773) (lf 9371954894725486215220) (lf 134702859460773) (lf 134702859460773)) (node (lf 16980386013) (lf 107762542051396) (lf 16980386013) (lf 16980386013)) (node (lf 3490079) (lf 140750776565830) (lf 3490079) (lf 3490079))) (node (node (lf 783713206178758790) (lf 7896017198347805163550) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16980123837) (lf 123158993305676) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 882796795557085222) (lf 15638241477) (lf 15638241477)) (lf 3309929)) (node (node (lf 1843359) (lf 7896107275837910876200) (lf 1843359) (lf 1843359)) (node (lf 963880284776317062) (lf 1130493675819008012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1135037413930598572) (lf 8560172033800502018062) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 918841537642201128)) (node (node (lf 127554691563656) (lf 7896017207143898185774) (lf 127554691563656) (lf 127554691563656)) (node (lf 5839167571) (lf 16845553744) (lf 5839167571) (lf 5839167571)) (node (lf 16577896681) (lf 8707610890496253411364) (lf 16577896681) (lf 16577896681)) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 7822230220953321111580) (lf 13355901063) (lf 13355901063)) (node (lf 135802505322647) (lf 1144014369366589494) (lf 135802505322647) (lf 135802505322647)) (node (lf 6375989279) (lf 1071965573368102982) (lf 6375989279) (lf 6375989279)) (lf 3178801)) (node (node (lf 117108525670533) (lf 963857187447881758) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523341855) (lf 123159664394326) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 17180983376) (lf 7449927719) (lf 7449927719)) (lf 3342711)) (node (node (lf 95119098552453) (lf 7896161319033439420456) (lf 95119098552453) (lf 95119098552453)) (node (lf 110514274869385) (lf 1130534357749841932) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990771) (lf 1044925283436396580) (lf 1990771) (lf 1990771)) (lf 900827139401121836)) (node (node (lf 130303739125925) (lf 7896107279136445759534) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704470204565) (lf 90170356006948) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436586065756268) (lf 8560181053094384680996) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 112161125417036))) (node (node (node (lf 7453250302387237781643) (lf 8265042150715703230492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 434217) (lf 8265096213702441074752) (lf 434217) (lf 434217)) (node (lf 876647) (lf 1062977065811017832) (lf 876647) (lf 876647)) (lf 3227973)) (node (node (lf 819742003734659206) (lf 6715389554328785485864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 565315) (lf 10403102856) (lf 565315) (lf 565315)) (node (lf 1621353597059760200) (lf 9076536751577721241612) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 878294296783290396)) (node (node (lf 88859811120682653817520134) (lf 7379508371979579588652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162629) (lf 85221681266702) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664576181) (lf 140750777122886) (lf 139104664576181) (lf 139104664576181)) (lf 963865988708352046)) (node (node (lf 61026049777679) (lf 123156980039726) (lf 61026049777679) (lf 61026049777679)) (node (lf 999917328870719638) (lf 1130512369261789222) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304358953199) (lf 7305793449980110340134) (lf 141304358953199) (lf 141304358953199)) (lf 14228676692))))) (node (node (node (node (node (lf 286725) (lf 15033720928) (lf 286725) (lf 286725)) (node (lf 105015105872015) (lf 7896026217641687826484) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167561) (lf 1062940781927301158) (lf 5839167561) (lf 5839167561)) (node (lf 9445881521099197104318) (lf 1044926379995037734) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11610988683) (lf 9371864809538799108124) (lf 11610988683) (lf 11610988683)) (node (lf 1548467) (lf 9371909865326282195008) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 140754334580840) (lf 1925349) (lf 1925349)) (lf 3211591)) (node (node (lf 7896026205551422750854) (lf 7895981175048344272936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1728707) (lf 137999850471462) (lf 1728707) (lf 1728707)) (node (lf 15638257865) (lf 140746883989516) (lf 15638257865) (lf 15638257865)) (lf 864780749122306076)) (node (node (lf 100616656707719) (lf 7896026213243641315372) (lf 100616656707719) (lf 100616656707719)) (node (lf 130305886871749) (lf 1130534357884059662) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547829) (lf 140753864130676) (lf 16443547829) (lf 16443547829)) (lf 900818886352863267))) (node (node (node (lf 7158066364012550996100) (lf 7895963154052764991516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7717969971) (lf 963869282075787316) (lf 7717969971) (lf 7717969971)) (node (lf 1827019) (lf 138004547862576) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 1153030369411907652) (lf 3244301) (lf 3244301))) (node (node (lf 9961593097067773902854) (lf 92369580261406) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362575917) (lf 9371909869724328706120) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 17181081736) (lf 7852597349) (lf 7852597349)) (lf 3375457)) (node (node (lf 1302559) (lf 7527091329569755938856) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 138005084962932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792233005) (lf 7305649321597894688782) (lf 68726792233005) (lf 68726792233005)) (lf 13087522846)) (node (node (lf 57727649128485) (lf 1135001672419491884) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465414) (lf 138005085061236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114783927) (lf 108861718134854) (lf 17114783927) (lf 17114783927)) (lf 13087719478))) (node (node (node (lf 2617368583) (lf 7379481341585722294300) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675319574676) (lf 8265006136212335362102) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832738461) (lf 1130533261996294212) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 1071984262045827152) (lf 3309861) (lf 3309861))) (node (node (lf 9530605704) (lf 819741998834958366) (lf 9530605704) (lf 9530605704)) (node (lf 16980091053) (lf 1135023662652096590) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 107761266884656) (lf 16443547845) (lf 16443547845)) (lf 3162479)) (node (node (lf 303139) (lf 918826688195428392) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 882790748511567884) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 1153052356020912142) (lf 1957999) (lf 1957999)) (lf 1008913530189774888)) (node (node (lf 11745452171) (lf 7822239238048180518958) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 138005085077620) (lf 14430134419) (lf 14430134419)) (node (lf 16510779624) (lf 891802890870849572) (lf 16510779624) (lf 16510779624)) (lf 918844288233209928))) (node (node (node (lf 11342520453) (lf 7084369465202851627036) (lf 11342520453) (lf 11342520453)) (node (lf 1107986125593821334) (lf 139650191573046) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114587351) (lf 140754334302278) (lf 17114587351) (lf 17114587351)) (lf 3424567)) (node (node (lf 954862087519248530) (lf 8265105202209998159902) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819292335) (lf 138553498501216) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 882786900220870668) (lf 16577798375) (lf 16577798375)) (lf 3391869)) (node (node (lf 125906229436549) (lf 117659019165736) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044945627757707400) (lf 137998776778766) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577880275) (lf 107762072191024) (lf 16577880275) (lf 16577880275)) (lf 11544059948)) (node (node (lf 1062952877763674276) (lf 112161863598126) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002017000365523092) (lf 1130533259848810532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224653501) (lf 1044925280483409956) (lf 141304224653501) (lf 141304224653501)) (lf 13691805772)))) (node (node (node (node (lf 1138821) (lf 16913031292) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260774) (lf 105565196386356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 712777) (lf 1130537658029604902) (lf 712777) (lf 712777)) (node (lf 141304359002305) (lf 1153052357631524902) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11610988677) (lf 116558702215196) (lf 11610988677) (lf 11610988677)) (node (lf 1564851) (lf 9372081002112122585152) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 140754334613612) (lf 1925351) (lf 1925351)) (lf 3457357)) (node (node (lf 1286299) (lf 6715398561528040243240) (lf 1286299) (lf 1286299)) (node (lf 97926090784102505085681668) (lf 138001863737412) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638012073) (lf 1062926485121794060) (lf 15638012073) (lf 15638012073)) (lf 13087506460)) (node (node (lf 127005875364007) (lf 7822284272944942678060) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886822541) (lf 16845553812) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664330421) (lf 891802896239738916) (lf 139104664330421) (lf 139104664330421)) (lf 963869287243235380))) (node (node (node (lf 4630814725) (lf 9371702679952213475356) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 116560312827956) (lf 12282388627) (lf 12282388627)) (node (lf 2056403) (lf 138005084799024) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 1107993268392165444) (lf 3375389) (lf 3375389))) (node (node (lf 10671480971) (lf 7895981169550786134046) (lf 10671480971) (lf 10671480971)) (node (lf 8389107765) (lf 139651399532616) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 17181098120) (lf 7315693637) (lf 7315693637)) (lf 3539297)) (node (node (lf 10671546511) (lf 7527136365566029725736) (lf 10671546511) (lf 10671546511)) (node (lf 98530627489893313900199942) (lf 17181925512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127639725) (lf 9002749776382260445198) (lf 139104127639725) (lf 139104127639725)) (lf 783718705078321192)) (node (node (lf 128104447402149) (lf 117659287601196) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412365) (lf 91269868208166) (lf 53331750412365) (lf 53331750412365)) (node (lf 140204310421687) (lf 17181098064) (lf 140204310421687) (lf 140204310421687)) (lf 918839888039215168))) (node (node (node (lf 10134560903) (lf 7895990175650529263644) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 6510338127) (lf 140754334285892) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 140753461166160) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 7896071241543333707806) (lf 12013723795) (lf 12013723795)) (node (lf 4362592303) (lf 16912449614) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 891820487486259268) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 1400995) (lf 112161460944936) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 85221547048972) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773452463) (lf 10067542096) (lf 140203773452463) (lf 140203773452463)) (lf 1134999476013858856)) (node (node (lf 1417261) (lf 864786791201767470) (lf 1417261) (lf 1417261)) (node (lf 7852433477) (lf 1130494776941264932) (lf 7852433477) (lf 7852433477)) (node (lf 1024123) (lf 1098968476816900132) (lf 1024123) (lf 1024123)) (lf 963880284506996808))) (node (node (node (lf 1138699) (lf 9371765730346996776988) (lf 1138699) (lf 1138699)) (node (lf 3691421737) (lf 9371846814931498893376) (lf 3691421737) (lf 3691421737)) (node (lf 193520556818512) (lf 138004547862608) (lf 193520556818512) (lf 193520556818512)) (lf 3408193)) (node (node (lf 100615985488019) (lf 123155906297886) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325167) (lf 129752774959212) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 6125057699778824273932) (lf 16040911047) (lf 16040911047)) (lf 3359103)) (node (node (lf 8412526037914533249156) (lf 9371954888128416448552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 1130494775464869902) (lf 5302231115) (lf 5302231115)) (node (lf 68727329415221) (lf 891820488291565636) (lf 68727329415221) (lf 68727329415221)) (lf 819750800632234030)) (node (node (lf 1062952877763625100) (lf 1135002771931119662) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804116164807) (lf 1130538757407031332) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513899808129212) (lf 1107975676206120996) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 117660831105102)))) (node (node (node (node (lf 1138823) (lf 7379409283991684235292) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 109963242962996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549291054145634376) (lf 138001863180336) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17249050817) (lf 129749620490288) (lf 17249050817) (lf 17249050817))) (node (node (lf 13758734477) (lf 9298122869240100470812) (lf 13758734477) (lf 13758734477)) (node (lf 1466539) (lf 1008916274136858696) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 1130538762775740532) (lf 1990891) (lf 1990891)) (lf 3178833)) (node (node (lf 1286173) (lf 95668786282536) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 16845439056) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726091) (lf 738672811790598158) (lf 15906726091) (lf 15906726091)) (lf 878296495940796446)) (node (node (lf 1384489) (lf 9371846803936382615596) (lf 1384489) (lf 1384489)) (node (lf 1062970472097464460) (lf 16845537328) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 65428660084791) (lf 882796796496609318) (lf 65428660084791) (lf 65428660084791)) (lf 13087703092))) (node (node (node (lf 13221568645) (lf 7822194192156302082076) (lf 13221568645) (lf 13221568645)) (node (lf 7852171301) (lf 9371909858729212428340) (lf 7852171301) (lf 7852171301)) (node (lf 9224371956932425629850) (lf 17181925424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 1071965570347958342) (lf 3522845) (lf 3522845))) (node (node (lf 11745353871) (lf 7822203200455068467230) (lf 11745353871) (lf 11745353871)) (node (lf 12953559221) (lf 1144026463994495052) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1062939681140604964) (lf 6778560549) (lf 6778560549)) (lf 3178857)) (node (node (lf 8191210140077751713934) (lf 7527172394363048755240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 118210990497927) (lf 137998642544652) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307497500845) (lf 140747018207246) (lf 130307497500845) (lf 130307497500845)) (lf 900812295390167080)) (node (node (lf 127554691580068) (lf 139649520484396) (lf 127554691580068) (lf 127554691580068)) (node (lf 1513254010252525640) (lf 138001863852100) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 135805189939383) (lf 7305658340891777351716) (lf 135805189939383) (lf 135805189939383)) (lf 963875884313002048))) (node (node (node (lf 11208351879) (lf 6715425576528734748700) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 963870381587415094) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523604055) (lf 1130531063107223622) (lf 8523604055) (lf 8523604055)) (lf 3457325)) (node (node (lf 117108525670547) (lf 109961766567966) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523341879) (lf 138552693194836) (lf 8523341879) (lf 8523341879)) (node (lf 7047274535) (lf 1044943974328762438) (lf 7047274535) (lf 7047274535)) (lf 3162487)) (node (node (lf 88255274378863047984037892) (lf 11274928168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028805) (lf 1062934733606715404) (lf 7047028805) (lf 7047028805)) (node (lf 139654017663150) (lf 882795696850763812) (lf 139654017663150) (lf 139654017663150)) (lf 819749701120606252)) (node (node (lf 59926403915789) (lf 9298023799943902789678) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206597) (lf 1130511269615927332) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056435) (lf 8560172045895129923620) (lf 2056435) (lf 2056435)) (lf 1135017070347386952))) (node (node (node (lf 13624254603) (lf 105563585773596) (lf 13624254603) (lf 13624254603)) (node (lf 450601) (lf 12885540928) (lf 450601) (lf 450601)) (node (lf 843877) (lf 138005219033168) (lf 843877) (lf 843877)) (lf 3547567)) (node (node (lf 118208171532423) (lf 9372080983420424912926) (lf 118208171532423) (lf 118208171532423)) (node (lf 17248559295) (lf 85221681725454) (lf 17248559295) (lf 17248559295)) (node (lf 15503777959) (lf 738667310071709708) (lf 15503777959) (lf 15503777959)) (lf 3473791)) (node (node (lf 88858040197222780681601030) (lf 7379481350381815316524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053954476615417994) (lf 1130511268139532302) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443662549) (lf 140750642905156) (lf 16443662549) (lf 16443662549)) (lf 918841538044854318)) (node (node (lf 26941189316623) (lf 9371900848231422787630) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804653068439) (lf 882796796832153638) (lf 135804653068439) (lf 135804653068439)) (node (lf 14093884496544902398014) (lf 1153049058962374692) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1008922875703066708)))) (node (node (node (node (lf 1204363) (lf 9371657643955939688476) (lf 1204363) (lf 1204363)) (node (lf 35737416605737) (lf 8265060178308352278580) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810635) (lf 16844980272) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 891820483728162884) (lf 3350935) (lf 3350935))) (node (node (lf 7527046286980775231620) (lf 9372080982320913285148) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2056363) (lf 8265096218100487585864) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 9933226032) (lf 1990819) (lf 1990819)) (lf 3277145)) (node (node (lf 10537312397) (lf 7822230227550390878248) (lf 10537312397) (lf 10537312397)) (node (lf 125907840311429) (lf 138004548092012) (lf 125907840311429) (lf 125907840311429)) (node (lf 9224444023324234301610) (lf 140747555848206) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 878307491057238046)) (node (node (lf 3288670247) (lf 9298077842039919706156) (lf 3288670247) (lf 3288670247)) (node (lf 61028331806791) (lf 127553751908456) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880279) (lf 135249997512752) (lf 16577880279) (lf 16577880279)) (lf 864791194952532022))) (node (node (node (lf 11074183301) (lf 9297933718055750565916) (lf 11074183301) (lf 11074183301)) (node (lf 134702859460757) (lf 138550545711156) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832804045) (lf 138001863278660) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 8781695123058330501190) (lf 3178789) (lf 3178789))) (node (node (lf 9597722761) (lf 8264952079822667284510) (lf 9597722761) (lf 9597722761)) (node (lf 12685058221) (lf 138552156323916) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 91268592566310) (lf 15638241445) (lf 15638241445)) (lf 3342697)) (node (node (lf 1581213) (lf 8265042157312772997160) (lf 1581213) (lf 1581213)) (node (lf 1035937878814244998) (lf 747682759690207244) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1067481769849749676) (lf 891790796914212878) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107213658636328)) (node (node (lf 3154485291) (lf 98967723868206) (lf 3154485291) (lf 3154485291)) (node (lf 14430150867) (lf 127553751924840) (lf 14430150867) (lf 14430150867)) (node (lf 17249001705) (lf 8781397866791225835556) (lf 17249001705) (lf 17249001705)) (lf 13087801408))) (node (node (node (lf 13356032135) (lf 7896017197248293535772) (lf 13356032135) (lf 13356032135)) (node (lf 135801968320663) (lf 116560447045686) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523603999) (lf 1130534361642156102) (lf 8523603999) (lf 8523603999)) (lf 3211569)) (node (node (lf 117110136348821) (lf 10603839518) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953575607) (lf 9298167937122211463254) (lf 12953575607) (lf 12953575607)) (node (lf 7986798663) (lf 140753058725992) (lf 7986798663) (lf 7986798663)) (lf 3449251)) (node (node (lf 99517145063557) (lf 8265096200508301541416) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595147913) (lf 1130537656284774412) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986913395) (lf 1062939681945911332) (lf 7986913395) (lf 7986913395)) (lf 918828892922937388)) (node (node (lf 103915460010125) (lf 109962840309806) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364932) (lf 137999715794980) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14020088513050675347516) (lf 8707755005684329529380) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 112163272900684))) (node (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (node (lf 532521) (lf 116561118134336) (lf 532521) (lf 532521)) (node (lf 942183) (lf 1130533264412213352) (lf 942183) (lf 942183)) (lf 3260741)) (node (node (lf 963857191810515078) (lf 7379472340983537303592) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 581699) (lf 16845553800) (lf 581699) (lf 581699)) (node (lf 13282128667113555558440) (lf 1153011673955860492) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 783715955829489692)) (node (node (lf 88859811120685952352403462) (lf 8264952087519248678956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 1044920335231418382) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980549861) (lf 127553281785936) (lf 16980549861) (lf 16980549861)) (lf 11678277678)) (node (node (lf 91277957943850287122169894) (lf 138550143057966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108007568553951382) (lf 91269867634726) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304358887615) (lf 882796791798988838) (lf 141304358887615) (lf 141304358887615)) (lf 14362632278))))) (node (node (node (node (node (lf 90119) (lf 15033983072) (lf 90119) (lf 90119)) (node (lf 131404458746023) (lf 100067638165556) (lf 131404458746023) (lf 131404458746023)) (node (lf 712789) (lf 1130533259983028262) (lf 712789) (lf 712789)) (node (lf 9408965512754617893054) (lf 1071947978161913894) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13758472331) (lf 10469621788) (lf 13758472331) (lf 13758472331)) (node (lf 1548459) (lf 123158187999296) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 1071986464089030764) (lf 1990885) (lf 1990885)) (lf 3227975)) (node (node (lf 1269787) (lf 8264916056523206393896) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 10402988080) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 8560172032700990390284) (lf 15638257833) (lf 15638257833)) (lf 878307490923020316)) (node (node (lf 127005875314855) (lf 100067101294636) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713566560397) (lf 1130538755930636302) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443416757) (lf 747687708163620900) (lf 16443416757) (lf 16443416757)) (lf 900827139937992756))) (node (node (node (lf 1089541) (lf 8264898035527627112476) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 12080234548) (lf 12282405043) (lf 12282405043)) (node (lf 2056415) (lf 130852286480432) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 1044942872669454404) (lf 3162383) (lf 3162383))) (node (node (lf 9961593105863866925062) (lf 9297915704756752678942) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362575901) (lf 9298167929425630068808) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 107762206965828) (lf 7047258181) (lf 7047258181)) (lf 3408225)) (node (node (lf 1288081174635470874) (lf 819747496393097256) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 8412670172895966150788) (lf 135250333204598) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13429788191944845590572) (lf 738668409583337486) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 1144021518340046878)) (node (node (lf 7046766629) (lf 116559775957036) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465358) (lf 138005219278966) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781975) (lf 140750777139270) (lf 16577781975) (lf 16577781975)) (lf 1144014371850010678))) (node (node (node (lf 4764852231) (lf 7527055294175667142684) (lf 4764852231) (lf 4764852231)) (node (lf 1098977826827436180) (lf 105565330604086) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353181) (lf 1071964473856475204) (lf 16980353181) (lf 16980353181)) (node (lf 3326245) (lf 1099008059235991632) (lf 3326245) (lf 3326245))) (node (node (lf 10134659219) (lf 8264961087021922041886) (lf 10134659219) (lf 10134659219)) (node (lf 16980091037) (lf 1144030862041055310) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 108860778528816) (lf 16443547813) (lf 16443547813)) (lf 3244399)) (node (node (lf 319523) (lf 7822338313941447966760) (lf 319523) (lf 319523)) (node (lf 4899528773) (lf 1130511268005314572) (lf 4899528773) (lf 4899528773)) (node (lf 69826438094895) (lf 91269532647462) (lf 69826438094895) (lf 69826438094895)) (lf 11274616867)) (node (node (lf 15772016811) (lf 7896026214343152943150) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 138005219295350) (lf 16309182611) (lf 16309182611)) (node (lf 17181884648) (lf 90165322580004) (lf 17181884648) (lf 17181884648)) (lf 109964249645128))) (node (node (node (lf 13490004101) (lf 819740899323330588) (lf 13490004101) (lf 13490004101)) (node (lf 1107989974220062870) (lf 900825483825446976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14967038111) (lf 127553751547984) (lf 14967038111) (lf 14967038111)) (lf 3391803)) (node (node (lf 954862087049461892) (lf 117658348077086) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819292319) (lf 139653010145376) (lf 12819292319) (lf 12819292319)) (node (lf 15638257863) (lf 140747421614092) (lf 15638257863) (lf 15638257863)) (lf 3416479)) (node (node (lf 6641602578041397330052) (lf 9298122875837170237480) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044945627757707400) (lf 738675560569667598) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577880243) (lf 129752305074224) (lf 16577880243) (lf 16577880243)) (lf 13087637548)) (node (node (lf 1062944631225090188) (lf 954858784151945262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269653250196) (lf 1071946881670430756) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445872513900345131228) (lf 1062939679261327396) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1144026466477916236)))) (node (node (node (node (lf 1204357) (lf 17046986878) (lf 1204357) (lf 1204357)) (node (lf 1071952929991475342) (lf 900818886755680308) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 794709) (lf 1130538757541249062) (lf 794709) (lf 794709)) (node (lf 17249067233) (lf 1062957271447273520) (lf 17249067233) (lf 17249067233))) (node (node (lf 13758472325) (lf 9298113862040845713436) (lf 13758472325) (lf 13758472325)) (node (lf 1564843) (lf 918844280381472840) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 1130537662861443182) (lf 1990887) (lf 1990887)) (lf 3359055)) (node (node (lf 1302683) (lf 7379481348182792060968) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 108862054137926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 140746884251660) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 1134996726765027356)) (node (node (lf 8486285992611741450374) (lf 105564659515436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062970472097464516) (lf 137999716352036) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 134705544077493) (lf 90170020462628) (lf 134705544077493) (lf 134705544077493)) (lf 963877534721294388))) (node (node (node (lf 9463472261) (lf 6420241642551826022428) (lf 9463472261) (lf 9463472261)) (node (lf 16308953267) (lf 9371900851529957670964) (lf 16308953267) (lf 16308953267)) (node (lf 1728667) (lf 135250333057072) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 140750642348100) (lf 3391773) (lf 3391773))) (node (node (lf 11745222795) (lf 94568603549726) (lf 11745222795) (lf 11745222795)) (node (lf 4094009373) (lf 954875276826361932) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 90169080676388) (lf 7315693605) (lf 7315693605)) (lf 3162467)) (node (node (lf 12819095703) (lf 7896071247040891846696) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 698136016963354636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307900154029) (lf 9076536752677232869390) (lf 130307900154029) (lf 130307900154029)) (lf 878297596123529256)) (node (node (lf 128104447402121) (lf 123156845821996) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 137999850586150) (lf 53331750412361) (lf 53331750412361)) (node (lf 135805995245751) (lf 140753058840680) (lf 135805995245751) (lf 135805995245751)) (lf 105564055650368))) (node (node (node (lf 11208302727) (lf 95667980976156) (lf 11208302727) (lf 11208302727)) (node (lf 7986405415) (lf 9298059833138968330294) (lf 7986405415) (lf 7986405415)) (node (lf 8523620447) (lf 108862053679174) (lf 8523620447) (lf 8523620447)) (node (lf 3260711) (lf 140753863868496) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 105563719991326) (lf 14161207443) (lf 14161207443)) (node (lf 4362592287) (lf 17046683726) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 107761266982980) (lf 7449944167) (lf 7449944167)) (lf 3195253)) (node (node (lf 1466531) (lf 9371864816135868874792) (lf 1466531) (lf 1466531)) (node (lf 7047028807) (lf 137998105182220) (lf 7047028807) (lf 7047028807)) (node (lf 139654017663206) (lf 129752439619692) (lf 139654017663206) (lf 139654017663206)) (lf 783720904101576748)) (node (node (lf 26941055082509) (lf 7822284274044454305838) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470319301) (lf 90170355744804) (lf 134704470319301) (lf 134704470319301)) (node (lf 1040507) (lf 140748494602276) (lf 1040507) (lf 1040507)) (lf 1008916280780783688))) (node (node (node (lf 1006739467) (lf 7379562406379015110684) (lf 1006739467) (lf 1006739467)) (node (lf 450613) (lf 918839882334961728) (lf 450613) (lf 450613)) (node (lf 17248821471) (lf 130852286480464) (lf 17248821471) (lf 17248821471)) (lf 3473729)) (node (node (lf 118208171532435) (lf 9298167906335885885470) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325151) (lf 138004682096667) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 738667307924226060) (lf 16040911015) (lf 16040911015)) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 138549740404776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 85221681004558) (lf 15772262603) (lf 15772262603)) (node (lf 68727329169461) (lf 107762072289348) (lf 68727329169461) (lf 68727329169461)) (lf 900815593925050414)) (node (node (lf 1433647) (lf 1144009971320078382) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 140754334023716) (lf 118211661586583) (lf 118211661586583)) (node (lf 9335178535360133824700) (lf 140748494864420) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1335374)))) (node (node (node (node (lf 1204359) (lf 7895918118056491204636) (lf 1204359) (lf 1204359)) (node (lf 26941189365801) (lf 9298059832039456702516) (lf 26941189365801) (lf 26941189365801)) (node (lf 12765696389844098957338) (lf 108862053597232) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 17248821441) (lf 17180524592) (lf 17248821441) (lf 17248821441))) (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466523) (lf 13422411848) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 140754334695542) (lf 1925315) (lf 1925315)) (lf 3211601)) (node (node (lf 1279055281468424204) (lf 6715425583125804515368) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 112713432342661) (lf 127553751810152) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726059) (lf 747680011045355534) (lf 15906726059) (lf 15906726059)) (lf 810737553727979550)) (node (node (lf 26940786663461) (lf 918828887218683948) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854107422429315212) (lf 138001863835716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975031351) (lf 91269532090406) (lf 69826975031351) (lf 69826975031351)) (lf 1135006073083625524))) (node (node (node (lf 10000375941) (lf 7895981168451274506268) (lf 10000375941) (lf 10000375941)) (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305045) (lf 891820488761327684) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 1098987168514834502) (lf 3359007) (lf 3359007))) (node (node (lf 96217938911371) (lf 95668115193886) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953559213) (lf 116561923440716) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 140748495323172) (lf 15906709733) (lf 15906709733)) (lf 3211625)) (node (node (lf 1302685) (lf 900812289685913640) (lf 1302685) (lf 1302685)) (node (lf 127008023044231) (lf 137998776762380) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127393965) (lf 7305793436785970806798) (lf 139104127393965) (lf 139104127393965)) (lf 900827139132686376)) (node (node (lf 1044928033423917192) (lf 9372080991117006307372) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1513262256791076936) (lf 138001998069830) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372058511608756486326) (lf 747687703466000420) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 963877535526600768))) (node (node (node (lf 13355835527) (lf 7379508363183486566428) (lf 13355835527) (lf 13355835527)) (node (lf 105015642742935) (lf 12214452278) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054815) (lf 1062958374113345606) (lf 6376054815) (lf 6376054815)) (lf 3359023)) (node (node (lf 117110136283283) (lf 9371846796239801221150) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243487) (lf 139652204838996) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 140750777024582) (lf 7986864231) (lf 7986864231)) (lf 3252619)) (node (node (lf 88255274414891845003001860) (lf 1134999473396236328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 1130533258238197772) (lf 7047094345) (lf 7047094345)) (node (lf 139654017630382) (lf 891802896105521188) (lf 139654017630382) (lf 139654017630382)) (lf 864785697394393132)) (node (node (lf 90673421238059478307651620) (lf 9371810776238875213870) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510330671253) (lf 891802896575283236) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056427) (lf 9076680879959936892964) (lf 2056427) (lf 2056427)) (lf 1144024267454660680))) (node (node (node (lf 11476787339) (lf 9371810766343270563868) (lf 11476787339) (lf 11476787339)) (node (lf 4362510377) (lf 1144019866924728384) (lf 4362510377) (lf 4362510377)) (node (lf 876645) (lf 17181139024) (lf 876645) (lf 876645)) (lf 3178821)) (node (node (lf 118209782210711) (lf 6420241649148895789096) (lf 118209782210711) (lf 118209782210711)) (node (lf 17248559293) (lf 137998239858702) (lf 17248559293) (lf 17248559293)) (node (lf 9076870068535266164902) (lf 8560027917512914272268) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506559)) (node (node (lf 88859811120685952419553314) (lf 783720898397323308) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1679437) (lf 891797947900542990) (lf 1679437) (lf 1679437)) (node (lf 16443662517) (lf 108861583917126) (lf 16443662517) (lf 16443662517)) (lf 95668451000366)) (node (node (lf 61026184060967) (lf 117659421818926) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804116066455) (lf 1130511269750145062) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544365527102) (lf 1044926379994775590) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1008922877850550356)))) (node (node (node (node (lf 1597579) (lf 7379454319987958022172) (lf 1597579) (lf 1597579)) (node (lf 11215908654132681343016) (lf 112162266251316) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2056413) (lf 127553751547952) (lf 2056413) (lf 2056413)) (node (lf 3482023) (lf 8560181070686570725444) (lf 3482023) (lf 3482023))) (node (node (lf 1171471) (lf 6715371534432717832222) (lf 1171471) (lf 1171471)) (node (lf 2056347) (lf 116561655005256) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 107762072748100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391835)) (node (node (lf 12684861589) (lf 98967321215016) (lf 12684861589) (lf 12684861589)) (node (lf 8412670172896167502018) (lf 130852286693486) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 6125057700878335901710) (lf 1941613) (lf 1941613)) (lf 900827138461597726)) (node (node (lf 57727649128487) (lf 9371864818334892130348) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523106831) (lf 138004279754856) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880247) (lf 891820488425783364) (lf 16577880247) (lf 16577880247)) (lf 900827140072210486))) (node (node (node (lf 13221666949) (lf 6641611578635998052380) (lf 13221666949) (lf 13221666949)) (node (lf 134702322458773) (lf 139650057355316) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353237) (lf 1044942876092203076) (lf 16980353237) (lf 16980353237)) (node (lf 3195173) (lf 1153051260267364422) (lf 3195173) (lf 3195173))) (node (node (lf 1171597) (lf 98966650126366) (lf 1171597) (lf 1171597)) (node (lf 12685058205) (lf 139651667968076) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 1044926382142717990) (lf 16443613413) (lf 16443613413)) (lf 3195245)) (node (node (lf 1843357) (lf 109962437656616) (lf 1843357) (lf 1843357)) (node (lf 8486466154191170060422) (lf 1130494775330652172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930401964) (lf 8560181040999756775438) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 954870334661230632)) (node (node (lf 11745468587) (lf 7379517380278345973806) (lf 11745468587) (lf 11745468587)) (node (lf 16309199059) (lf 138004279771240) (lf 16309199059) (lf 16309199059)) (node (lf 17248985321) (lf 9002758795676143108132) (lf 17248985321) (lf 17248985321)) (lf 1135012670153392192))) (node (node (node (lf 7305658333200028598407) (lf 8264952078723155656732) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855784546461073558) (lf 117659958689846) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101321431) (lf 1130537660177088582) (lf 15101321431) (lf 15101321431)) (lf 3244337)) (node (node (lf 117110136283269) (lf 1144001175227056158) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575599) (lf 9371954913417183887446) (lf 12953575599) (lf 12953575599)) (node (lf 7986798631) (lf 6051171644292049518604) (lf 7986798631) (lf 7986798631)) (lf 3187075)) (node (node (lf 125906229469349) (lf 116559507521576) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595131529) (lf 140754333827084) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986896947) (lf 1107975678219698212) (lf 7986896947) (lf 7986896947)) (lf 918841537910636588)) (node (node (lf 130304812884133) (lf 9371846805035894243374) (lf 130304812884133) (lf 130304812884133)) (node (lf 990909030104334484) (lf 1044925283906158628) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1711436586065756220) (lf 8781541981979301953572) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 954875284275494988))) (node (node (node (lf 42334217805837) (lf 9371846795140289593372) (lf 42334217805837) (lf 42334217805837)) (node (lf 516157) (lf 9371900858127027437632) (lf 516157) (lf 516157)) (node (lf 942187) (lf 1130534363923857512) (lf 942187) (lf 942187)) (lf 3293509)) (node (node (lf 963870386419851410) (lf 7527046293573482151976) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1614019) (lf 90170356465700) (lf 1614019) (lf 1614019)) (node (lf 13282128667113555558440) (lf 891789696731316236) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878297595318222876)) (node (node (lf 100617059377319) (lf 98967589650476) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162573) (lf 1130531059349127182) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980549845) (lf 17181081680) (lf 16980549845) (lf 16980549845)) (lf 13087653934)) (node (node (lf 91277957943850287122169870) (lf 139649654702126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1108003719927611542) (lf 137999850012710) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099734106334) (lf 8560172046994641551398) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 14362894422))))))
set_option maxRecDepth 524288 in
private def p25558 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6747b48ded07d6093c79486530cd21b6c2cc855d1bdd3da67b48de49f6b00d47d9c1af00d5189e36f86268d8f1b5c3634fb183a612b41c08f929f5f007405d4fad806201aa7d5c12d01f93ea6285849e832306446588f83809a363a7bcc4b70a2614f27a6c4d907460cba0c8ccb11bca0644748c30109ce0d7419e41038296040a342c5ab04c9064665881911bc90f9e0a58e90832337646c78f790a1a14141af8dd3032236dc061868519e90f8e1f1841b07cd1a160608dc71e9a349a0c8c14b032209746f680c319ea00ac0608d27008e3dac7c186849ef337647d58db71f5206547bc8f9580923e527d5c1af1f5301ac0188d589f4f0adc0f14fa58b560ffa7d1c1d31bcd0c9617f83249e9b06747a64fa1865e3e7e053862b0d0d3e76215842507f13d362708049028e0bf40fa806f02f23d3432981250cd21a2c19883e91e7635627cdc29504153e660608d269f2f0a1c1054f8f85fe00ec7c74f959ed63d94794c1471e510c3e18783811bcd3e4e28885289f23124424980249ecb3d943444f8f871a0c8a7c6c38b070e10d21f6c3ed08693e2e2cd849e84ab095412c82a09f130d6428746b18dc21ac42404f87829606427c2c6df0da93e0e37086791eaa37be6f585bf1bdd1b2e34485490d461b2a794c4df1e513e0628985529eff138c2a94f7d87d209340804f7b87e610d27bccf691bd93dde31786389eeb071c1504f73828e13840bd4f7183de02ea7b7c6891eca05e27b6c11d006e3be27b5c2fd09ba0fac1984f698b7a37ba7b3ce970d093d9635186509ec710941c74f61894613fa7afc4eb0b6e12542ac4f5d9eb213fa7adc4ff065e3d6678386b49eaf07dc0bc4f5585f612c41e683109e1b047c2a1440186020d6c78643ff87fe108c2004f5380ba3ac27a8c3bd07f93d3e2b084c5093d19ce17f8672826304c479d4267809a01aa132c265051a099a7a6c14703ea05e40518f4b8c9a18ae36b862a9e93003c00580fa9e8f002c07e433986020ce2125c0570679091e1258285048d3a5608585cf089e0b6c2fa8e5d024d040e02e8e9481ff040c00b80fe9e8b052401c81668a87031c070453f8a86121429f46558d9a19527a1c4d309fd3d06264816e9e7f0f4421a419385ce0bac0c94f3d85ca097a79dc0c701f93ce62608e8482ab051401481d502a93cde06380e69e6b03741224f3382963cc627981928de70b7c75346dd85fe10dc21c83268ccb1bcc36e86649e5f0efc2b44f2d8d0a1b3e37086ce9e5705340e080249e53093c0bd4f2789c20cbe17e832e9e4b0bf402483309e47190c369c6c90da53c8611382a09e3f00fc0714f1d829613bc24f4f1b8d72197e36b865e9e3313f478bc1791e2b155c35a469b8d461a6a789cf070d293c461a68b109e1f06fc1054f0d806a0c922b2c49f0baa159421a4f0b85f60c3a784c2fd06553c1e36f86829e0b108421983909e0705140aa45dd8b9a17722b1c5d50ac53c0617d84a706a60c3a77fc6250c81158e2b184349dfb129c1aa84fe9df716342f54ef9818e038a1c1c36d0705181623482ef0c093bde21e831307213bd62e984650b66180a779c10b05a6049a094c10b05ae02840944ecd859a3b32778c2b10a4a1782777c46d05e63bb635486ab0ce13bae2e8843f0afe17ba2f6c4430bd903ae2e885eb0bda158425f849e81cb039400780ea9dcb016c7724ee98ba6166c30184230ad13b9e23685f70dda1a92772c30107ee13c41a04ee385da181a770c4bb063d3b7e25e81ad0a1d3b7626785009db712a40aa4ed9879e0f5421a4e9189d20642004c00900023a4276bc22f05413b5621e83949da7161c2e24ed1844e0982767c03f01cd3b3615482f29d97007407e4ec9818e0402303c5d30c0d3b1e17f814900820092762c3bd08693b0e1ac8ebc8d8b1b7c3624b83970a2e0c21a4ec18c7e1ada75fc4c900820c8a33fc6a30cfd18fe370863e9d7b139c75c464781920a8230ec61d0c8d01ee089807a9d23129c27f8e8706211a76364869c8c6f3a4431b4ebb86020cea75cc30106793ac61808eb08ddf1bbc31b4eb78a8a084275ac4c30a79176e2e685da9d67144c2a74eb189ea0cf2757c4f303213ab606680fa9d57031c07d46ef8dde1a92754c0db01aa0092753c1bf04213a9621e83de9d470c041a04ea1860213d41a04e9f829613d40c94e9d8cf6189636b86248d1f1bbc34746c18dae1b0274dc43907213a662e885ec9d2f1b8433c4e9589ea0642349c62f0d4d187e30f86929d271b943534e918dde1b8a747c67f0d461912746c443072d3a2e15b8e749d1314341b546018ba61802743c6790dc21ada742c5130a753a0e275854e9d0306fc10643d387a610d273fc48f092a153a73ec483090a153a73dc6210dd139e603e851f1ce939de0a6814f054139d60df81e89ce70dc421a4e718ba20b1429b85ee8bbf17342ef4e6f8cda18be373862e9cdb056415e81e29cd70c0c18284349cd3089c733c1bf057a0a8208dc10902351abe372866c8ce7131419245578dbe19222aac555091a155a311c6230ce5186e30d86af0901195e37786569ccb031c0124e63877a0f82372c6e70dc939863358e5f8dde18da72ec6f70c771aac31d46ed8dde1bb272dc28504c1396615e81e49caf0bcc319c6ed0dde19aa310c6210c65395608482a70235394e0858451059e049a728c36f071d) (q (ReplayFast.packedGroup 6 0x3bec7708ef1020209345338f150ac63c5c6948d2519be348c26986d91d2e348435b81a91ce13c5e1cf8ddb19e637446f086d909a23a5c6e986b70a013c56018802f006a009c0bd8f151a52349466f8d231a3e1b6433b85570daa067c6904f15873e355a533cefb009a19d400780fd02f600d47708937027209f45334f0d808e1b84343862b014a02ac03781f519dd3b860268ee09df7019433a4ef599da0df46d94ef1809a3aea743ce871ce13b9678a8e709dc33aec6f7cdef1bb60d4c6e84edf86ae0d446ea4edb89a60cba75fc04503ea13540bc4e71894e13f272dc4d3065e3c4c1db4db78cf23d9436a4a959cb60be233ac17b0cea013475d806b018606540d78ebf1ce22a541cf8d1f1f2a34bc2de8d30952b2a4c2058a951b6e04ec79d4e719d7639c275fc17b069639c66928db51b8a33cc02281f500de355c0638f3b020204941268d5b81463d2c0ba4675809a19d403546d986fa3c0233ac6d9032a013475d81b51ab639c479d8675026e3a7e77c8ed30a8539c66ab839f1a2115862e485610b8d356e75d8a931ce209746ad8f3b0276102c54a4d5b9ab6355a738c0ff149204e41398a669bdf0d341a28dd48db3013475d86d89bdb13840fa8cf599ea19e26f5c4c10645356e6ad8de989a6140435a8f07065e3c2402383eb1a5d379617282609bb306d436b86d89ba737140d48dda9b8f020c0124db78676354c6888d511b1f1b8427081f519e935662718eb29a570e7c1ce8d2a9a4f029c7a5817899eb1a2c7678178996332c46e4819d1b7132c60d081a91b612f76277818e97b70d441a58dd08dcf093407f46d986ae0d2c6ed46d789ea0cfa366c4e7067d0f2673583c88d93012c75c46ab89aa3c62341c4a30d051aa626a8f168d4713647b7467580b23d822e6c2ff1e9d05160a28eda87071734778430d8ba23bea0abc3ad0705054e0a28152822f05140ab41098212045a08cc10902310c2e17d830a82570bec186410b821604aa093c10b024d05f60a3817c82eb051c0ba433185fa0cc20bcc14702f105de0a381768bf3173c2fc45f58b9e17d22f9c5cf0be50cb617e832c8bc317342f045f78b9e17da31ac6750c69105e35584168d431aac35446898d461a22346c6cd0d19199e373866685031b9c140469f8d921b6234cc6d70d31105e35084168ccf1a7c20b42818cce0a02370c4e100920e7c19746df808e3d3236ac0491ee5092e180824a8327052c0c946bd82923d02257c5d51e5d055625781548cf3012479345ed8ba217b2094c45b025119a617f8ee08cb713a476f40d1822203422b4c5d50ad1072e0a681ca8bff174c2ff46038ba6180a0c7c14b031d0dd6181837482470434091416f829205ba0b6c14902d905a60a4816882d705240b5432185fe0c82193c2ff064d14762eb851c8bd717442f545e98ba217a22f3c5d10bcd0cfe180833e82cf05240b34135821e04d22f7c5d10bdd194e15985de86470bfc191431f85fe0c7a2b1c0590ac519262788de48c0b0ba477a455b8ba618121ecc05d1d3d0dce17f8ebe8683110c738433b808e012468f4191852a0a3c130417b832237640bd80470ca50cae26982fd1eba0caa187c3bd07f106460c88dc7035232c46c7804d06763e0c0c88ee51bda134427a830106820fa41ad8dd3094e0d0c27f86b70d6a1b8436f86790daa0c3c2cc824d00d2040a187cd8f067613d41808cb1009a0d041f983ef1dca37b47c18d59018e052c018802503220d6c6e984a705f60d0c5ed8bdd0ab615746f58121086a0dcc03a849f19ea12fc015830e867b08f4786412182420f6477c433b867636dc0c88cb106b6374c253834309aa363c7728ded1f8201147cc433b9b6e0c046588d8f009a064419d833d07de0fcc24184ed1bd23f2432486539f8a349a324ccb1032213540a3830117b62f7402281fb02f2194c32486690dbe1af432d8efd1ba600d42008323087a10d46e38387070a37bc11041ed88ee15220f3c1e7050e07b27e5c5ab0b893ed61ad8eb89f0713d47c14f8f80a23ae278cc19f1e313d9e2768eb89bcf144c29c425b9ece0cba097c25b025e03ea0bdcd591962379c0c88dc7033e363c0268dd909a60d3c063817b0dbe1ad42804f7d89823e3a734c2e51cd1379e6db8d591bce363a7b0c0c71f953b7611980e69d9f19a43294683835213f20bdc14705fa1924341817b1efa0cc26f3cdd9018e3f3434486a30d76371c0c8834f09a606a477e8f431f6a3d8476e8dd3094237ac6f38de905fe0f6c2898ecf0aee3c727e6ccb1009e06441a784d305fa0cc47b583e91bda3f2e12e81009f93067c6e34fc786e20e5278bc19f028e3b740fb8f169f8b03046584f19828e07dc78c4fc388ca3b8a7e0c1a11e523abe78a84fe8ac7052c12e8eae8793158c21a80cf07913cfe1eb8f3e86230bec1884fbf828e05ea7b7c1471e9a07ec7b74f3180b2052c12e8f309f7b00fc0124fbb823a03827abc1471ead3ee602b8ea29f6f129c26784fc9f6b12947a14fa38a2617ec2a746b380ba3a821f8c5e30a710fb61f883ec8903194c24086690d653da627383011ed13796180805b07ee0cfa36dc43d07c1064636d8de509ce06441a18f83860232c4028833c9ed30d0c19e4ee7889e3b9a36dccb11f061b6a6f7cfa319e91afe37086be8db737646e38191068e374c6f2834319623ed46db804909c2) (ReplayFast.packedGroup 6 0x29468a40a98d6e11d2052c007025634945b48b67014a013c12d83431f8a158c0618d2f19be13741f5811f09d20d7c0c78f871a46093417282530056019c0988d2d1a2202a419e8120826315747aa85990d3e19f208fc007014a3f142b1812b1a4a05ec12d804f068634a41b080351a42047c69581a91bd1047e2b18b6916ce13bc0c78f87040e080c12982a10b8a0cf46884007814a0edc12d835f06ba0d0c0bd8007009e06bc274818f03de030c6c58ce900563c9a003c11f02f602941db81af009e030c274818f03de096c1af83430ac6011c1cf813108ee3cec09280070c5218ac01586871ed633ea23bcce3008e0e7c03780a70c561a1c7b58d5e8263011c6788dd700de3e7c7b540a9809e052c01880c702623cec08781370422150c143829d038a090c01283030151047e05283b7035e013c06184e9031e096c1af835d068605ec6e88cf306fa11dc37082031b8a33bc6ee85131b1a12dc0d7804f17b22f5c274818f1f0e0b9412982a11aae047c01885431cd20b0429d447786be0d746e881af009e030c679817b06fa13a40c7834308ee080c6e28cef1bba144c6c684b7035e013c1ae8bd917ae13a40c78f8705ca158c12982a100ce355c19e80c7023e170c07085e51cd214ea23bc17b1bbe36340d780c319e600ac1be85631bc2135c6e283b50d2e1a5474b86c508ee3c2a67bc2dd05f133b6015837d0ceb0ed434b86951d2e3c1c78c447788ee19d21dbc3b7008e05ec1cf80a5009e096c1a18ced1b9201a40618cf700de347c6f884ef031e3e1c0f780a70c561a1c7b58df304ba364268fc0470dbe07e47cf4ced876e0ca412d836102f60e7c023825b0686134c19786870d3200d41da8377008e134c1978f070d6a11d427d84a1094a0c9c0d48dcd07b606a46a943d3844e0902111c27304450ede052804f04b60d0c0bd83b70dc213bc7518ddb06c237146e984750d72197c03480c3031e33cc0f78221039a074c6ee8de30982144c29d86090a9d0f2611784ae876f096c1a1817b0256376c6e984750d721a641db80691f91048610182a08157071c24f40a982420f4c1e440078156001c05446e19d423d3a345cf071dc919d60fc85488a030f6c193417d89a6129c7ad412b814a013c750407380e6072a052c0a51a3e05ec12d8fc502fa349419d8d210a0234a433a84e106be348c1a180c319be00ac1be83b90d2e1a5474b8f070256101c1984675833a19d2280c343033e1a2c695819f09c2140435a8d3109c2155c7838fbf02f23dac12681ef1a5e17ec7af468b9eb219e2281c19d1f2905f6690834306ba0d6c6948d2309aa067c73886b71d2e1b640618cde814b05ec0be8db10a06096c0528d8687e3161c1ee40a5868601340618ced00de02941af83f11b7102966768db3005602940928f3b1aa10fc6023839f09a60cbc3438f070c561a6435a80a7076a3f4427d81f906ee36ec25084a51b7a370428983f11b7d05f6281804704b60d0c0bd86e10d163b3c2708d8903ea0e7c343862b014e01bc0be8f729b13140c0bd825b068636241cf804d01863c340928f3b1aa505f60be80aa8a07096c1a1817b0a0636d41ae805106b637646dc80c31b663bd467683b51ab73d7436c4cef895a01bc01581d301023a74785450382f6096c0318503018636346ab8f3b018e04946ad81008ceb102c4b2450386860d741ad80c300a233bc28181f5008a19d46ea8cf700de0df405386270d2a0ed2677cdc91b8633bc26a8dc91fb31b6474b86b7094e13ea7ebc46b02851b9e1ee80e682fb0494373817c8a07067c2814f0186f63c027eac2e905413f4e73f85b69fa3128c27d4fcf809a3cea7e6c4ed1d453f2620589509f8b01a412d4fc1886e0f7a6c7c0451b1d3b9635a8e709bdb3b9475f45038a063afa6ecc3a11d4613b46de467587423a8c2768df084b719d468a8ded009e1b5c6ec867502f6096c0d784e900d6063c0138035005e07bc793cd8d1b1633a41cf804700de0df479380a684b737b46ec867504b605ea7cccf1307693e0e06b80d09ec3129427f46d980561b6212dc04f0dae3d840358035005e096a7b0c04f0dae3634023839f032a3d826f6c6751a2a19d46c3817b0cea37646f686e10d0e18ac023839f1b1207d4053806f1ee7030c6744ded8cea37b47a08d8c9bdb19d46f68d148a07155c2814ded9bb219d40bd8f4b1b1a0e7c6f64f6f83ea05e27b2c0351e2b12ec1914edf83ea349a6ecc17b0cea3c5476f803500a21b346ec806a9ec33644269832f1eb33d6423a4ded9b0e01146c68d911b12067c6f6425b99d236446c68d8b09a60e7c023802b04b61b627aec6990cf53b7e5ed80510d9a3b7a281c6b508eb140c23a85009e9f0e841cf8dde9e9b0f6c3394f4b80a23aea7a0c0510d993c5e23481349e2b0d2c6c64efb86e201ea533cbd717b210d233ac17b009a19d40078027006a00bc0188a671e2a03f40928efb1e2e3444314c39f008e3c34052856309d2063c0f780ab0c5218ac74b8687065e11d426e8dd719f63cbe1be8f0a814b011c1cf8ced1b663bd403780a51e4f18a43158e970d0e3c667858475065d3c5e33a804d14ce1b340188d569dc312dc2874d5b849a3b846928cf31b8a356c6da4f15809a299c3668675006a3bc65ed817a9dc336d40ce8dc49ab701bc02281f51ab5299e33a802f006a009c007804d02f6))) (q (q (ReplayFast.packedGroup 6 0x10cc76383970e2a3dc4144829b03d21084219811302221d447638397029200945768151020e0a4480a820d0ccd1d460838289053607a4088829102262dbc3a88c090e2a309c106814b004a0bfc34882ff1ee32d5480f8c42984f302408881132022309c3338c8717c607dc602814b004a124480d818f18f6065480e4667a022044c08780bb0222044c5b5814b004a0bfc3334c27a022044c0878b5903f202ec5974c099812403c5aa475196de041c144829b03d210cc08882910842044c1cb82ff004a052c1068c2716d64044604875116a930260e781d317c52dae5b581f903ea30225b5c433085210842178b6b03ee2e0a613c113021e02ea5b7c10705120a6c0f4843302220a442108113021e308c5a08c27179e3dc40ea839705fe00940a5820d17e240440fd80bb16dd041e144829b03d210cc210810718462d0457683951ee32f3c0ea871506fe306a576cb4118460a2414d81e908660444210811302923b1c2298025072e304c1808381182e2bb43e28069160d2bb61a48c1f03622c1a3aecbf503ea2dca3a8cb3d165e2ce40fa81d12021114e08881130ea1041e083843302221084089845303a2074c59c81491d8e00941cb86910fc91d460b5814909120092229c289053607a40838453084210cc1cb86910e2b0444089875d0ebe0092348c69106fe0dec5a24691969a0e0461d4667821e1d8c3af871501422dcc1c08b2e88a70a2414d81e90222044c17f876500490e9e1bc835f15fe065c581437986f206940cf8bca86f32f7c0cb8c00820f04440898b55020e00940a48be3039e0a2414d81e90ec9041e144829b03d2405c6028b550a8a044c08782ff0602310c62b802b09c201240838be3039e12d40cb8f0306f218f2083c48902d6041c63d81b116350de62ab8f6f02f23dc45c04107832a30141808c570092138417f8c4300562bb414d8107021a0a441a484a7204a19fc34483111e161b64197833106f20eec22986670d220e9c04f81f504161bfc03f8750a04b138435d8d2918d5408627c81b8a02f10cc08884210226052c01282ff09120e5c80b8b5520422f8c0b5902383562c6a810c2ff1886073c3af901f86fa31aa80ec1cf0e5606bc58d501b8602315c17f8c43069206943ad872b00d22c6a80bc42108660bfc1cb9017202940660d28cdf0289405e210843305fe0e5c0e8875f202e2d141bd8b4ca02f0bfc80b501589120bfc80a81d30ebe405e1c0837f1875405659c816b03562bc2809cb5916aa128c144829b03d22d04088829102262cf410681f72022074459c81491d8e00945a28301169201241a486aaa023044408987510e9e0092807c1d116710c3621f82c1061918ae27a805d0c55403623385ab01ee0ff2805c5d70a3210d2804c14d0296082a803c0ef01ea0092802c1c50421400e17f8303071d162e2bd858b093d40061b5836309ce3a8a7ffc69308d9026604c81229ffb10ac21283fc9ff71104309857f1ff30b1c2f54feb888e3faa7adc287050606047ad4ff7898e05ba109c5a308ca180a107c213051e083a7fac17f04c93fce172817f1fe3064410646338c6617d2068c3c501a13fbe15d8e989d6f0b6c22e85f68cb3027c75b41ff8cb207fa0b4c4c302d13fb62d286028cb318ec32c4feb858e3a627f4c6131fcf16042f54fe583163cf27f1c2d10be93f86156856f0bbd3f7e046808500493f760ac81b29fb7089c1224fd3884a0e527e4c1bf01753f162608324830b061412f4faf8d5e17827d5c42b07293e7e1628613087617aa332c6650be93e2626283229ee7062c7adc0b304153d660f18f57898605b27a7c15904853d361de83fa9e830db41d34f2f80aa009224ac48709293c9e2758fd29e3739740854f198a8e17da786c29503c93bf61de83dc9deb0a3c0f24417882e1bda772c5970be93b7603f81089d9f02d41084ec19cfa3a76271850e9d2313c47c74e878b2617d2732c4c702d1125624a85389cb705fc1054df3897a05a26f8c0a1122937b602d8eba9a4b12d46924de9834635426f0c4bd1bbf00cc0b54ddb834634926ecc35d1e81375e25d8f889aa300b46a88e8f1ea937560298e649ba713840bc4dd187d204b40298faf020937260298faa9b870b0c0744dbf80ae3d9a103c055040d36f626a8efc9b2313246c84399896a0e62315c4c9008218aa6ddc03d098e08fc0b64db980760c826dac4a91a4936ce2648041064d36c632f82209b23010419246e1806e04747b68543079608cc37083109b1b133c1ce8f5a9b1700fc7a6467d835a19f26c4c4db1ead361e1f48ea29abf01747614d51846a35426abc05b1d79354e25a8f0a9aa312cc08b4d31896a3cba28ec36f0a3934be11382629a5b015c75e4d2b89ea063a694c34d09f9349601481cf1e05348e0168349022e3b047a14d21844e0b941314d1584423c6c23a4d1188320ff267dc03300d533d6027806a99e306c4019804f0cf933a62c384ae99c712f40b54cdf8c7e1adc27e4bdd81860e525ecc39f1cb51b86340861d022d19f627484bd0c573e1c0c7816d1cd205aa314c4c902d9179614781e88acf13240b5447780a23a420b3c03302cd0ede0288ebc873300b4188811707963b721c9c4d51bd90cf61c9841d0731096e270804903ee0e7467a420784122f72095ce870db104861738262823f0f1c2b380d0814b15cc24f4007800e) (ReplayFast.packedGroup 6 0x244c3bb83a780ca009219dc29105361d8c10584330eea0a2457881e303da009c364842106960e9c1c888f906fa1c5419d81cf00ce264219dcbcb06762d9c270839f00de07d47d047158222044c01287150ede1f6a1d3c2910536082c1a58111022600d45c9802509320e9c2a98b6a8edf073c1cf8b66874f1dbc03483a70e5923e65e98b7317ea073c1cf81f512ed1dd63b187748ef3073c5e9477585120a6c57881e3020e10cc21082ff072207b43648291041623e43ba8b6b1ef20de43bc8c0117ea2c7e269834d02552bc60f680270d92041c219829b02220a44210811302923b1c0198391172600943628763041623e43ba8f8116d51de627081f516e60d145be819f02551dd63ba877906fa0e7c5b948f9967a2cbc1cf81f50ef11d8e06080268d8b0c0401386c9169230dc1be80c106022fe414d829104162ddc0fa877483db009c088811303da313c18086c5029200cc01246c597fa2d3401386c905360a2414881e302f6073c0cb80c104162dec0fa88f700ca40420f6cbfd004e1b240f6819d0d891d860608b7a8d8b2d3401386c90d8a041a395c11102261ca439580248d8b13840248113021e02ec5bd806f1ede3b7c32583a30c7e31bc289855309c62e4c63380331b6a05ea0f6c29b0522056e060820a826308d447c4027804e2c4a054cb231691009e09883770d9202a40138b17020e0a6c088828902262bc4587837d16163b1c0f18aff1ef2073c58f839d134504c608386c90152009c58b8433022210840898af102622bfc7638391161607b47bc84e30a26052458781110226154c362839f15ea082458187e5004a056c0ce894c8d8b2c3c08981111d8e2c2c1a28363151d07b658783450056044c0878b1f073a13645f1835915ea1a5c34a80bb1d2e1b140f781ed1e1504c6144829b02a2078c57886c9039e041c0548027162e12dc2198111021a2be43b0851309c63de429d8f05026200fc5938ef701c51d86587811102262c7c1ce89970ec21d8c7de8f04964f06cc2874b23873a2d624bacc4716e6081c5fa4359873a0ed2098c2ff0512108414b842f18663c72013c0a9162e044c088830106b2052c012810705360a2414b842f096e009c2898f1d026206b40f1853d0a763c1418b86d70b3a135e2b98568826312dc18085131e3a13d42198421052e10bc0818dd70b3e0e442b485730a71009e7b48ebd1d860d6458f8b0b1656044c088830102960094013850d0b7a16fc0818ea1164e2c8c12683e909ae04c21accc1f1ed20c04088811306b20524012803d15f10d660838c1f06b2144c25b843305360a2421081e3182e0e4429e435996062bc460f86c90536044414482910226083458f81f718863b1c1ac81e315fe073c4ba4c4396262bc4219842107222c2c1be89e4986715cc2b485bd0bd530be5fe8bf517960df40e78990982f0d6460b4c1f81522c5a3b8c50d0ee1306e2a786091fd902a605483571625305e6df80c4982706a40954bf180921aaa5f1c06f0746347a5e7c4eb1f452d060d28db481531b24088811301522bc45858ec715fe06946da863f0d6e044c0888ec715fe069423a47df807e150a054c6c9094e044408681a9015213fc35b8e970c7e2bc457c802b1a4a0c447aa8aff07962c8c01e823f01d102a60d480a909aa134c0d48111022618fc5788b0f16062be4692814b15fe00f418080248e6b144c78e46c9960e1f7c60f8b4105360a2461786c90292052c0f18bcf17e206d401484a9034e1354619873509fe1ca435b86b500fe3a5c5f18f0b182e0d6c60946c98fbe1b240888113004a0bfc180836105fe304c3ef8c1f185e2d04219842118360e441be87c4986704340a486f903362f3a617c357183530ae26884fe981305840f1499986a604aa3efcb41020e10cc088842102262664604802505fe304c60d839106fa0bfc6098497096e10842178c330a72178c61583dd079a1f7a604c14905120a6c0f184991332041c25b8c090a7a3c141af8b069813052c5f88149179e0a2414d81e3093212dc1488421052e14f429d8f05064a15fc61585eb0b7a09841218c2f046a093c3c04be382962fc402484e102922f3c088810f0aae3c1c1988bb107d2041412681990da92e4e08881131f211a461278916820f1a440838999960e1b260188b928d23041c144829b03d210cc210869116aa26641cb8c43163600cc60486c900ce315c635837d068a2642364c691020e2c6c36480671ecd1b263488107163600cc5f1899918862d5401386c919de34c463d835318d534c63488107163600cc5f1899918862d5436480271a611b2614d8291032a065c0d28c0518f613a40c7835d0d920842677cd250c8a19fc6774d319a4a191433f8f6919df34c46354999806a2c6a348c10705120a6c0f48db100ce108401a8433072e33bc2178421006a00c41ef81d30d22264420889989b63041c6d88cee810301bc0404db183a60a2414d81e9086610841ca8b1306fe266a677caf1190f00c45994c27870233ba361c6c30cfe3c2a5b7c63915db18bc08d47518182084237fcdb10c81199e274818e820f0a2414d81e9086604442108113020e1d440a481511d8e114c5768025072e199c37f81d3202a404c5a881b115e11bfe2108433072e0a6c086829116aa321c811820d180a07dc3ba807f0dfd199e144829b03d21d4408981110842)) (q (ReplayFast.packedGroup 6 0x2ddc5a48bf918a601bc2cd865518b51d763ae8c4f06a230da3aec347069630ea3a8c66f08660a6c1488063009e0134030820b121e2ec45d681f516c51d3e04a85388d470124351473d817e04aa397c0c303651cb601684b51e051cae08881130e5a1cbc0124715835a19fa37fc1cd0441166e00c801b096e144c271849f0a9e10a41488297085e166c30185bf0ad11bf605f80268d93052401c80248d8b0e341b24681894e3c2a337c07f032a1a0433f866f025519fe01c867e8d0319bc58381a315fd19fe26181e102d519be337804d086519be0618027009e2eb40ce8bb08c8302f401344338186009a03fcc6b163601fc0618b54820f0444089814b00ba009203fcb1b00fe2e0403e864080ff01f458d807f073e315c028810680ff19bc602809f0866108403e839505360a24086829103d2308c10581f51092278403f89768cdf2c6c03e804f020d19560fd84db0742349a322c45d02151906025810688a700f4229461d856617821d3c05d1a550d6632a866e86770d345ec412b804e04ac57a805315f507b60e982208257027c06240e98b460fe2054c3fd1e95009e0138107086610840f6814b11f20e4405484ef01d204ac63381af06763e1a095c02703da052c47c80e918761b24088811309f204ac1ac8033004a0c04627834903520c041b0873686b303a436481ed015204ac013814b11f230ec0838513086610841c8829b051210bc0f1864502f6069439588ff0062019c47e83090a7a240c25f83e48257009c0f6814b11f203a461d84a7169a1b240888113032a06ac0bd8ddb0c7e1adc03280250602313c1a484d31ce103a601381ed029623e43648111022603a41ac8195035e06ac0958301074d04ae0958c3f17be314c1be802b039e12d478183451d1e3c2a095c4330852108421786c50c821b64095868109a618745a08a668c8330dc5e984d3168212a466f4359804e07b40a588f906b219fc32086c5869a0d4c61b46418cfe0d640f680a909de063c0f780e90a8a009c0a588f902e2190461b897509a6011c037839f1f411906089811103da052c320802501d210cc210802711f20e441be87e48c8319fc3648359020e07b42198421004e052c47c8391015213bc7c3833b040e03a414d82890066078c320837d0db219ec34086990c3a0ed45a08b67073e2f5a33fc1ed004e052c05484ef0222044c180874f0049190601986410e2a019c47e4359820e07b42198421004e052c47c8391015213bc7c3833b040e03a40888113187e0df41ac8301004a00c45ce435996fa23e461f81110226314c1a2839f0fba1bf4547433b89de144c214829106b103a60f680a909de041c28984330842009c0a588f9072210a414880e91f0e0cec5a88359896e306c29c433b8d9207b405480e9040e2cbc013814b0222044c19d8033004a0c045a4839f03521cf219dc14b165e04440898b39034a321c012830116920e7c39e40e9804e07b40a588f9168a06540d781ab16a22ce4032802d094e0d4c088810d022600941808b4909a634a435b8e970c7e0c4408b83cb046603a459940a98866009c0f68421029623e41c880a905120a6c0d581e3020e01941ac40a98d8a009c0f6814b0d920444089833b01522d34633867f060234ac01281ef006605ec0d286ff168119fe36280a918ce31bc01381ed029623e461d8b4d0d92313c1a48be30ec102a601381ed05360a440548033172619fa054c6c9004e07b4362833b086610840a588f90722041c14d828903c60d6405484f50e9f019c75c40a9886610841c880a9132e240438a837d167206945a84715987e06945e940a981521c541be806713220d141a98c528e2b30dc1ce8c4686b3044408980250912125c29e433b839a0d6419d864486b300cc229433b829623e4320833b06a62d440e78bde8677052c47c86410222044c1ac833b060200940188b33039e2f7c5f384cf18250d6647c86410222044c194835916722d4405481a50e7a24dc37ec06700490d660e7837d17be2f9c6ad83588d8b009c0f6829b052206bc274867f8ea2063a322cb4d039e05ea320c779168907b63b181ec86f30d6c6df433b886610a4210842f1692073c53341ed86760a2414d8af103c607b401386c9020e0a44105876f0d8a2dac37e83790e2a00a40e7874f1682190432286250cfe1dcc36c875c8ee7130401a872b00d20c8c1bb808116ee00d45c98fb48e9f2df40fa8c008e2b2f2c0fa8b668dfb144c7bf46c58d921dbc148829b04160cec1448af103c6009c08686c509261d3c37e81cf00fe2f5c3b98fb51e091b160f686c90ede0a4414d820b06760a2457881e3004e10cc0888421022623e41c887770d8a0d0c012871506f21f6c0e78bd306a62f7a3edc06511ed1c562198429084210bc38a8ebd0fb523e6088811305fe00d4012477783da1b243b782910536082c19d828915e2078c0138433022210a4210842f02260e4436280250eee0de447c835d0fb71f6c5fc48f986f210cc2148421085e3af461787db832e299a3bbc06700ca243a3b7c2910536082c19d8af103da009c3648b49167a2cbc59c819703ea1dba3bac6090bd51dbe180811102261c545c980251d7201a439647158866108401a839100ce0194489890f0756244219dcaf103da009c364829b02220a4408987750ec6082c19d8b3d165e2ce40cb839f03ea) (ReplayFast.packedGroup 6 0x1ba632986218dd21884597502b8b06127a6e9c2b31ba62c3a814c59f060a0bfc1ee5027807200dc12041d7854a075a5bec54b16f9409600580e2a0470b0477285ee9f173be47c5501f848a00f4121501d88ba0b6c093501b8582163421f85ee8c8b0b6c3224ea58636037c7525017887a0e5c21583e4948b00d419e49319f1600cc12049299252291413a8930a02b068466150138a4a2aea808c33306d1403e1de8ff986263a927f6c0f31fc93f4e25f853a9f8703647dec165048d3dc62fd8f709f4705340a5820c9f43062c7f28053041d3e4623286069e373adc16d845d1e353e2e1208f0302d5349e6938d1e9eff130c29d45f38a8a17ca7bcc2270b0a15dc0c64f758bae3dd27b8c20304c13dbe1de843d06260f727b4c0f301da00927b2cf2f00b2082a7a7c43d1cc52f2e2ea8bca9e6b00dc01c82469e5f084410584ef1f0d1dd616085810ee93b1621e8ec49e3316043048afe81d7110c2f6852b01d530fe22282bf187d3c5e1e284349e1b0a941794d2385ce348a60dc58718353b9e2c384411dcd3c161748fec9e07090426382449deb0b9c130418585ce06125b5c22716d53b9e06e8e629dcb090c2618bfc9dc70b441794edf88ce04d276ec5a504c51abe35782f29d8f10f41c74ec388ce03dc09a4ebf8c421bda6fbc1a71bed374e31a8dd29d6310b420f83de8d831b0435c47798096013c10540eb8ba21de42ad846909d603aa757cef505f13a861938db30076078a747c491092e153a738c0130046038a62bc2610b26315a72dc4e9037537861e1859d0aee3002629c2db08ba314c75b4b07962e06a45834dd7844e097a627c2b3189d374e37585dc9b7b2c240d48b189b6b18ec37b85f49b63151c5654d8f846e0a826c6c6e90c4225d26adc9910de1354e11385a504c134c6108820b09de34ae0278f868dc300b43704d298062091a693ce5d1d6d0616079818497b30bb45ec4d258b4a1de2691c5ab01ee098a5c0c4411701347e22e8ef299df0dfc2f04c87844e310c73485d5190d24a613e8273125133b615485de99bf16cc3034c87844e39a417285d7031931ee27585b698df05640f34c6b8a9a3b8a5ecc54d0a962f62633c58502be091a075ce6b01d5316e22c8f1898af17d4629ce5d024d2f8e0a78be28cb33adc32c8644989f178473d8b0e988f10647e941c38bae070c1504c43857a058c5ebc5850485026e04d8bd68ec7056428f856b0ec530de08882291ccd02e61598c37023502de05c80b6987f036404c4c379cf6194a619c9910c7130be02c818e9847034c06c8024983f39bc1794c1b857e3cd260bc2bd052a08dc0f14c139cbe04a456540ab852a0a1c14d80aa980b0a541438242816f02dc0124c01845615a25fec243048a00f40b54bf9900a201c24f4bf5845615dc7744be78b463f0a5f1c22900492f7e2c285c097b30af47338e770456127a5b3c43d06262d9c1ee41ff82520b5c0ff4bd7888a048a5e9c1810172083a055ce7701560a825e5c22b05412ee61508e770386127a5d6c03b064d2e7600e8100972711a41778606970303740914b7d8a9a127a5bdc3bf07b92dde0e1851c96e7152c28e4b6b85ce0a825b3c42b071d2d8e0af81ba96b3159c0b5803306d52d5618983e2831b127c2cf818d04c12d461138b2683d708dc0f5459f8b3e16a424f4121844e04825a6c15903752d260df81e4968b0d1467645cf8b9e3b9a32ac0450ca92cf61a68d8c896b12d46914b3989a634a20bec34902f92a3e2c38a8e9667133c7e84b2f8556046a595c1a11b792c9e15e8f4e964701147b74b1b855e3b722fac45d0be9243e16a890e8eef0b043bb4b0f85660422585c02d1aa52c0e0248dd28a93139c6eb44d9833e3afa1d1c3a309b207e428885488a03131428041078602041a2b3c0410acd2bfe2238ff895f706c46f04af986be3d9236bc05d0dad1af602086bc95eb0b6c72f8af188ba049a576c0db02452a3e1138f348beb0b6c2fa499185662bb24bac2b30235244e0bf8f3c921f1154772490188c20ba430148f7887211ca3eec457024d1f6e1728e5a8ef311a417786028eef16042f44773852a0a140ac81e48edf083410880711e5d1d8e15e8f0d04851d8615e81591e1a3d3a3aec5370bd91d462d08f8a8e7b0bbc78b472b870a0e2421a4715897e1cd21ccce970c7e0e62280c03f0a010ede1af83b68dff013476446c98222044c364466f80163ae2326c31306d5166e7578178872715fc2f5412b80a602ea03fc59b00fe2c3c1808111022604ac1c981490dfe00921c9c59b00fe2c3c39e864d160e2bd458181f5025619bc1c986ff80b62bea1c9c2910536082c0d9872a82570e4c095464d8b3604ac03f8b0f0602041c1c9c03715f101fe1c9859b16261cf457a8b07025619bc03f811102260d2c6c78b0302961c5457f864d16160bfc01d80250d17016457d464d96260d2c25a802d15f21b8457d43938b362c4c39e8af5025619bc03f8b1706ae0e4c5878369073e011c2698f7d065e1a2c58543938b362c4c58b8357160e1cf457a812b0cde01fc086811306021d440838b0303ea0e4c75f8b0b0c9a0e3432f86ff01391d465898b1706ae2c1c095800b00762c2c1b583931d622c0a355c4a706aa1aaa39ec73d0b37166c320c04b0c81166e3a88433009e0134028834300fe1d747be8bb9008619bc03f834b06ae)))) (q (q (ReplayFast.packedGroup 6 0x166e26a859a97b30a5481e46d3859e114477746438ba62f6231ec40509ca143a23ec2c108763fa21e8c2bd1cce070c2a943b7809a3eb2099c5bd02660d0c1db86491c490ede2de81331b5a0d0c712864906a2368a099cfb10b7a04cc1e8834b076e335c0d78e02876f0edc6af8cc287a338240d78d5f19ad04ce66d82ff1f6206541a184050b7613942de8f2319ae00d40d88af9064a318c0998e4f02f638ec70b84b31afe0f446d6847d0b3a0fd479f872b070e0dbc72481e7093e07443b2447d8dfe093436a864b0c7e376c0618d0e826716f47918cd715f210141a18035064a10f47d881b119b606542dd834b1c26369c09983f518ee398a099c34b1c8635ec1a18de3046a12cc23e8cd7006a0c941e5813318ed11f60a98ddb03a2342c7be8e3e826718f432185570da615c423e8b231b4e35040998fce98ef0d0c66b8035064a0f446f18c63087a3cfc239872b070e38fc0f381d113460ebc4d74c6398ee0d2c6314f238b7a0d0c32483b71959336e1a185bd18f20d2c63286491791335e66d834b19ad32de65b8cc29c4b3894194834b1e45389671283511e453ec620284e50686143a709c3b71c2537e60cc8df89e4b138479246c3870200ac3618fb09e4738bc1a38e3a983f3c8c08b4a4b8de21b9430e4933983e3952319c6330b56169455246339496168c528440985a2115431990a2880b420c2858509080a24fc13e8a6a880b16ec25d850b2106101413e90e0880b24cc20289650b5609cc4954405880a10248678968a1c324cc13a8a470b56103454150df80a201aa86ec27d123d422e227908b1fc5436e13e896ea1b310dc1ee50d1883a3b1a65bc199196d1076215841d07b9420e868850b097a14242dd85bd2105435e22f8f4ca1ab108c2395083828209ec8658cc108262852660d083146d32d665a81991981434e21e83dca04b005c8124eaf856e3aba868c5090a16050449f841312d1433e4af840d086e0f741de8964a19b2bd435250cb856a42b417c4f6388723d8c23950c9886e398a818c6a70c5e1b94587861d00fa40c2863c975218b3ddc09350c3965e3ddc3ee4fef8c2a3fba858c581216141c630a90708c030bb430050c189ce0ce2828c50506c13e8e295851c8b1314c42c485ee8677011c19d457d858a15f25b9c1c716e5316e16c8c5a951f0afc547429b84624142144c29b00fe147c14481e88edf3e8c3b74675868a19d2827c111209d2a6e2058413081e2a6a85fcd8b0481132e15885de82cb05942654cb38352068c6594ebf9d7e395285ecf771ca942ee26283269cf739ec1c150b9859e1f7285bc0591e75331e353846c867f016c19f46ef8dde11b25d6c4f5093d26562098994871b0e345d64cc5999233141a48cc6a16b10ac20e83e0a1670abc08d50b1858217ba845d08b0ded42be2278fe2a15b0a341418242a157113c1688eee8197032c07150a582924292854c4470bdd429e16885ce97030afc5c04f8387823e0a082c3c1020933a61158ce896d7043c5b54cbf93221a9a65cccbf197142960a681e4a1470aa477150a18986150284fcd91067934360e881cf1a19427625c84bd0485199625d832484a31994128509b881e224253cc40f081629e284cc2dd05be0f622c5c2c10b1617ba65fc1a9033a32fa84bc443071d425615f8be3048a090c0a48c22a11f0524847502fa05e1ed2047c08f00493e0e1148f82a127130c6ef50918b1e090a5dcc2bd1771181e1418606a11f052c0d950558c5e2c6a5d6c4c1175916b617485ad20a920f615382a5055220f2377c6ef024d3f562e982271fa932e665c81a11991423602980551bad422e350846c8d5f0aa43578ceca1131144167908788da1bbc0854b9d802a2e72842cb2f1eee40ba815c575205539be58d8e6f1e1903ae17780eaa08f10fc8234f45897e14f20b4c56702d23d1419e508384f625a282cc2b30c5e1b9458785e100fa4162840c4b71d0941fe0bf81910fb541f6261816ea0f711041ef457d8a6615f42f44aed846a35a2075c10f0ba639dc075409b8586026a04bc4410586025c5764ead80b23ab283cc1231b76078a83bc4671ea141d62d580fca0e70aec16e8ff6a0e30aec1c9506f83f637e2836c03d03c512060a3848102ed41ae15485e08acb13c42b25069835e171a62bc2e502fe0b6c22e8c56a0cf16ac2e1501395ca404c4d7475d858a1d72832c2c50ae617aa831c2c5054141862618538a0bf01e41ba505d8b463d4282dc5a50c0d416628f81e6a0af0b8c30882f8a06b0b7c15b9034a0ab08bc130505382fe0b947405051878e15a2827c5d504620a82826c4930932153a32cce5f0dda1962326c50d0c993f865978e7b1fc11ac62b686b0a09705240a581b4872710fc1c94db19b622b9a7fbc61505f136c66d889fa8bcf110c2f34cdf836a3fdc0dc45e78a6215f42f345ed85d2337a052c4430bda17ac295853101494126273849ea08f15fc2f350458c123492761c2e71d853dc614a8f70a08714340dc504185ca05fc80e863b0dee17d475b85930a8a3fc254ac2dd0c22169454a4ff780663fda81bc4c3206d40fe0c5820aa07b094c105503b845a0a8281cc575095d40de019816ca06b06fc73c86f10c721962819c4bd03cd40c628f833c9cf30acc31786e51cf1196616d8658a05f0b4c3ee4e79961e39e42f04629808218a2816c2df05f1) (q (ReplayFast.packedGroup 6 0x127c5848b050bae174c022828102e90ac62eb85d506024122140c29d052615140fb820d0ee107ce004902083e30e0478541758a9e2c82054c597178d028e5868045868e2c42004c009068601140548e91014502a60ba8045001202a41a78bb6815305d40048343084e10b4054417582ea0024022817986aa0d5c61e4175835605d46f184ed00120d0c324804506ae0a74149820d0532098463a8c1d17fe31c412781f7139105d602280a3001105ce1a783551871028e1a7835718a1011600481b1008a31541a58c68808b06c40228bbe80db175c2e981f2808b06c40d58c0300120d0c2eb829d0526174c14c86491906098412780450182082c0f98c6916fe31fc1d089c2808b06c461081ab180607dc0fa8c7f03e22dfa004c1b1001201b40228c5480db00240d8819502f2155c0d58c0318423c1c2e9804909c22c0c36a8f251b122c8c0f7824d01460fa47af8c7e808b00240d8819502f2155c0d58c0318422efc2ea85d300da2dfc0fa8045164605d479484cd049a0de4641406d836206ac0048c211abe0c040ca81790aae300c2eb829d08620a7c2138293083e05240f8820d18fe136c0fb817700da093c2b28c8280db310420f842d098e32041ee83cd13e500260bc8557035606541498299001211d435b8e9700da097c0b984d509b2175421385d3085a2d940258281178e0ac45db83fb009216dc6c484eb17850ac62eb8431053e109c20f8149060213c42b28de30986131c5da8bc1178a361c5dd4281884e10b42c9824f1f2a0ff40bb8bb703ee3f345e1417383562ebc036c1ab00da133426a82b11a8101b60ca81ab02f200242ab85d50ba605cc03684d91f7e0934051828109e20de61fb85b685033c1c0ca85571b123efc12684d908621754213841f0ba610b414085b709d603045c1428187d20cc411fc0c116f1028e0ca81790aae3ca40608b8680db05cc0ca81ab02f200247838293053201b45fd833107d208fc0ad82610145056e2eb829d0526174c275815b0ab108fe6858280814706ac37f8b9080db06ac0b9819502f2002423a86b71d2e189c01982930532052411f826105622e442768c0b0602013437f8eab200e049403680ad16da07e405142b183560c0401985d70baa107c21681491bc6127c263815f0dce2e4211fc3010bae10c414f8427083e052427885651bc6130c2638bf717fe301c6c38c0c82e705cc11f80690c9108fe0ca81ab02f200242ab82b1018208fa158c1ab17f6011c140c0c116d905ce0ca81ab02f200242ab8173018208fc5fd804716d908fe26c804916f1088e5ff804918a105ce060817283e301a46df417383e206540d58179001211d435c865f053a0a4c1058173032a088a0b9c173050107c614c829303560984000819502f200242ab85d7053a174c0f8820b047e0a0426c81f703e62e12140c5d70ba62db40fc81f3181507c61808299052606ac130819502f211d435b8e970aae175c14e85d5029207c40bb823f041a13b41bc849f17ee130c5ff8f01180d08fe03489be83e306540d581790012175c2e981ef03e2303c0fb8c9103e713b42ac41f185320a4c0d582610ba607c40348dbf14a208fc60541f180d206540d881ab02f200240f881f303ee0a641498261013e0ca423a86b70d7e3e142e585d10ba636fc5278a5115de17142b58a491bda116462d83e90de21bd42cc86e50c3e11fc23c855f07520a041b682b10a52176a004c55705260a645f984d5176611d435b8e9709020984618824f1e521b540bb804518322dc42e98009182a0d6c1bc8a51185208fe2a38a488013000401980091eaa2e541e58c2d047e3cda240c55708ea1adc74b8f070bae10c414f8427083e05242408c19060213c42b28de30986131c60a8c1d184a361c61644818ba62c0c36a8f2503de09341f48f5f18521a8c0608b7082f306c40ca86b502f211d461041798d6a19dc0d581b1032a0a4c14c84751806120462a804902f2164c1278f2904c22efc6db86510d123c941f480ff025a2dfc1cf8c6882f306c40d581950d6a11d460186770902315427080490292320c70481790ca21a2479283e91c7613ac6f18c411c26385a71dcc0318fe096c6344e178bae175420f85d30b6e127c64285b9205232041e680690f91384e0d8819503561ad423a8c030cee120462a84e1009238240bc86510d123c941f48c8300661754149841f0ba60a642168483098e057c2db825f173e1b9e06386e69c1306c464181ab1806175c2e981ef03ee31fc27585589bc7175c2ea814905fe132424f4d8789560f341bd830a890306c40d585d708620a7c213841f02920c046af8c410902320c2b284a10986131c63e8c81079a0c2c1bd8c68890306c40d58d5f18820bec1808c03032a175c2ea82930ba60a640a4859309be093c1308de3093e128426184c718fa32042ae848118fe361c701c1ef0ab1361e601824f09be01440ca81770c9e1a7c6c38598890307dc28884809bc7300c127829d052613b41068c7f03ee26fc1998bbf0dfe2e7a6afc3011806175c14e84310baa0a7c2138293083e0a640a484c906b6159424f8c8304c213b4127820d18fe07dc4df46838d063d846454d4189a613545fd4d0b9e0e155c26c8c0b0dbe2fea66dc045033e07d42cd4cd7898a432263bc3cd096215c226ec3eb09ba1662631c34506f612b419780011e15) (ReplayFast.packedGroup 6 0x2ccc35b86b50d7e149c60e81a90e8e186c2ae856d18ea247c0b18564800b05f40a485d50bae000c628830109da127c0b181ad18d20e8c23d81cd08fe002423a86b7183a001426a8bff074e07bc68a400598e630f474b8c69094e0bec20f85d1085a0f747aa83cd000a0c2c4b0891d0a421ac223dc009076b36ec5cd417d800631440d68c69090200241458299042e31b40be8c731b7639944988b1482fb15ac0be42178bae1744850417d874631cc61e841f0ba210b41ee83cd128e240c29289608007000c0be821718d20e8e0d48c1c842f120425e8683097a000c0be85d70baa052410b849f09d22ffc0ce8c1c842f00240098ce30006085c0be829d051607a460e800900360a74149819d162a2ffc05e82110ccd085e2eb84e30ba6153a001c5d70ba6187c2ca861f0746000c1bd837d09021aec63e8741014f175c14e82930ba6153c2aa84ef0415000e30f847f00121b9c001867f16a61cec3a08b3080071b9c1d1817d08fe1d1463e8c2116a6000c5bf80bd1631000e2568047073e0ed433a86970d2a000c35f8e971e0e189c63180a708f6085c29447458c3e1b9c0be847f0e821cec0d48b708e8305f400482070e821d1405e8b048e8b05f40cf80bd16111d065a1819f167d1cee1cf8f9904991b9e30f83a302fa1b9c36a800918422dc4103873783422fca373c3a30c3e05f423f80090daa1b9c5bf8207033a300a373c4d31fb11b56023839f16891a1e5bf8b71033e2db230fc6870746120423f85d70baa052435d8c8906f61b5463f84bd0fca187c54846d58d0e05f4363c1a918511a1e24083a30d0e0e7436386bb18fa120435d817d0352309234cc69907691a1e1ce85d70baa052425e86870fe2127a343c4bd073a175c2e884e90a721b1c14e8293041a1a1a363c37b15611a1e6038c250aaf07dc4f543a38902175c2e88557188212f41d1853918890e8e61e86c718920e741d18c3d09022ac41bf8687168d1b1e1d1851f0aae310425e80090bae0a742ea828b0292138c24f801302d607a4343c0bd16190e8e2ab8c41187a11fc5ba839f0d8e1a1c1d18c148d8f011c2eb85d3065e1b7c266854f18910e8e2eb85d30d8e0e8c624859589c6153a2abc17d03523052126c047073e3b6a0bec17d001211fc49f832906c1051e783855705fa051c36a8f250b2a165c30d89730a42253a0bec17d08fe00240a484bd049a30f42eb85d50e6e127c2718c49073a24da126c4bd0012175c2ea81490e96187a0bec009083e10b41268dbb07ba05f20f8c009191619fc5ae417d82fa07c458a46838bae174429c41f182fa093460e84810d7600246dd803d08fe0a7414581f118d2338c258c0c303d107c66368c730962134c34186b71d2e07c40618b4e83e300ac0f846bb8bae1744830417d801209346dd84810bae174435d837b02fa12f429c84bd08fe00242eb85d50292322c61286e7093e13a42718c0704b63222373c3cd0e7d05f61be837b02fa1b9c57980090cfe2c72373c009076e1b9a0bec37b06fa00f419483650e7605f477c86e781862cda0bec37d001236ec01e86e7091205ac09f80910e8a03045a98b31075a011c0be473b807a00240b684c30deb030c5ab46e7853a10c403190950106030403d46bb8012120439d847f126a0ca42eb85d502920d8425e861e8d472e8433f8b34849b0ca423f80090516174414c81491d62093426384bd1e062e941b08680849b0ca42eb85d5084e10b412683f9174e0fac3a0893b20a2127a126c6a3049a2e34270856317211a8e75883290bae1754213842d0d460fec2b18b910dce3c945cf86890d762caa373c5d70baa139424f873f0b760f345d246a38e8224ec24f84e506c109362ea85d307d22e342b18b9100921a8c1978db70d12093435d85b7165613945cf46a39736175c2e9839d1d062e8a340c941127215bc48d4677952e151c556461f8a0a127a240c0090862107c1c8867f071d11fe23f848116220d2c58a45db85160a642c3824488ff11fc2408293053a012c027820b009a174c2aa861f18a22de45fd8c1918ba0e842ed461f85260a741058baf17662eec5b2839f0bb707d44f5447f868611fa2afc3570696315226dc4db06a20d1c62844db98720d2c61e4481868607cc24044d983ee24520f9c00903e512060d68281163101165908b05053a0a4c1068b09033e011223fc00919f507ce0288cfa835b052425e82b0808b07dc4864009808a06b41a18f5303e6002458843a98bae17541808bac835b07cc02281ad0012175c2ea814916322c4418084f51bc6127c26184c7163a065459284750d6e3a5c5868d87162907ce0048481161a2c5402281ad00122c64253847f09a6065459c89990d6e1ad45798e971e0e07cc59084d918c60ea42618b1c89b313bc2eb85d3073e15641048af68753134c2eb85d11db6318c0008b1d07521a020f9c045035a002458c84a7032a2ce435a8f070d6e3a5c269899915e611fc2eb85d1073a2cf46318001163a07cc34043a983c20ea2240c47f008a06b40048b1909a606542eb85d505fe13246f18f1d0306061c59084750d6a3c1c36f8af715fa2c541ce8dd11e1111fe02281ad00122c641948f1116290ea61bb854086f317542e984f304ba16da140c357162907ce1bb84c303c215020bac6190b8101160f9800902922c6425e85071bc62c3415885d70baa))) (q (q (ReplayFast.packedGroup 6 0x3d82025c02b08fe000c6f180090c5208cc63984a5009631c435b86cf0ae2157463a84f109e631445ff8bf11839012e27684ef09d63144111804b18e901162d383f8805701140018de303e213cc0f68003005601b400486290ba2174c14c81f312ca085c60d820712ae256449388231496243a103c02b0012000c0f88de309d613c4036847f040e08fc35d425b925a09cc492423f862624fa10bc1f1000616a46f1420798b20e7464441f38006378c2d381f18056011427c800300123b4c31441ed83521cda0a3c35b1e9500ae022802b0012000c2b381cd1bc6132417f847f0bae175421385d3085a10040a38f1d09e60fe40f6897112aa25940be81f10a8e34520f6c0030992051c02285d705fe175478e86c700061324015840103da0e741d0823e83e331741f58c9083db011400184c9005610046f1814709e6109c21683f9159206a40becc1907d630c20a3c003099200ac200804509f2378c004829d0526051c10684f702fa07b439b417d8b26169c0be41ed835201120bec5cb0ba6257c4b88955122a259422c854705b20eec62e8aef0bf20e6c20b4147884e000c264802b080210b46f184eb07f2011427c8009028e36ec2e2414797322e545d38b9107d6067c4b2404b8aba3dac7968570808b00ac001804b06be30840228c551bc6132417f847f0bae1754213842d028e300c78e84f318fe320c1fc839d07d62b22025c02b008a000c6f180090c52010423f8293053236440258c5509ca13a4630826117f6093c526404b8bb60edc035804b009e029c0be8baf1766067449b4147833a3e5412d8c8309d631fa022c00306b607ca015c02b0006378c26482ff0012175c218829f084e0a4c20f829902922c440d683a90aca13b458c8b0504c22ca4127804480570ca40018de3005613a41b48dbd001211fc49f402b8006378c015829d05262c245828b1909c60834590839d0aad00ae23f802b16122c14590819f04b500ae0018de309d611fc582802b165101b60018de3099200240a481ed03e2051c0368b10828f2c2458c829d05260ea42768b05164208340cf84d880db002400185670a3e0a7414581e908fe378c0f681f11632128c58484cd0ba2174c1948207160a01b40cf84eb09fa2ca435a8095028d081e0f681f10012000c26482ff0bae175478e8b21073a36f44aa41f18012000c2b3851f053a0a2c25841ed8012000c2b3851f053a0a2c0f48de3099a11fc0d684e309d201b404a8af882fb0e7c1ce8b8480db2c445848b21160a14441ce81f70d9619e2015c1a11f2900161f58964800700142408003053a0a2c0a4802b097a06b461c8b1115f601b462c81e906f607b462e8ab1017a05f20f6c5d70baa138c3f2849e80db120435d402b800601b40158b1082fb0e845bc402b8006002423f8005187231540158c59183205f40618b4a82fb129c3618c2702fa31741038b788057000c61c8005090211fc004867f042e2d2c60c81cd00560df436c867b1d2e189435b808116f205f41038c5d03523eda0becbfb1a820bea036c00500120524036817d03da2c74586867f09860c2c57983a91612133c17d8b0483db07b40f8830b0dea07b40f8830b094e001436c8e970d6e014423f84fb09aa11ec603430b8602001400485d70baa052433f84c30752127c26684ed16b630a460582fb833e26620f8c3010bae17540a48c451892130c276849e83db120423f814903da31142618217075230540e68bf7033e07dc68a41ed899e001423f8009094e13ec35b8e970db207b40f88dbb0d4507b623f84cf000a129c27d86b71d2e1b6400481491eaa000437a867f09860ea45a186ab167d05f60368301000a120400485d7053a1754149814918fa310433f84c316a60ea424f8c2106fa300c2768c7f041a07dc0ce891080db11fc0be82fb00da31040608b7f018630846138b5280db0c2c62484a308fe0e9c5fb84d509f61ae432f8c150946336c0cf8b7500da02f40f781ed168d0e9e00483a703de305423f81a91a2a074c263c0c3168d0c2e185805108f705241d484c70012040c27a8fcb1d450c2e002837b0602120423f80090bae175420f842d02921484276849f098e11ec1858c0c88f71354293819f08f630b2293c4d509da128c2eb85d309fa1adc74b8f010002380c2cd4521981630a40cf894c85f70bec002447b9fa21adc74b8d8688eb07bc036417d800a05f417dcb0d06f612040048dbd129905f6002848108fe002417d84a308f614841bd86c30a4e02f423a84c702fa2d72293c94d0a8a0a741498211074e27940fc86868a43128c2a2829d0526148405e821116ea0e9c66d8bf68a43147c14e828b03d22d1c1bf81d3133511ee002848108f6131c290417d82fa361a290c41f085a3054616837b061511ee01980050a8a120400482930ba605241d4816b182a3a041bd8abf13ca151c5584475806600240b581cd0946001423f8475168e0dfc59986c11f2511d6019800902d6073426784a3000a11fc1bd8f930d7e1adc7e842fb800a31041bd8c211882120420f842d05f6131c640830b87ba0f3455b42fb88fe1204548854500120a4c0a483a916b2300c74081f713c905f674b86b7166500162eb85d1090200148308c6c800b05f40e68c3d000631440d68c69094e0bec180847f0012175c218829f084e107c0a4847b18e600146388511099e) (ReplayFast.packedGroup 6 0x172c312401382721c9416d8141100e11441c7801301d211b43528e5f0dda042c04f86f307021dfa1c7c0130282201c1d1813d090218921c0cc5b0fe10c0e16e8d2e860334d48378e1a85f70b7c74042078122078a0f9c2db0fb9042665881a3033237da00dc2bb1fed004e009830105f6004c1c7830100361d6c03e830305fe04f438482af040e04243ea862d0886425c72f851f00fe39ac224813920e607ca180c30305fe0e442d4833c8027118c17f830106c2125c244853d0cfe0d0c18082ff06c62bec0bd801307761a0c71485bf1c8e37a470a40138cfe0bfc180836315f605ec24b84890a7a1854009401f83aa073c70a401380260bfc00f8feb1c9202741c086791a1d1a0e24b84890a7a0eec724467f82820e8c403438f8282201c20f85d1092e122429d9003071d19ee0018bd5079a2faa33cc1d50ebd1506001817b03a230721c7c4970ba212242a0841f071e0eec636461f853a187a33ac2cb05f1197e05a8ec28c6733841be8d4a8c570ad467b462983a233f2313c2d50b9d16a624b84890b5214f2312c70d040e20321ddc3bb1019048e04881228c3f000c0f2460b85823f9a2edc2af03a60422281c60d0576140a074c277100e03a474745cb8576183417c45a9888614ea011c02300260bfc1828e7107e20382074c0e908161ffa1c7c30305fe0e3c1d1459b8c220b8c27e4595854e1b4a2b6c61119ed159635285579cbe394a294c3ad08d9149e17782128a43113422887208a231a4c597450385c60be227ec2b505f107fe10c81bd014207fa27dc30305fe1114049839089ef024c5c044dd844e129226cc4450126048a26ac2ff060a41ea267c2c7024512ce15a8fda8963110c3ba44a58b020b04122449b844e0ba476e448186060bfc29b80951d190e0671783811a1d11c616e825e882f0564123439b85d2354a17dc30105fe030c1b1416d836205b213bc47100360c0c182839b0ba210ec20b861308fa120417d843508be050409f849b0a1a09dc40187270e221f0c3cd82cf218509de25182770f1e09e43db44a38e3209e438e427785b6128c383870304ee1bea251d0c30f29126e38f87d90f0e1f34384849185b6430a240c42908e5105e21d85d106060c1420b447f9c6a392c7ca8e0688f710ec230860b08e50e6e00d880d073604fc386447186020bfc1b0846380361f42225c45f07f1105e087846287771f9429287668617117c1fd406d9c2237140ea8cfe80930b7c787401b86160d0c248848905fe11ec00d806d069611c428785bf032a06bc2de8e2b1bfa38b42ae8049077501b600d847b06160d0c248848906020bfc238850f0b7e06c40d785bd1c42112c20b8dfa80370c2c1a1801b00260d1c1a8806d00d511ee18082ff1c4911c618082ff08e2387c1ab8e1c88e30d3c1a58e2688c7118c21a444b86020bfc7784401868e0d3c66840e988ca03a21d4c45105a61bba103c20706020bfc1d48e2506161004036835106ae387c0d881af17b637ec2df81331c42105e7118235049e1e543d290ad1da101b6185830105fe065470e83551c6606c40bd830105fe38741aa8e331c4a16fc0998e371c7208d42ae806c8803081c185830105fe38940ca834b068e0d3c71381af1bfa01242df81331c5638b42ae83bb9e52093c327869f09b90ed623381428753081c1a1801b002601ac103830b86020bfc11f8ccd0696333a11fc351068e334a10bce7b1635081e11f820706160e6c10b87f687370c2c1cd830105fe0d8c034823f042e1cfc0a0827d0f650dfe6c6861c86170c2c10383b481d30c0418280e8840f081c1d483bb06fe0bfc81843bb847e0eec353862f0dca2c3c1c0861c8777081c1d4c46d08920ea21bfc207197e11b42248301060a11b4225844f0fc203a43f4423f840e08fc24b84910912126c5fc820705fe0dfc71743a986020c14225844d089e1fb407487f286ff081c1cd830105fe0c144c883610d4e16f42368449089611341fc87ec86f732fc236423f85fe38bc61e8c3b0751081e1cd820705fe0c041b183b506f610e411f437b822a008c009830b01c6176424b848905fe14e43f2837b1ae6030c1bf8ce4876b125c248848909362fe21d4c46f08e239aa1d3c2b30c5e1b946778b0e840f103c3fd820707471fc41d687e487370e6c3e78301060a0e8c65f846d0892112c22787cd01d21f621d1c39b0f9e1f1c1d687c5040e103c3e4437b86fa0dec627439b86020c140a0813b0f561c7c4ba862d1cbe42e43e6827308be2bd431983f886170c2c188c56b01710c2e17f830521b10bee2e984611cd508fe18182ff20060e4428f822380fa313a10bc3cd0171081e18182ff060a10f41ee8ec7072215ac28f807d1ba507ce38f8ef30f3d07c62898517042106b6241848d0a79020612781f702ed01b6259802d183e31da014c1cf00520dfc0aa8eff0101012e1ef8f8907c100ae1d883af156100260168310800b010400181070c55000e2168427001211fc00184c91bc600ac02583cb183a01b463481a9035a13d42798c5118ea0fe400241ad835a100458a41ad97fe06a462882231f2a1aa463a84eb18e101b60158003183a378c23f81ad09ca13a46288c750a062ffa025c02b0006378c2138293053210b40258c69035a139427483f904c22eec5cd86ff1629012e0158009076a00ac0018de3099a11fc639804b0746)) (q (ReplayFast.packedGroup 6 0x175c2ea802d0982127c27985c4805b00a425480a3015213e40168c591916134c7a182350d6e1ad431f8f070b8a045c0008bc106620fa41bc402d80060a641458243005212a40518009015200b409884db1e8600fc35b863f02aa0202041c0c71f750206009814b046a2d745e28059018e020c012402d80060a64145824301522852004c0a9014600a4040815b02e612a40048c39034e3d0c35b863f161a30545a084c68013069c6a8802d0952175421385d1085a2c4459284b51e8608cc35b8e970c7e0024585872d0796164425f85b9163a0fe4594852507d62a8a016c1a71aa212a40168c5f02f21adc61585b918c105e65cc817d176d00b60d38d51095217542e884b51e8608cc35b8e9700120f2c0bc81a5174a16e42c884bf005906960be8bba82f312a47a186b70d6a3c1c58f824d02f22cdc59a817d818e00c41cc4179817a2d943708b6082e7004c0a580030862109c20f842d17aa299c253817b17a206a459c8b1f0d6a2cec5c78f07006e09345d58b6900e237520adcf53014500b65d08b95174e134401640a98052028c1a783571ea63142051c02901460a0401484f90006028c0db81ed127d028e01484f9000607b40da80a9127e00d414982990146097c00184f9036a07b4213842d02b605cc86f83fa82e70a6401a84ad0526097c2eb85d50ba2174c2db8483064614ec218841f17b9056e27c85c5085a109c1fe84ad09f2175c2e88d8b1fa63d2c26f85d311f6242c4828597174d02a604080290146000c27c81b503da056c2dc81790ba6250c149829904be248c213842d07fa02a449d415b853200a4051800309f206d40f6828b083e1744216824307ba056c3408bc482b705e401440a3800613e40da81ed0516107c14c842d076e09040ad83df02fa136c48d891d02e61924051417d876e10b420f815b07be000c14c828b04820a7421885d50ba2164425f81e504ce00bc0538397120623fc47e8309172d04c611a8c5e81470a64149826100060a2c121867b02620f3460680a3192904c614c829304c22fdc62580a383321a42014c1a500521754040855f0b7e000c2eb829d051613ec05184b703ca2c240bb8003160213840988b2482ef000c0bb40a38baa175c27d80a30926143a0bbc1a31601028e00985d50bae13ec74e85bd0ba20ac424f84e9014612b423c8b09095a13a414e8293041a11d2051c29d05263a7410685bf0006174c051817702fa2fa46478de9189113ee009908f09f5157e001828b053215062df82428a43000c5e88235185905de0bb8c1889b7000c5c78235174911e625b853a814f000c23c8bd1168607546124029834a0a74149802909b613a40d78c2f0182029c10844db810200a4149829909b616f413044db802601342eb85d50a42150403585070a1604ec26d849e8a8304ec7a445218bae17542e885d30a423d2409c86188a43004c026806b0a0e142c30c849f0272136e01080fa805302042de82930532098c014847f89d206bc6954029818210b421383fd000600a400381a303322fca014c427085a0ff400180c3000e376423f84bb096e00a223fcdd908620a74145800303c6175c20f85d10a760e5457c802989b6109c218829d0526082c20f85d3085a029c0be8c2908fe2e0c5ad8029191113ee2838fa8834b2e7c58c8003034a06d4027904b002600c414e84310182030c03d8025018e2efa0d2cb19173e0edc5df419f800606940cf8bcc832f06940cb8c0289bf157c26f44e180062c040e88b1c89bf150463644798006137c23c8be489bf07440e78b56895b000c14e828b03c63df430f402d895a00b40e8901888f3074c59d447580062c145808b21163a07dc0e88978873b2b244fb854715c505f633b89dc82ef10b421383f902fa3074614834b073a2a4a0adc03504cd02065968081009a2f22040c08118223d4c009814b00062fbc61a81a305160a4c17c85d7053a1754213842d18ca056c5e4817707f213cc2b1825d093e06bc2e484bf098a321464681e5189a074425a898304d6262a0bbcc6502b62f240018bef186a068c1bc8c9707d641a449d415b8026052c2eb85d5069e0d1c6428c4d09d212ec24f4081979230d4040864b0c9e18fc34f815b0c92325c26f824f0b8e000c5f786cd07d2166423c8ddb01862d7a0adcc35010219443448c6508ea056c64984e10dbe05da270c34b18f111d60b8842705260a64216826107f21bfc5d4415b82e2056a040c00317de068c0408c6509c22c8c0bbc0c1171102060018bef0346192464b84df049e02040bb8475192513560df87db05ca0a84489807f00a6147c1c781e48947004c17281bf044e39a461b81130512409c012908d207d125e14a8287048112266f7817a811f004c043808e8117004c0458dc68107020c070448189022574205895a8903103c231c40712c5042e53c810a8777004c2618734871f004c3648026860b003c7a3402b80562a4217fc0130b5a2df213bc3b1075a2a5a085ca7b080e2a0206ec40f1355008e62d8e5d0251004e06e8013026e0e3c17f830500460f7a074c0b505d63a9a06ec013026e0e3c21f86248027037400982770286201c29080e904ee201c2ab86a509f6042a06ec01304ee050c1c784d501ba128a1c7c277071d0e8e1758ece871f201c20787fa870311842ff410b874611b2074c7bd0027004c40882e3027a) (ReplayFast.packedGroup 6 0xf2c2c880210022038414c87010e1e15bc6c2429985961e0c38b8e550c5a397c14c87811de6116c3c44299859e0a62165c23f059615bc08142cb8916127411f83cb0b223612158c2cb0e0109066508c9f068a328a11fc13f0482004401080e1056208fc17082fb028209e43d842fb880e0aac08d862d1cbe184c21d847308f6112422f88011de61e843f586450252027c3bd82e520110b861208141059709e438242b1848204ec13c81410e35093e817879c8483090409f814b029e0a5c2d582611a46093c38b42978f02078415d81ec849f184c09f828305960a5c3168e5f049e0a661bc8af10f310906120878b080e1e3214bc7010ba205340a78163054239543c182dd049f07843c04241802200847fd80e1047f184c21d857f21aa0f8211bc46520b9078601081b70032078407d813903db09bc139878283c3008400881b701c2058c0a5814d029e2e3415082cb04de09cc3c182df05c20b8c3b587170f32117468f8d470c76093c37b8d4903ee17e20b1c0210032043c0b180fb002204340db80e11715058e148810f02960064010814f02c506de0088021029e052412182410b0e038a0d2c7d30fae1ea420487ca82c7097c0b0d07504c1040e3cb82790f7d01560bf8ed08073044408980250dfa402201bc2df056a0be40f781cd037e00dc01c842f052e10a41448241048a05640d285bf0ef2040c2dc8b070282025405f820b00b2100c02a8cab0816252c4a983ab176234545de4055929225444b183ad195500e602a809505320b7c0df81e11cb2058c02a8c37007206dc0f6854502c239a409c8237047e0eb446c8abf1a4e294a11fcacf14ae349c46e4237837e0a6402a82df056a39dc61b80c3017e055410580591955078602a82df037e0ad45e5803703c2091c25f80bf043f08440c6820a82c30b7c15a82f90c2a015416f82991cce39a415a8c37037e0be40b08e590ee6058c01c81b70a8a07b430b813915ce314c46382751145058602a8095006e01540f08247097e0b7c29c80bf03e1015614c8e6905be399c0df82b51cda078c0b08055056202bc7974055856a06fc16f8bcb00aa02cc23a40558de6015417d4037837e0a6415a82df006e305c14482a08207015c02e820a806f0b7c0df80371cb20ad414c8237054206943bc80bf0d16082a01bc03705320b7c61b81bf036e0ad428f851300fe2f2c08184c1017e137a0a9c23f08023332081c1bf05be134405f820b096e120c25082990a3e01fc73481e1039a08cc0f7810301862d32081c2f11a56040c1b284e109f2087c32e863f02a6122449f44f9998a24fa270ccb31992069c65744d185be0a6428f807f037e0ad45e58037186e06dc2898131017e012214cc2b50532000c121858709a1137e098820a89a30b7c15a82f9028204f426882990006090c2eb829d0ba216fc2dc84df0c3e1d3c0f144df8532000c12082430bae0a742e88fd309be029c8138f6d018602fc0718d2f0376005c79744df8ad6174426f80b91362103c4d444df906a103c41c44d18532000c5eb44cd844e3f92265c2cd043239ba263c62f1ca9127e0e38fa287bf04f4523849f098e29745c083de898f04fc2078a60893f024c24f8a52896b11b41d68a56893f04f4523813f093d12b629282f28953398409444a7878a03bc1fe42f385523ebc1794099858e111c06d8098893f298452b844d075a11b43528e5f026e394c4644475837e11d2247c1bf1d4e11d61058e750776078a218c3e10fbe0f72216c4471fd62bfc1cb8f44883f117c23943eb8b0e170a1efc279140d076e0ed81df05410f366ce824f1b250ede2f584190842180c73b81a882f31234113848f090605e21ccc56721260cf21cbc2c520ca15f474c852d022d0de62d289008663138c770432b80ae3aea187c45f061d0c2603a83748027004c6ea42fd80262ee216ac0130b150ac60098be28527004c6114281802640aa128c0131ed1029600980a4849b004c7bc422580262df20f6c0130c8502ae00980aa83cb004c64341b780261dba0d4c0130ea1069600986c8831b004c39a417d80261c520bcc013031905ce009859e82db004c803415b80263aa20aac0131fbd05160098f2a8263004c78e41178026127a012c013004902de75c848d06e902a623285a30bfd028e0288fb4810300f433e4043806605b2016c24f175d00a60018bed046a3252004c0350641000600080290006069c0d48bd08003028c7a98013001202a4051814b005213e400185d708621754213841f085a000453384d3005a020408b84f3093e173425084db1e8600fc35a8f0706622eac02180471e6209740638b69016e3aaa08bc0030b8a362c5c740818146000421684310006109c20f8a67005a00a400480a909f20a2c14c80810b260fe450890bf0b89020600980a3000210b42188003084e107c533802d0052134c17e80090152052c0b885d70baa0a2c2e885d305322fb4279849f0b9a128426082431e860cac5f28785142e286450886b508b20fec2d58f3114062d2416a897b04a2148c112861a805b000c1f483eb17da0de45d54001802600a425480a3015217542eb814b001200b4262849f099a13fc35a8f070d6e18fc2e88d8b085a109c27983f90ad6174c5d38b991ed60fac000893b154a2a8c19581450306132c4ed86e30dda316a016c0130052028c004814b09f2))))) (q (q (q (ReplayFast.packedGroup 6 0x100616285d105ca06fc1448ed7091d0fd685e8e52803f007c680427785d23dc20edc00303b500ae13b802a8103000c04043cd851a2f621bcc0030cf90d9623384a6860f0b7476842fb886e3bf215cc4430b1102ae14780aa8547000c678429d87be21aa14cc60f06f1010e25e8042849b14bc5bb423d858641e211ac2e5049902ae14e80aa83c308bc2b441578c120e4a024c2e30c22084a016c2b90932124c0a5814d029e05240248157056e42940f1851f00fe08d40b181a50aa20b7417a81e1017e00b46a281f51c19078615b814d02921db410381e0846b05340a785d305c60a820b1c2b70545055e15c814d0292058c8528e59058a0b0c11e814903ce01f485282c30e0a0b143df8b0f0c6a1bac0a68e59012a0584329856b0c621a347f087b10f5a040c3dc8011004203841f1830702ae1eba0b1c049057205340a487bb02c60a0c0f180c30efa086c847874882c7147c03f814d029e058c0d2c5d120c5058e0a4814d040e0a8c15e827902c102f628f837e809302f415c814b029a05243dd82b705f6012205ec2b90292053410380bd04fa0d9205ec149029a081c0d282f10296004400c8021029e412c8478069000208d40b180e10fb6135414c8f3d058a06dc05e86410b7603f41f183bd03ce0fd43958af886cb09e411a873086030bb415042fb817e078a103c2c3040d0ae60038729005209f43ab42b18c8a07e475b42a38932122c0a6814903c61d3c852428b854e24ca0b0c1610f0508f613c816182c21c2c11e8790849f131c353423d847a39543168e5f049e102c3c6424f849e394c38b423d85e2058a0dbc1b704f2103c3c541b782c21c2c40487911fc21fd20b0c80b0e16040c0db82bd0466058413e800705150586385823d020606dc14182bd05460bc4307816105610a8e10b845f04260ae4151821d000e23dc39c42b991ee1f9c10b876885630a8c407428b8e621ca415e828a847b08f43078461056210dc23942b18ffa101c3fc423d847a040c0db82bd0e16001c13e813b04be1c4a0b0c14b029a0584826820c8547428c14bc9910cd908f608181b70506052c00c8021029e09cc11e87a68517053c0a4826d8622090a12fc45d047f0b441538b6f024d08f612f813b01f908d615e81b683db16fc82541d58c5e2cba0d2c14b029a0bac15c419b8dda065e22785f682ef19ac7864133888e133a003d08f0052052c0a6800702c20304105820f05da4132003c029033e412c00385bd211e030409982b1029605340a787db04c2093c174880f0efa1c8c01187ee8267052c13283cd0f45001e825850d211e00a40a5814d029203040bb800702c2082c3ed90ad02c5001e825908f0a1a05dc06080290932122c0a580110042053c0a481330a7614f457f84430bd6182c141816301c209842d5800715da1e4a0b1c1ed033504ce825908f0a1a05dc06080c30052170c0b181330eb1058e2e1904b0a1a423c245801102c62be4192843d072a10940cb819f8f4609cc3dd4197a08e164c825850d1e0a419c09981a482c7423c0ca814f02920cf40cf816305f61ddc11f8aff032e050c6918007046a1e4a0cfce191b96383c70a83511aa105de06080c300521264245814b002205340a785bb02ee067c0db85810b0e08f4141853b064a082c130833d02c2075417d8d6683ab1d5c1398754833f006401380290296053c0818143033e17440ea828304c2065e14b81ed032d07560a6814f05420b9c0f087a2833f1264014848b0a760b243b28019004e05340a780a703da0a84173819a82ef04fc0bb419b8f02065e13c879c82ef05dc014879304f21eea0bbc587100a103c3fc41618efa1d9410c87ba805300a416e828302c204f40f0416180520b743d14083829605246fc8dce805b151418081f903ee34ca014c19b02c20a2c17c8029032e412c3a440298932122c2e8853b0002052c008814f0b7e16f42868261033e029c0ea81770e621ccc26d8029010600b20eac5210f2505de0618176833f1d4c394826d0ea9066e0b0828b029e05240cd854105f1066e8258161032e0a2c2e8814f02921d3409e824306221be20cbc14b0292065c6108bd103362fca0cbc14b0292067c0cb8be082c305340a7816105760a84210807f0a3e3fba0b0c76502c2075415142fb901614943f142a3829a00640a784330541075617b81610546030c0a481d50c5234140eac14903aa074c6e7416382c607540e98dcc82c733e40e88d0282c3058c15a908f02c20bea0b1c2f9029a053c17b816305410a8e03f82a31ced0ae605a820a82c309ec09c816104ea1e02151c2b9056a0a8c1b2856b0f261c2c40586210bb90eae310861c86cb1264245853b0f260044010814901c2360c11a8d5c85f70ae437c82b50e6204e40a087130e862cbc228862d1cbe3bcc0b087328563052c00c8021029e03f477a81008533052c0a78de482c3052c00c8021029e0b740b0814b029e11c2127c14b029e0b9c07b85ab04d1040e09f8141056204fc0a0813b0206008400880e1047e0a6413c87bf0f621c6c4ba84370c5a397c127860f01721f042b582db1cc6430c3da424f85c2093c3da83790fba0b6c3e042e1886e107a14cc23f0f161e0c38b8797086e25d43168e5f21721e341888e62820708fc14c860f0562040c3c187170f2e1e64165c2cf08ba431a081cfe102050a66245849d047e) (q (ReplayFast.packedGroup 6 0xe963218235074a1a8a354c40f14451a8e443865d089e2b3a32ec24f08d90e963218235089a14a4353862f074a395442743a5889a14a4353862f09f609e472a8863071209cc436432984f2287a11ac13714ea1a8c11a832886db113432e8528865311344e589d5108632fc29442358d4629c41948235089a14a435286a70dda18bc62d897510ed08d611a8a8c86530db422684670b4612f42a285290d4a1a3c1d2832907f20ef4328465d8d4e18bc32e408585de023404280bf02f11a5623385ed1d86151434a46a393a6190c2aa8a750d461aa45458627148d1aa607b8daa8d47151c545423585b208d234ac09f0d291a7e6f085850031107607b85b3083906760ce8cca8d2f00d41934695889a3d02348c4b720651a3619984e507fd1a2e23285ec8d1316d413241c1838201ea343c04d00a23d322d7c5af00310fee79883fa80bf0cd402f447181e211c2342c4e90a1d0d86207888c834f06842e440458836106402241a186c20da401a90ba833306640d081a71b8106660cc8df48d07355c1fc4681837e0adc7ac8e8a8cff37842844647881e2a7a088c1110c8d19f60ac8c051cd919ee1ec8f3307fd06760ce8cc2898707a426181e28a6b413c29a4679831603e4342467786aa333a1f8c3bd07e1197643a865392ea2a22328c40f14f912962c084a5203e3be2327c5330eed19361de83f900b63d420b0c44302c1192e1888f6e8c8b11943048f048c0741dc2d386028c8718242934641806a37aa31fc1111e2d18f61e185348bff103c47045ef858a14142df85330bdd02262ff808900210c062e981bf060117f62e985fd03860a840df85528c63114484346298a32417a312c0f901e20042219c4470b4e10cc0cf4621883634420f5c29503d5187e11382688a6b14d429780188bff17fc008461da02a33721a0c5810681186e2dc82448b3b000c6c745098a0a142400c44338b3a16e421940b7816e10d2301c3bd02aa12a418c90d28c0303d4096802d0bff051477d44338a6610ca2fcc2a9215517de19a83628be7164c2f9820e81cf056473681e70bc63012064c10d037e039c06481a48bd7103c56845dd84e609e45024393858a0e4a27fc4ff0415176e08b86008b9b08b400845a18c1215f40cf90650296168430044d587821352299c5330a5a00622e5c58116a116a627985b68b3f170c31e85c88b330c5c19e459188a216422cbc46d1d260e0a2c8c44d11b5162e13989848b13175476b456f85a20b3c47545638382053a2afc27314bd15460948ac885a70b4c863454194662cbc44943818702177a292cf77165d148e18190b7060d09b615e8159044e09b227fc0cd09fd148616882a518b6086472b44ff80b2040227dc3ad09f3151c85344df9322133a26bc62d0dc6176c30e44d581aa3fe2267c639203912fe31686a50dc62c3c677846c893b127400c44af8b0e3dba117c22f09ad12a62d3859d0031128e0d68f80893b0f0c600441d877a11a41fe41238586048a0bcc467005a04d2054c2c70c1202a4052851302f10e46189841d072102b605880ad00210e8675b83a10c8912661b780188927117c7a8448b844e315a216c61305c1107e309875c88030ce475d848300160c8a1cbc4f104950e261138d2284470c4c05c856b16ce107428f82231ded0e062b585e10a3e2d9a17fc61308e50bd6034864c85ab18e409342b188c2183c2394293856a3c82144c4f10145039e08e906d01cd0a0672f86ed056109462958018803f343400f42358a8e173a112c1c500f507b605a820e83cb183c1c041b78ad212bc20d842b072a36ca0d5c1ab083d001e003849c8353001c20041a3800e0a220cfc007072d05e6003842c82e7001c0bc416d800e128a045c0070115023e003808e82c7001c17f4013800e004a0b0c00705a9056e003829282ab001c140414f800e0942052c0070149053600382348297001c1124149800e079208bc0070351040e00381728107001c47c402d800e05b2014c00702b5009600381548043001c2e64019800e045a008c025000f020c016814b029e001c130819f005218540b140078296001c0a48109005a16fc041801900420a0c856810302c2067c17382e904ca03f40a1814d0292081c081814b000e042401685bf032a1264249848b002200842878619086614f426c8f6f01cd058617a802c8107052c0038149021216f4016c00702960524016819d03463702016c083000f1354267802d0e92001c24c848b029600440a680190042053c0a484a9028612fc73681e703c6038414182c5036a06cc28680c10a7235ac0f685bd0c320584130873d064a0e24731810082c31d240a68007097e39b426a84a90292078c162816100220084070802d03da0f8c0db8d690f7e15bc3d844bf897e1d22254c7490296052439784a889ab1d24003814d0292081a268c45f1d45133e0818749029a001c73684bf82960524397402d8e92001c0e6802c897b168c5c944a9829a05247d38028894f12a476644a18afe3dba0ccc1991c151276140844102b6398a247c4430bdd00ce0dc80330369122612b8253054111c611680d086f301741bc4449877a4032219c2c7215110be0ee81d904a91086007800b0201107e0198cf4851304440aa828888130b942ea85d31d4e175c0df820b1cfa04c2200c2e5037e082c0c585d1058a10040aa81112075) (ReplayFast.packedGroup 6 0x2442c48e750986147c10f85e1013e09fc3184207858606fc0488097040e39d42618f570a72144c82944b58a5229d2201c597131d0ede7eb82d5827a100c01582d511e241c42ff42d580920edc16f8aeb0c2a41cc27e82d4876f0edc44c907106c10ede228804905be167430a907120e613f42ef8e5f0cb23bcc0df83b70969177e3168b2f0b4f103c516459d95ea18b45978b1b147a00dc4d943b78d4e41541db44038056100c40d80490b3a169c57a889a8b4f1b8c1c1883a8b3b012416f81bf1136114432c86a50a52221a201c217080622bc20180490b9e0adc73c86a7080612fe29488dc8807085c0248451080626d420ecaf508330acc25f440388a2012415b8e79206a1a9c2948ace876f1a94353862f165e2bd44c043918c16106420d8de10b0241c415d864f09fa169c14685c1094a139c20142d5947e09bc532402b87220b5401583a780922afa1c8c2d513ca0b540158391027223621c8c2d500462ac216ac41d075a0b544f540458666011216ac41d075a00ac0248acf083a0eb41c8802b159a04e41d688dd05aa0e9c1db42d585b2113c16a441d883a177c2ce802a8bdb1a4c294441d805601242ef81390839173e226844f11bd107647982d9083a173a2efc5df08a211b4352802b00922bd44ff45df88a211b43528e5f05ae049a2cec139116d165620988b28aaf104c46b45498b1e037c7de44fb80ca0312265c4130c8d112620988d487f70fec1fc442f911604a440e439180560e4483883ad07490ede09e888687230edc015839120e210bc839844f08da1a9472f8449081e22d468f89c48893113c23686a50dda316c1d2442f959e113423686a51cbe10bc4ff4433889a14a2217c8f302522b3a1dbc04900550e4609c802a86f310f41c842dd800610ba11cc2390b390a4e16e82928503094c7564235820e0de202ac2e500a905ce1728172845f18241db4039852200e20b6c2bd02d9037613c8273140500ae06e802b045e2ac4219822f046a0a044f28abd0046129c55f821b081e168c4a68279156e14347698a1e85030a0411788d8886708bc558822f050223644f28023157e1824109840f0506055c55b422f846a0a0406e822f08920eb456683ad0866221c263c3a51dce12b613c8a2688930eb446e4433874e18e4729422f81ba0eb4140823511ba27ac2248887045e268c27c85570cd508be223843304e6103c52b8ac3077a15fc1c9822f0bde1712224c279099609cc51389a314ae09f426343a5881e2b0a140c281046a09e450f8389054b09cc529428181ba08d41d68694846b03740f5ca71028b0eb453a40dd83d60e940a280dd116d05160a282cd01ba0a0411a844f08da1a943568e5f0c4613e413e8127089e11b413c86a70dca23c445f88af0d72229211ac145046a037416682a511e50a060a2823501ba1124228908908da028435286ad1cbe188c77984f904fa09e425682810b2a0a7451389a3098f172c4aa44ad828a037411a844908a211b43528e5f0d5a188c13c827d09f23bcc84480a11456268c4ac85cb14b5112647990a7083b151c46e423583d608d41d2c2cf054b1144377423581ba236406e88b703d6037411a82a481ef0b3407b42a5859a0a9447880f7115d0a961d288f1054a3bb476643a5843623c445282a9054a1a9c372906b0bbe09e428f856b0ec222fa152c46d049f113446e423583d6037411a8645049e113429486ad0c4613e413988aa846b07ac06e8234849f09cc462423584fa09e43048213051a229445f8581164d07ae4e9814581ba07ac23686a51cbe233c07cc12914e9036608682e90b6611942f685d3044e3f5406c80d307a2051427780f90c3d07ae2268451119503761d2823501ba07ac127827904e626e41c489c0849f093c55a8ab30bf2113c10d821908da25144cb86a70dca41ac67682790a3e15ac3b08a1a849f1134127846d0d4a1ab4376862318b613e44cf424f889a11b435286a70dda316c13e82791582253c510813702b2416444241eb81ba08d40f582731382107420789e283d703741d2823503d62ac422682a50552093a152c44d059a267415282191ddd093e1668eef0432266a0f5c0dd074a08d409b808508ce043c127844d04f2103c50d8aaf057a0ef42d18527097a161c1fc84ed0bfa3e040f58c6f0b8a15241f1424f810a11b435386e504fa09e455e906b0a3e287c6378991104103de10c84ac81bb08d41d281370d1e03dc06e86ab089a14a435386e5049e21441c1882e81bb03742248889111620cc10c85f88893132c4d140dd859a20f422684fb1dde086413980dd0892262207bc68f098e03dc4f789ed1092113c1bd40f7849e214c351908b04f20b9c07b85931a5e20fa127c44d049e14a2263c4c70d76222444585f9089e086c23688230d4e1b948358ced04f2147c2b5876110b11aee13c86bb197e11b42278a2b071209cc52d46bb94520e241398a58898f113427d85290d4e1b9413e8279098e227441688630d7341ac3b18cec8d5725dc4f6821710911a3e347869584f209cc52b8389144d1a3e22685290d4a1a9c34786950d561ad235bc273140d1ad6139829c8d5709cc4c88a628d4709cc420465d881e2b5a1d2c137074913e616686aa874b190c11a83a509f2278432e884689f31a8c44084f911091a8e351865d889a1972358c27307122102355c2191e19))) (q (q (ReplayFast.packedGroup 6 0xddc0a881d715ce0b440878b1b0c5a1bb42e882e704f228dc1608581044e2dac26e8389203e0bc456d8ef908aa3a1c69741d7a08a11320a8c9af112e2c6c3168e5f11da0b3c3ee8adb02a2407457341518c8a1132054c0a9026e23b2054c44d01522b9c1638447135e06b42c090b1044e12fc28f824313f6054421981bd09f20d640eb41ad84f228da054c2c706ee18240ab8feb15a606b4054840715b512fe11385810916408a226c27314c109a67cd8268886708644d7428d851a107614a83eb8456087a1efc5e31dc90f46174905a876f10dc1f04311862219f219cc33906560ea62768f53041d0e0e1b584e706c50c0600580ba85870434161830083cb168c0f243298b4a2e4c1cd84ef044e043c17485d307a10bc680d858d0a2e090c0ed8eb485c710fc2c690228293102c0a4802b15710a7e0e28010849f0b6c863416d857a043c17382271fb6407c12181c3188608e408183ea829305b409b802b065205b40a4840b053e1a9c372838315c20b1c0ab85ea829305b409b816d02920ca4015824f088e3c642d0840b053e1a9413c8e5f1376289409488ba853f164420e424f881602441618591083a1a943538e5f0dca093c4fb8e750a3e41ac14f424f8b2210743528e5f049d0876457821d11490a7e72988e8849f1544473416d865205b4127814900560bc4822840b0751093e0b6829f02920ca4015824f208a102c2c58b1b0c5e1a9c139843314a9093e1fa840b049e236c2c885ec82db0a7c015840b02d90a7e015832902920b8c205829e87630bbc27f873c853f0a7c1779045045e17721d4c27310d10b8e0a4802b08160b8a178c14905e23f5a171cac9089a14a4353862f0dca09f45708ced20d615043b18964853f224c1fa88e682930ec40a4859b0651093e40b8b1b115905262058149027a00ac54141498056052409c824e829311ac0a1814900560ca4205816d0c1a05b415d859119ee0a7a0a4c14905c60ec2117c2bd0ba618242c087770afa14b411742e386520b8c15e82f90c220ca20a4c3b700560f7c205824f026e05241d443df876e00ac205813d0272164414f43b7876e0ec21d3c1871da1093e20583a70c5e093c53943b786520adc2b643a790e62cbc505432980560e9c20583df065200ac2af83b7065200ac25f83b700562a3c2f544bf897e19b43178893163626b225fc27d097e27dc2638e551125131e31686ed215e164c02a8964897f13e44d643df865200ac1ef8418883b14a456443df87be0edc194802b081609f42e5896487bf0ca401583df0833102c2af43df876e11ac19482f10c3200ac20583de87d7158c09043df87be02445c085ea87bf09f41ef86f1215e164c1f585ea87bf1b943178227057a0f7c0ac82430ad633b472a889487bf259c4c88824876f0ca4015840b04f228ca1d4c8cd0752290a194c329076300ac1b643ad82fe17cc83f4329827a0ca21c1c38313590ca6194802b074f102c571432980560ca41b6c40b15050ca6205836d11250a7e473829f06510db609c844f11ce0a7c20e8ae08653297c7798e5f15c21064449429fa0e217aa0b6cae11126085c4d64149875a29ca0a2c0630189025e33584d71e1902160a4829f02d900ae0428145012e00ac0d2832902e716ac172810d057e05cc1138de11a4219e47ba801901e205347818fc30022090c0e28238828b025c0a2802b016a3b0c04282a4812f021404b8a70840f07543784145812e3f5a06ec6150c15025e09c8085074e04f404288d9010a220c57a862d081e2adc8388975157902160428097005602d47618139075a295c1398144810b037404b802b016a3b0c09b82070c860214139898707be11342cb8a62810b02d439e80f51d860bac0df80851e5e39b41398a57089a14a4353862f140e2cbc14e4207812e04dc09c80dd0c860db453a415d82ba06ea06dc62901b60dd206ec09700560bac05a8ec31dbe04dc10380dd076e0ec425ac273081e29721dbc3b70d6a085c1398a62876f09cc4c343b18ba2119c08783bd087e15fc21a843107ba42c426085150a79037617580b51dbe03d40778ec3037e3a9c0128f2f0a8a39b406e80b51d8606fc1758edf01de03d40128f2f1cda04dc1db4207812e04e40a2809702722a2c0158097040e04dc09c844f08da1a9c31783b1163621d21d8c139131d081e17580b51dbe03d4077813702723b0c0df8ea7004a3cbc2a28e6d040e0ec4062806914d5081e76182071515100e1398a6487bf296410b886681bb429c1d880c500d203721dbc27310da296c504844d0a2214a216ac0690189093e3538432840f113c313846d10ca144450041eb85ca3c8204bc1eb012e0edc0d2c27307bd025e0d28097049e12fa04bc1eb0d4e1b940d283b7005616ac1038447012e09e445f8581044e09fe02a9022840f16ac103838304f2230413e8055114d081e08688af0292081c2ff41eb834a0b5446740db838e083206ac0db01aa06a605780b3002106961db82d508a206940d4852907be09cc53a41a9834a11441db86a51cbe3bcc1ef41a588a20edc0d281a90a52131a0d4c565034b114416a84b503d60b5432290cd151503260bf80692085025e04b82c70ba20b9408680911cd20324099409785ca04340df81a9034a025c05780b30b9907ae22883b705aa00ac25a86a70dca07ac544845108060b9408682c3037e) (ReplayFast.packedGroup 6 0x224a117c89b0046221a06cc04505de03dc09e804901b2100c01582d708a2049c2098639074a26441174403804604a4619889a81b300ac201840f082603642578aaa88070374015436591ba151c47942ef808a03dc016802b01ba23c409e802b06ca206a145c3d907f50366562802315b1011601680451506239c0a4840309ee17aa022c02b005a03dc022828b01b20bbc2538023025218e431784a30832395444d44a3894e128c20b44a787ea221a251c1290c7226441b042ef868212c41fa82ef1135036601680f7008a0a2c2518ee7057e13642538ee7074a0afc011865d01b20692253c4a70432103c4d344a7882e129c1d244a39dce0afc6f08581091e14c429584a90946132a145c045096a206c14588f106cb237420788e10832264447986f118b50a2e166834106ca0a2a25acee70bfd011601588cf097a21d425a80f9008a18e225ecee70ca112d62588a8b0957008c53a44a38a12171220cc4650b4612bc1de864d07f23af4769440387ea224a1bdc8d5075e23721b2c8cf043222ba1acc85120e2212a07bc9bd005a0d640a480dd0b3622dc09e840b081e0d944f880f710990d9620784130292037409e89fd06ca133c4c8884e86cb214c4fa864b13bd0d660168fd7029213dc194c40f13e5037622180dc830b0ebc1bd402d827206140168a0c82cf04240b38cb8860306d4019907c85e7057c84842e38a8e29d2117c4af10f1061601681490272103c2058413150629ac2578a7c808b2644544402d808a00b44de4045829200b4022840b1465011601680450b4e03ae23485d3021e0ef4762836f0b4612f42a984ed07f10116022802d01d604dc205885c81d703ac207813710b503ae1de8137201a09cc42a4045829200b40228a2701d6102c51a4045822a00b4022818508ce17440878ec506de110c1ac8602808b00b402281858d5203ac040c40f145d01161de804501d6403404040eb859a0bca040c27314110116514864b0826283a016c149005a011409b808108162132040c1370d61011601680eb045e161c022816d044e043c07b85d10582406c15c84dd05c62dac121852b030a040c0c880810b8908be205840f13e103de205841313f2088c4ed40eb805a0e24022c273139100b607b802d045e00b416085810c1217a42ad80eb094500b60a4802d0652106425e810f0ba611a42d18403065212d2016c149026e00b41b28045095620f4766866d0dca0d841c08300895704dc44c4365805a043c2e98469097a168c201813706c1011610c883a805b00b402280b104460c062058413154102c620585ea808b0b341458219136500b623485d3021e168c25e84030602132c25e85a306ca02b439e80f5011e0cf418b802d06e23bec0e48395008a154a056c0b1015a023c2cc4417881e2b52201cec5095e19347b38f9c849b03b47c140f781ee09341a08148849b093420181371135100e166841713690936126813705df20ec2908886849b093429084be849b0b3420b89a281ef093407b865d0b0e05b420142a98b0e0f0406b86da849b03dc126813702920bbc154888718b61bc4372836108260e0443e42ef82920254207827d111e20ac2c3867c849b052407b82cd012a155412684c709560bba263c2cd05e6103c56184990c06035c06f86008957102c1ce42f38a8e0bba07bc1370956052407b84130816103c4188837095e20d207bc2cd043203dc44e86af05e615ac28f841321362d9c43f40f78a4203dc44444bf859a0bbc2a389a28957052425584bf136e103c4d58223132912fe16682ef0a8e269420789a10826088c4c944ab859a105e10c828a85df3afc0cb40f781ee105a117c2ef045d12662c38f4e88c7110c3054417859a13e410c866b0ce21abc17986ed0d4212ac2278c5b215e11b4207855d082615c434c86d0872305fc17285a50b5a41fc7fa8ff304c2052c05780b3019a142c019801086033e042418e8485e30c4c77b836f067a3f4c1bc42bb867a3b5418c8498851f0a3c33b8cd8851f0d441ab8cd0835b014c765812a831333641a78cd282b300fc19140e7801a0c02031c06700c60042054c0c71e3d0236054808d027a0aec0d68189061a039c1c88a6104ea118c4ae40e7858a056417c90cb1d5e0a3c2bd8e6d01ce14ca0c4c6150119039e0618e5b1fb9023615d8929035a02a42c08417164e19f41148091011a038c186901b0b1a039c59380250456018429981891fb90aee83982ba8437086c54342bb815206b42e582f1150d086e4fd821b12d106b615d81ac893f002c07041ad835a2a1a226c0af200910ce31f808e815310cc57380a9150e26bc09e8139112e23b48598af50c59111e31c862f21650aee51b8615057633dc1378a60886702a42818a8686b315fc1de843080370b7c00d42d18b5605fc83f80c1036502a6054844c82ef141c00c40a985a205dc054827f05e309f44b440a991da0b44573817701522aec22184bf03590b460548abb014a05de0bb8acb15ce27ec29089ae82ef05dc53080a91576110c1358775146d05de4d789fb02ee2b2c2908ae682ef05dc82288ec82ef26bc4fd8433059a05dc60989fa84ff02d40bf87db20fe07b40ebc1c71d0505862c08227020609fa052c2ed0c12179c0b080a5050a075c0a5849f0031075e30485731dd10586246854d0bb505462988160815311344d780a9112e)) (q (ReplayFast.packedGroup 6 0x56e53e8fe1141905460a88a7482af2b341d78aaa82a30ebc535414f832a059a0a6c2e51fe101161198044803f007c0bd41358c5a18bc09a8cc68297275c53680a114ed04d672f86ed0741049e429888b014221fa07cc0f913a504565568a9700462772050c2d701420ebc31840e992fe263c135898681bf3ffc08d40d986b2210a069cc5b159902ce22885ce8163034c05985d3046601141768c37029202c416182bd037e025405784a303d2130c07480108167034c0a48233008a06fc04a8e6d08d600dc1a086190162111411e80b30b3d02c6119804501a611ac01b80b0816702bc06c809302b602cc0a240b18162050a06ec6370701034e0a480df08d602c409380d901a613dc09a8c3f057e043408a80dd046601140a5814f053a0b941138f75029a035c12181c50022062c7f2839b1da23f3c30c85930206101430e8e9502be25c20a7c46b04e6042a0a5c0df024e13dc08a8233008a05cc14e840f04e629f209ac0df016213dc2ff4127827a037e058846b01be050a08bc5a500a9037e06e80df020304042058893081e100c568410188162b8206fc233008a045c06f840f15ae161c7b784131559037e05880dd01be0b6c080812708260d84257887c824f02c406f8451049d040622888991366111c09340df881e23842c38f6f089103760a4844301be08cc02282c10b02123c295816101ba040427b81a50ca1040606e80b11fad02be0e280af06e2021c03d40e98166107206fc483090a054206bc22703d6000c12140b1829208cc02280e9029208cc02280b1042a02d42c382eb08d6037c0b580d70e7a0ec45ce8101026a156c5fa814b05e6319c7ad8ec8826b0bac2c380b501be04d41548010826b3d6c5e982f3029617ec81c4101846601147b28287180a3b942b390d081af0bac2c380b501be05ac0808215027218640a780d7052a08a425a820b026a06042128011011e01ea06bc2eb0b0e02d406f816b042a055c06b8b55048e0914143820b0422196c0f84157816a05747ad815682bb0bac0878f75048a090c11c81c5002201840ae416b816a089c1268fed02af0664008414f829e0e8c14a828703d904061758587016a037c08785d105820c3480d815705720aa420e83eb05420714008806117a6040475940df887a0c6c06f854902d606741f283bf043d085620c817883e33c9c2e041ed97fa07b41778bde833b0c6c06f8f35202d05765e981010a9d045e30884a88203060c28381b8816302c40a440ef88363eaa058c101016208cc02280b50e7a0bac5fa855b029634942938421026e3be463380e907623d941438f8a816303bc1c480b081eb3dd40a640ef84660114074811702ba03bc2868a9a81df08cc02280b505d63b7c07a80ef02f2023c27d415d822e08cc0228101016a0bac0ae81790b92118c2bb84a7033a060c2db85c6833b06e40da80c300d2427a0bcc0b505d63b7c07a80ef02f20666047848682bb01940ae4117826e08cc02280e9020208cc02282eb016a045c0cc8edf033a053c10a8295050e07b20cec101022e17220ccc5c90332108477c81f0833302d417580f501de023c24381791e5e05ae14a8287203d045e1198045016a0bac08b8edf0161045e0b58199046601141758101016a05ac23581170842120477c8ce3097e125c69841178466011405a810108c60bac07a80ef011e121c0bc8117016a0bac2538a450339066602c83e682d715dc2c28233008a02d408082eb08d605ac76f84810b8e16dc27981991bbe18720b5c233008a161405a82eb045601647c384ef04ee1084764816b092e084213bc10108c608cc022822b00b23e1c2468fd301de023c17580b5090e05e45228233008a02d4062422b8466011405a82eb04ee08ac25e427784663e5c022422b8466011417580b501de03d4047848702f204042318233008a129c52280c4842b085416a8f87001640940f8cce3048d07b684e8bfc829f3c9c2e14117881e257a080c233008a11ac05a813901d204041138fed022e11a424d839b07a203b40bf854b04ee023c0a68efb029e03141cc8d2882cb09f44144117844e03a430c82c1088642c413f83de820304041198045016a07b439e84b101d204dc17584a703e214ec7bf8479053e30147b24101846601140f68b73016a1cf409b8165022e16f42df85070a160a6c00c822b1bc23004210810101963d6c1224117816a1cf414f81171726052c2bb85c4853f319c5b180311df105961198045016a07b439e80e9026e0bac7b2828702ca0a542df901f1f150596119804505d602d40f6873d1eca0a1c09b80e9097a2dcc39e82eb1bc22f9c07a80ef0a9a052c14f869f063a059216ac5051d8213a410a41ed8466011423581390c32110c25281ed05d642c429880b5083a0b0407482d507bd0a6e2de85070536006216ac0b51536143403486c505a91296119804505d611ac09c86190582110c8588531016a107409b84a51dbd0fae0b583df180a0faa14fc29f1e5d12fe30e8ce3196d0ec614a8227076112f62108f8b096b0a5427f44a9856a40b20f6c0b505d61acc0f6820b1cfe39f427680aa81d302d4175810f037e0af40748095179611d2253c1f11fa5128e0df82bd1811121e0e28efa88330ef475242ef890e120c2db40d9857e1362022c40b008a03640a482ef01ba17ac57084038826088c55042ef827a) (ReplayFast.packedGroup 6 0x2392103c00715b507c60038adc83db001c56f41eb800e234a0f4c0071031075600388bc838b001c47641a5800e2a1a0cfc00712f906760038a1c8337001c5184199800e28da0cbc007147106160038a3a8303001c4d84179800e26ba0b5c00712c5059e003890682bb001c451415b800e25aa0abc00710f50546003885e8297001c4b64149800e209a0a2c007129504d600389688267001c49e4127800e2b2a091c00713f5046e0038aba822b001c44b410b800e2b4a080c00714c103e600388ee81ef001c55340eb800e2b9a06fc00715d103760038aa881b3001c50940d5800e28dc43086130c1e28f426f8a3e81a7001c09f8a368167116c51340b19ade35f41a48d76809316cc02440ab8b6231aa052c43b05fd02862ea85d70031026609d813f053211ec0a080990142029422d80ab04fa291c16988748157298c1388a88814b29d41388a568143232413888ce8133143414c847b0142026445240a18a1a255204cc45b125625bc1698828805710ec01540458506179201fc00710f63f8454e402d95ea025a015c613033d00a622a8fe280370b8c4e940078162006c09c801b000e00b4506840b1466197c35b401b800e22fc014844f00360524003840b0056103c5198a2d0c96289c0c28a14805700a4227801b0292001c0168a3d02d625fc1578a27026a046a014c0070201006e0148861000f006c0228149005a001c2058413165e18bc05c86a70ad600ac21e822315420ef41f083dd007e05e4059846d06f6026409a8a968133001c556402b803601147f08b2f033a09e4227815b0272238409a8ac28037011400d840b165e18bc35384170132113c2368157165e026413c862d029200b41898ae11ede2a2416f81390056160c2ba80ab0cb223c204cc00715d5011600d8413081e102c02280290132028443e82ad029200a4016831307021b8c13c80a51ede00ac43a85830aea0b7c09c80ab0cb2206a052c029112502860148180813300a4446404580522262015c33320a1006e016801b04f205240228099089e00a401582ab081619442bf80a11ede054406f40a18292290c2098a6904ea0bd4497402b881600aa022c2790292028404c844f008a15fc2058b2f0c5e1a9c2368a831ede0542022c029005a11ac022810a814300a42058279005721cc015840f0826036443840998292102c207841304f2001c53f8a6d09422a12031c0951d15011632f8142805305240588029008a102c2098a3300c62852022c0290162169a014c279027a01142ec81490826024c328802905e229aa014c149012600b4057844502460354014814514d50116022808184de291a022c40b029200b43288a89012602bc1638099057204cc2bf8eeb005214ac08183c900322a0c31283371f4900b60528045005a09e44e9804502720284022802d0102034c13c887481b3128443740d385b22cbc13c862d05c6066a052c13900890286022813901f1020609b80458292020402280f7014a204c13c840f116222d42ca9071044622e2022c081008a22fc05280a105b20204003815d032e1bc40ea881a814b020402288bf010209e409e88ce814302040a48007081e238c05288f50142207420588eb0c96155a052c081000e103c471907101d502860408007008a230c09e80a481030524228808101ee028406c840b01a60374597813513d2104c32589d881bb020406e884e81a703dc207845113ce04d459780d310950366050808101ee114406c83f5165e04d420789e7139a41c44f640d981ba020419483cb01ee09e406c40dd810203dc13c813d13a5034e09e8279139d0286040800713fd020604080d308a20b5c86340818102103c0508007045e102c0118149000e2b240318413022902860118ac28103034c0228149000e102c06e8081024e28d4515864b0141049e1598007165e18b431a8e5f0dd6104c0948381153102060cc80810a4a04a206ec14901a6011400381670296218c093842f055a03720a5c40b008a0524003814b04f228d451580630143028450c414b827a05240038a8500c6052a0b3c045000e0204207816711210206003808082cf04f4003840f02cd04060038a3e81a704040d28023008a07140f480d3040e28a20f4c02307ea41c453a41c580460e920d2c101000e0674575800707ea41c4545419d800e19720ccc007081e2b1a080c101000e08ba0c0c007113504060808023008a12b409e84aa820304f407cc045000e03e408040638126018a080c007151503e613c8a3e81d7011400388c3014b09e446840498c4a0ff2003c0b1014a012435b80a5000e01241c890dc809302940248a0c800f02940168045117e01140a480a501d60fd4430840b1466001c2d340eb814a01240228a0c814b09e40cc840b02920604119804901d6029454480b90ad6056c21e8a83077a10c411b40eb8332102c0a48049020203e40ce80eb15050676119815a81f30664597862d1cbe012407c4101881601240808a830c862a220ccc2790302012443a41018202060613c814903020664003c5a308ca04342e983bd1d8a0fe41b783710c9a001c01484ed0c0e13620ccc0490ca10606024836c81f303e446740639dee0dc4807831309aa018c2fb802882033f5c024c5030292012409e810082f7013407e416b812a14dc1628e7482cf09e453f416188d20f420aec365116d)))) (q (q (ReplayFast.packedGroup 6 0xc9c053802280db01b406e8cf303a2342206ec1cf03a6377206cc3690312008e0118a6b01af050400340638c4a3ff2011c06300462ab2031c063000d008e0118aab012f025c0034023800e032446a8273149a09f449f82790166122c01189dc819304ec003409784f211f40594023804604fc04b826d13260a5c27c40b584f609d450040b18c663532053c0b1014e35e41a28d70814f0d341a98d6c812f055c04b814110dd025e04b887f04e629340ab813b10f220540118279108a09f442b848b103d025e0ab806384e60a6452640598646335c19040298ce613140108ed906de0c8a003c029000e09bc0804029816600a415a905701d604f409c8115038a407431c899102bd00a6003810104e60692003c0a7000e045402c81370389001e00380590389001e03181a5044e348c10380070246032404b81170051025e05a82271a46081c0d280eb08aa0eb4014c27d0269001e03181a50192001c2c985a5005203aa003c063034a0b340f782e702be02340908ed101e6001c10d8c2f0cce1abc277856b02c205d2003c2e71da205c409080f301da018c0d282cd02be035c0bc8097043206f432b81fd0a8a058400340d7804a0c42064cd5b02bd001e04680630c3203ac0f781a5024e001c2aa85211926043c0bc405980c604940a18a8f02160164203820680b3016407581730246008c0934059857e043411382e91faa16cc345819104c613bc06b851b00b2063c34f80f70485018e0468062814f02cc06481c5014e04f401b8115165e18b472f8128814f029c05940c9816604e4053c2790349018e09c813d038a045401b8223132218e4094405587523e3a01bc141006d00fe10581d7041d00e615b81c2806f00dc09c803f00aa00e42c985a50b56018c0cd81851b6a07ca031c13d04f605240a5849102d501560ea827b02b900fe09c8039007e16ac0648211081a07aa01fc03f007241042d580c903da103406e403f82fe2a5201ec43b011900e60a08039006e3fcc127403985ca00dc01c82f902820a14130817f049d00e606b803d05ee00e201ec2e51ee500e60a0808d01ae04f401b8039001e018c0538055007a05fc13d80d8807b0504046803705ca04f406b820b0182037c0dc81b30b7e138c35e803d2086092c1f18241007d037e29f80d9197237cc1268cb481b3056c0b38149042e051206bc2030321029e05387db028200dc12740a78072003c04780630282023409e80370182082405381b301ae0cf418b831d1d3a053c09a40d78366147c840814f02b60dfc0a440a782d21af40dc90810679018e0a0808d02721514172813d006e06fc0d180250b1239d40f184c308ea147c1dd81631bce027c0318f1b022a08dc06f4039827a00dc01c8295045a038400881a9015e0f343ed80a7004a1a02053c141011a14fc1268d4e80ab065c0cf8151042e067201cc0390282023409c854505ca04f401b826104c605fc10482030a860a842c485d30006102405384db0ad616fc02a80c309c207c2053c1d518a6061202ac56b02fa029c0c0883b0dd2067a01bc2e5006e0ad4113813d0c56050404680f501b20c1c1818055031603e410180d70ad636ec2df81f109c2030c01880271df23dd42c4858f026103e606c8307031604e407a85230606089c15a82e5089a1894813803d004e04ca06cc62b01b2097407c40d782fe062c113824308a6035a06cc0f5028204e43158227056a0b946eb80c7048a16ac2dc8f3b1f9e3724121805b0416146c2de810309920362122c227027203d47d085ab1e7503d615a862b044e186c15a8227048a0f4c172830703160e3c07a41f182b602e40a440d986ce036207cc0f9028204e40e28141027a184407584df022903e61818141011a04e407c81f10c22037a0f8c59305b617d437b85ab0c761f740f8425b85ca09a2128c37d0db23d7410f423f8a62094211bc3ab030908ce4aa8df11149084e28c8394831306241ab834b19a907a648a89550a8e25c200dc01b15150666182826682db096c13e82751481046e08d816d028229c20b6cab102da2afc08d813f1106066409d88d88333116411f416d82360a64152415f811a088a0a9c0250d21043e11382e7021e0af40b681c3188615dc08183a705f9034e069815f115d034e4d6817908ae066441d80d3131e0b3c0a980b308fa431c4d940d382f2185c0cc815301660ad433a81790332054c059847d136626b4069883a833304fc0bc415f827605e20a9c83b02a6269c597862d1cbe057c4d6908503e6261c14c89b482bf05547f089b282ab117c0524153907608cc0a989ad02aa26d416d845d218e10b44d94155877a117c21b860f0b4607941098237061e13b41488431201605520a9c153136a0a64137898682a7115c41d82db218e26cc8388279131d04ce16f82b5044e03d41214063811a04f403180f903d2147c01b83ab03a903de0af849c81b3054c0dc8cb9026500fe07b803f01b104a60918129024d03561af8035064902ce0cc80b3027622fa069c457218d02ce05980d301a902ce1388a0d01a6218472a862d1cbe02cc80e8a3e816709c450680d310c239543168e5f217228cc3028a0701663bca138c1410331001e0038db08437001c10d408d800e0232127c007198109360039012847b001c19d422b800e0eca111c00715c9087e00383b8842b001c20a4211800e) (q (ReplayFast.packedGroup 6 0x389c0488e32809702640118e1c801b049c02580fb001a02da089c11f022639ca0a7c149051204fa001c1b9000606ea0a5c68d202102d605a808d013238d205ace3d01263912003c0b5000d03e607c800681e703cc00340c7818e001a02cc059000d052686b8006819f033c00341458616001a025c04b000d036e06d800681c303840034005800a001a0a1c155000d0296052800682830ac4003413f8926001a09ec2e1000d04ee14c800682730c3c003413785f6001a09ac47b000d04ce864800682633d8c003412d91ee001a094c45f000d049e21b8006824b118400341238c1e001a090c46f000d047e21c8006823b001c2778439031a084c00c40a389da028a08bc00708be0b842de8038822b39340498e408223112c003410f98f62f3c2b0410b82164072086c51f00fe12dc146820f018a0a8c124410b8c721b94835410780163c52055c0c30575029e05580a6820b3d4c3448eb88203024c01e8ccc81f72c4c0468b16816b10e41af84730186109474d407180e202d207cc4391f8d03de1c5843281eb333c0488cd281e300f464f4015890603c400a8eb881e7184c82340f1890a0c641ba40ed85063e5a05ac0b5124209bc48c40eb81d6350c0498d3e81d7023404c8d3c81c7350c0118d3881c3432408283b6813b011c1cf80ab0139036e22f8ec481573c4c05540d5823a4092068c0d101aa07e40fa8d9881ab345c0fb8d1a81a3364c6cd81fb1a31033e36e82b0818f3f041db84eb0041016601a8058809710dc025406d803e024c03640bb83520892055c3430455029e1a1832e813b0d0c196402386aa008a04dc40d004502661a7802281270d2c0114091868e008a046c35700450126232804881170d4c1284087887e029a040c4bb01a901de23280aa80eb11f4046407380f2036a038c27d04f209cc48b405d8976056200bc017093d0106003860f08ca11cc00381e508ca168c20d862107f2016c7b380070c1e168c04c85c6807b0d4401140399ea20ef434140258822008a00ec6130119001621c839480070104264800300ba13d408380a3007200141ec80c500e20c9c00e81d905ba02440ee8025091208b413190990326050c2498ea2803b01c400e80030082041c01c84f50146031400283d90d7a00f409e82930392027201ec0050d7a132402080710072000c193810709ea028c06283d900ba1acc1de8ec300e600440458075007a050c36e843480e703c47c14071800600e427a80a3018a0174047838b00ed00760018041020e00e426484f50146031400283d900ba0064038801d01260254043808f07161af40e583c7086a0a4c07683b51d45007602084c9064e020435e8ce900e63cc412c801d193502062648041064e0efc00181d905ba07740f084890a02326a038c4f50072028c0628387061100f60768142803b01042648003047204740b780e103ba0442002c003099201047a98005032a00e40bf81ef0686041c27a80a300ba001c36e80ed027e03240628141007a007403b8327013a01c41e58eab193a073407f822107d2198434e821480ef0e1c0754071864e3e0c040403d8022023c07d8075064e3cfc64d4039808200f400381a9007a1324020823500ba001400181071ea608240bf8077040200e46d9851d09ea006475180c9040a413c11883c303de0ddc1a1819501461b74076813f0c7e3e340388ffd036e3aac11d816f039a32741108d150cc61a6c10f8d7c80e30fdc08f807101c901de27a8fb9007236cc01e8201040a000c0208107099213d404d81a900e205bc0ef853480e308a411c80d0807b00e46d980030082041c27a84c907b201c403b80bb070a031c1f6803d08ce048421a863d02dd00f601c8071007a010427a80a31936038c066c13f000d031e27a8fb88177132401c8db300e201dc27a8fb907b213d405f80ad81de311c1ca83fd06de16ba03bc3d909ea3ee42d5862080e30f6427a807101e23ee2038c041020e00e41ec80f30176094c7988db300063d4c02e8235002201dc24480710d7a08ec2e2409b87de0fcc395407180e2026c0ed82b71f8e10e40568142817701042648003018e004c03b84890472370c0b74039819a01040838005099200e4102820102fe08e40b781a90472000c08882b7010100e627a805d000601040838039019a3a8c1ed823507b2033c00880bb045a348a067c4f500ba3a8c03c83ed0b89033627a80a3193600140018041020e03cc096803905020334067803d07c208040bf80070542050411d8081816609e404040cd820e01740088dc900f20ef47bd40398006010408384f5014610dc22083d7007206a410282010192326c066814305420adc15a86bc807313d405183d7086e0f54220841b19360f64020810709ea1324096828101e63cc40a185690966006401c816e81e7081412b83d881db13d402e84d081d7001c751845f0c7d019603280610021037e0d4820e81bb003c00b806a8163213c117881a814f15e45bd403d803a005c05d4033851e0dac011402b811a11f43098393027e039420f803d058a3a640aa8f9f0afa00ac019814101ba029c27385bb0a0a13a409d8023048240dc06181e3032203fc058816c814f04fc05380dda1760e3434b8ea1027600340058fc90189029e05384f10b8d029e07280a7034e008a019c08d08fa184c28385c709e613c407280330342) (ReplayFast.packedGroup 6 0x3041c28fc50e560f04032808901763ce409a8554803300240278015006a030408f800d028239f42aa832500323c9c172803e80330024027804d00c2003c06080d704b63b4c038400f8012003c271801515f2047c0a08eb3010239fc055400f802a002457c80c9001a003c7e7811f1bb200d407a81410032007c107809b073a035c08a85bd04ca026c4e3827313a1007e0608008803300240608009019200340078fcf003d003e004801501022be400c84230db600840118125001a37642df809b001d008e00a8009006a03d4060820e8043138c00a800915f200640928425023e3acc5ee40198042002400a8af9025a030c00c84bb0b7a00340648081078205ec1df83cf085600d406080d701ea0994123807100ca01ec0e481768043002400a8af901860064077800d019202041e0817b079e030457d81b10086077c198810d003e026c4fb401f8012005401a80f501a1006600a800901022be436d85bf0259003600480150252003457c808101921a1c1de80830002036c0128039216a0dbc00c400d802a002401a800d003e016406180231b220c947e281b5090603bc133802080470054004801f00b212640048015001a00d4094868700d606d41de801f00b204b400080830e56008c089814f0c4a04cc2b580c30182035c06480cd0b72337c0888045014601547c880b1016602e4544826b14c5008e015901b0d79007e0068129019a005400480350046007c34380c900d600040128373036900960948687006a044c0a786251d55007e0048015006a033401183250152120c010400d819a00540048035003e0034011c3bd0195003600a8009006a013c035800d02fe032400f8eab030600867c78144803f00540048035009e01ac006817f0306020c0d5812900b2047c05780d70186004400083c50c7e1cac1b78f8f03ce01b40888021048e03a2006c015001204a400680590186007c1de8f5307f5007e0948035064a3f1424180ef1f1e0fea006c009002a00d402780cd001a02a40658145020a19ea006c009002a00d4027806b02520ef414583fb030e3e3a004c015001a031401d80cd00120c94332848301b23ae4812801380b6326a004c09b002a00340628f7d01e6007c0a0801300fa033406480d700122a145448873119a117416d90c5161d0026009800d01920054062801f028215bc066803b00123c5404a8f7d01e6239c069889315c600b45704009802a0034062801f0282004c06480d701b2002419c8095073a034c4fb8ac911ce07fc5414013802a00340628129077a045c00080d901f63e34004400d802a035c05f800d00ae009c0048ebd065604a4000802506363b1401180790026189424c800300e10096006832b0496032400a8483064a039c03b802480331394010400d802a036425d80c9005200341928305005d003605f80d9002a0324014800d003200c40178015097603fc0d6814d09d205fc2874031824e02fc06c8015019200a4006801909ca00bc02980ff1e7603f40d682e504ba0f0410683e1038e0082017ccab012632a2007c39d0229003606c84bb06460174007800d01263282014c01501b212ec05f80c9025200bc093813902920ef427280530142009c21a8079025600a4007831b1e9204bc12e8072805304a409383bd086a01e402986250052004c070402f802a036425d80bf019219a4192801901ce04a400a8669025a12ec1928d91019216f41ff8f4905a21a140a64025819a032406b814300490066271811f002a12ec00c8141072a0dbc2a74023872e04fa00cc4e30a26356400c8125024604d40968494803f049c08f8db8802b007c017801509ce00c412580228063007c23b8015805e005404c80c11a7a024469c402f803e005401e802f013234b464c4025804a23844468ad515ae0b2c53e402f812600f400f8015018211dc69b401f802a00cc00f803d011a030469d401f8066005406080e2802b027c00f80c5004600f4078803301320054653402380660264062802319560056273833f002a3db2011c0330132355c6a6401f803e008c6b78091003e008c01784771aed00be011801f026d008e00f8031005e012c0118649019a3a7a011c01f1b42007c01780231b5100be23b802f1b4202446d2402f806203240668ef91f9e04f42de8138803f00f4049802f0062007c23b8d9f0192033477c8fcf0a86049c1f8401f805e00c4046803d003e012c028806b032a030c683806f0caa3d9c718402f811a00f46b88093007a352c6ab8d6c803f027c00f802f006e00f404680931bfe37ec6ec8015019a35840188ef91b2900de0178dfd004602447028e011bb200540668d6300623be46cb402f997a00f465d401f803e3d4c04c401f803e023401e804f035600940808d7109d206bc23f80f50a1e03743338037005e12e40a983e31aca355467281cf020d040601880f502a1007e0808025003e05467a9804a826f35bc0118d7c820f263413e8902803f06ac02784e9035e03d42878ee101ba00bc01884b902a6007c1f189a6820300cc04c80c50dae00546558f6d194503d60278fb2802b04f42df8136801b37246a640098012041c75e40098012100400083bd0252049c07d8435002a0c8c0ac800b00190026334831f00120c84241866f01b102de06481988133040407a404b8132023402540998132024c01e8e1e8133))) (q (q (ReplayFast.packedGroup 5 0x25c2007c0010012003618a8317019d00160008009062e047c04a80051f8e018a004c11f1ca2000419e80c3001e00cc33f8001067a030c006800920020354009400f801a000419e80c300120334072800f002200540099000802b000419a8471011d004606b8070801f000419e80c31d110036000833d018600cc09885bf16cd001e0008007001a36b400680cd01920004033801a801b000403380cd0192002c0068d810002019c06680c90016003400880c3001e08f41ad8d7a8023030406680c90002019c005800d1a25001e1ae8006801f35d46c0808b19cd001e000800706be0304061806700d2033406480d7002e006400f837d0022005400583e9001a003a00fc00100ce0334064800b003700346bf40198002030c03380cd0192002c0068ce6802f00041af8067019a0324005800d1ae9005606080c900163f3c6bf8d13073e35ea008c94504fa29ba007cd751afe35ec6738d1306fa0272006cfcf027a3be2005cdad001e368c008800b0019004600880d91b4e36bc060823d1a390046008800f1b460d6c65640118022002c0078da3001b2be4656400b801a002c0498da680170054006800f1b463af4860800b027a199200ac00d002302346d7400d86ee003c6d1800d002a36bc65681471b4e134c00880c11a3900460238010802b003c6d18313010232b2008c39f014d003e6568001018633ac007835d011636ba007ccad018633ac0608d1d0daa369a001c00100d21434001400d825204b2004c3630131000e019800301b1000600480150002030c3208373003d00060008121001e171c00680010846049409080090186311c0088015006a3f142608429084e033406b800f0b92040c2bf85870a5e145c1648255060100360008121024a003c004800d1e96030400b80b5003215842d4801a8033003c2e34017801a002400081250242030c623800f0031004600a8009006a3f14066800d001e037403580b7009e004400b8019821e171a00bc01704c90046004800d1e96003c00a8035016a037c00840178a2613ac0638559099a005a000c009001a3d2c0078019016a030408f8141000206ac00dc20f0023026c1ce4001814a047c0a08009001a3d2c0078019016a000400a8035018203ac06180d70192007c28f84c1070a3f1403f8435078200440e0808900ca013c10781090465004629d851700f60194008804f041e006c13e8232803f00240068f4b03ce01b40694019801e00240068015006a030406180c9023e00640358083003e03bc07c900b0022050473e8e7f0aaa153c192811d09d603b483f8e7501fe3e0c66f85c4803f00540048019010600d403580010186) (ReplayFast.packedGroup 4 0x1c0a185f10002046c002827904e602cc0018009042e09f46298909125602140f440098006436a003c005059e001c85c90c3016601d40018c3321b5001e001827d12c90016002827d0025001606480d7119d0006006800901ae000454480bd0009000600080cd000d003600480d7019a21d2004c009019a032440d80050a3e047c0a0889b001a224c0a1810b1131003685c82790c7202cc372807520d62262004c0970006001428f827d06fe25ba003c075003a03940038ca4800300140008313010e08fc1c180070186178c1bc4005819a00040048313000a223400a8011001e001406680c90162003435a4015800a033420388928023033406b800510e90036057800100120c5418b800d0c4a030c05f814b01420042006c11f1f8e0e5431280ad0b6a3ff2002c00100120c5c08f80d70192001400b800d1f8e03bc4678a7508b6101c541801501ae03244678e5f15ea3bcc5458049148d005606b862d12ea0052006c009000a003403e81190c5a397c06b80c9119e4074545400d801a000200bc0d7000a0004004831314f900560a18a88802304a400080c3070e03dc0c5805e800b0a9c00080090626032413e8273001e004447084071caa18bc33680c900062284454889f0b563b8c002821c8027032400188a48023003c13e800304be)) (q (ReplayFast.packedGroup 1 0xc0b240018012001c002800101ae046c5458af50c5a2c6c4c7802b0ca5002606480410276048c07f800a800f001c139827d000625c409d892a800f) (ReplayFast.packedGroup 0 0x406680d710ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25558 : (runProg 6 (evenMask 217) (s25558,get4 s25558 0) p25558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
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
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h56 h64 h72 h76 h80 h88 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u11 := (R u44 (R u28 (R u12 Z575 12) 28) 44)
  have u10 := (R u44 (R u28 (R u12 Z581 12) 28) 44)
  have u16 := (R u44 (R u28 (R u12 Z584 12) 28) 44)
  have u4 := (R u44 (R u28 (R u12 Z585 12) 28) 44)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1186,Z5587,Z1186,Z1186⟩,⟨(R Z2240 u108 108),Z6426,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3259,(R Z7597 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z270 u8 8),(R Z5157 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1483 29),Z5738,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2505 49),Z6664,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3641⟩,⟨⟨(R Z562 u76 76),(R Z5319 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5976 u4 4),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6974 u88 88) u104 104),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z4138⟩,⟨⟨Z968,Z5442,Z968,Z968⟩,⟨Z1943,Z6150,Z1943,Z1943⟩,⟨(R u124 Z2985 124),(R (R Z7282 u10 10) u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5079,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5624,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z2317 109),(R Z6472 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,Z7738,Z3337,Z3337⟩⟩,⟨⟨Z320,Z5202,Z320,Z320⟩,⟨(R u93 Z1499 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R (R Z6755 u4 4) u10 10),Z2522,Z2522⟩,Z3739⟩,⟨⟨(R u80 Z710 80),Z5352,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1760,(R Z6016 u4 4),Z1760,Z1760⟩,⟨Z2742,(R Z7083 u88 88),Z2742,Z2742⟩,(R Z4224 u103 103)⟩,⟨⟨(R u28 Z998 28),(R Z5481 u103 103),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1987,(R Z6216 u10 10),Z1987,Z1987⟩,⟨(R u124 Z3030 124),(R (R Z7354 u11 11) u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5103,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1354 u92 92),Z5654,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2362 109),Z6548,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3491,(R Z7793 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5245,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1533 93),Z5816,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),(R Z6813 u4 4),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3813⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5380,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1817 u103 103),(R Z6054 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2785,(R Z7144 u64 64),Z2785,Z2785⟩,Z4292⟩,⟨⟨(R u93 Z1076 93),Z5523,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2116 109),(R Z6276 u11 11),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7500 u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩,Z4550⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5123 u56 56) u120 120),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1408 u92 92),(R (R Z5698 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2411 109),Z6596,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3548⟩,⟨⟨(R Z506 u76 76),(R (R Z5294 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1582 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2591 49),(R (R Z6901 u10 10) u11 11),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3868⟩,⟨⟨Z926,Z5401,Z926,Z926⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6104 u10 10),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2921 113),(R Z7217 u10 10),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4338 u103 103)⟩,⟨⟨Z1140,(R Z5551 u103 103),Z1140,Z1140⟩,⟨(R Z2185 u108 108),Z6380,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7537,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4702,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1193,Z5597,Z1193,Z1193⟩,⟨(R u44 Z2247 44),Z6434,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3291 124),(R (R Z7611 u64 64) u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z283,(R Z5170 u103 103),Z283,Z283⟩,⟨(R u93 Z1487 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),Z6676,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3649⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5323 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1723,(R (R Z5984 u4 4) u88 88),Z1723,Z1723⟩,⟨(R u124 Z2668 124),Z7004,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4152⟩,⟨⟨Z972,Z5453,Z972,Z972⟩,⟨Z1967,(R Z6168 u64 64),Z1967,Z1967⟩,⟨Z2989,(R (R Z7308 u11 11) u88 88),Z2989,Z2989⟩,(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5084 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),(R Z5630 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2321 109),(R Z6480 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3384,(R Z7743 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z324 u8 8),Z5207,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u29 Z1504 29),Z5782,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),(R (R Z6770 u4 4) u11 11),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3762⟩,⟨⟨(R Z748 u16 16),Z5358,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1765,(R Z6024 u4 4),Z1765,Z1765⟩,⟨(R Z2757 u56 56),Z7089,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4254⟩,⟨⟨(R u28 Z1007 28),Z5492,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z2003,(R (R Z6232 u10 10) u64 64),Z2003,Z2003⟩,⟨(R u124 Z3034 124),(R (R Z7371 u11 11) u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩,Z4514⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5107 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1358,(R Z5664 u103 103),Z1358,Z1358⟩,⟨Z2382,Z6556,Z2382,Z2382⟩,⟨Z3498,(R (R Z7811 u64 64) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5254 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1552,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1552,Z1552⟩,⟨(R u113 Z2558 113),(R (R Z6823 u4 4) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5384,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z6066,Z1821,Z1821⟩,⟨(R Z2810 u56 56),(R (R (R Z7176 u10 10) u11 11) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R (R Z4298 u56 56) u120 120)⟩,⟨⟨(R u93 Z1088 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2133,(R (R Z6292 u11 11) u64 64),Z2133,Z2133⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7506 u88 88),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,Z4564⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5132,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1412,Z5711,Z1412,Z1412⟩,⟨(R u109 Z2424 109),(R Z6608 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3613⟩,⟨⟨Z510,Z5301,Z510,Z510⟩,⟨(R u93 Z1592 93),Z5868,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2605 113),(R Z6918 u11 11),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3878⟩,⟨⟨Z931,(R (R Z5408 u56 56) u120 120),Z931,Z931⟩,⟨(R (R Z1869 u104 104) u108 108),Z6116,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2942,(R (R Z7235 u10 10) u88 88),Z2942,Z2942⟩,Z4366⟩,⟨⟨(R Z1145 u88 88),(R Z5560 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2189,Z6388,Z2189,Z2189⟩,⟨Z3206,(R Z7542 u104 104),Z3206,Z3206⟩,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4720 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1198 u88 88),Z5611,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6448 u64 64),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u124 Z3297 124),(R Z7655 u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u72 Z287 72),Z5177,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1491 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),Z6696,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3682⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5331,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1736,(R Z5996 u4 4),Z1736,Z1736⟩,⟨(R u49 Z2682 49),(R Z7039 u10 10),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4188⟩,⟨⟨Z986,Z5464,Z986,Z986⟩,⟨(R Z1972 u104 104),(R Z6184 u10 10),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2997,(R Z7314 u11 11),Z2997,Z2997⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5092,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1299 93),Z5638,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2325 109),(R Z6488 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,Z7755,Z3455,Z3455⟩⟩,⟨⟨(R u72 Z331 72),Z5224,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1509 29),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),(R (R Z6798 u4 4) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3767⟩,⟨⟨(R u80 Z757 80),Z5368,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1789,Z6032,Z1789,Z1789⟩,⟨Z2777,(R Z7094 u64 64),Z2777,Z2777⟩,Z4262⟩,⟨⟨Z1031,Z5501,Z1031,Z1031⟩,⟨Z2041,(R (R Z6246 u11 11) u88 88),Z2041,Z2041⟩,⟨Z3042,(R Z7489 u88 88),Z3042,Z3042⟩,Z4526⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5113,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1386 u11 11),Z5671,(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨(R u45 Z2386 45),(R Z6572 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3505⟩,⟨⟨Z455,Z5267,Z455,Z455⟩,⟨(R u29 Z1557 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2577 49),(R Z6842 u4 4),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3845⟩,⟨⟨Z883,(R Z5391 u103 103),Z883,Z883⟩,⟨(R u44 Z1829 44),Z6078,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2835 u120 120),(R Z7202 u10 10),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4316⟩,⟨⟨Z1108,Z5536,Z1108,Z1108⟩,⟨Z2171,(R Z6356 u88 88),Z2171,Z2171⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7522,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5141,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1418 28),(R (R Z5721 u56 56) u120 120),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u80 Z2477 80),(R Z6616 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3618⟩,⟨⟨Z554,(R (R Z5308 u56 56) u120 120),Z554,Z554⟩,⟨Z1606,(R Z5954 u4 4),Z1606,Z1606⟩,⟨(R u113 Z2615 113),Z6949,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3882⟩,⟨⟨Z936,(R (R Z5414 u56 56) u120 120),Z936,Z936⟩,⟨(R u109 Z1906 109),(R Z6124 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2970 u60 60),(R Z7251 u10 10),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4384⟩,⟨⟨Z1149,Z5566,Z1149,Z1149⟩,⟨Z2232,(R Z6402 u88 88),Z2232,Z2232⟩,⟨Z3211,Z7553,Z3211,Z3211⟩,(R (R (R Z4636 u56 56) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5068,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1203,Z5616,Z1203,Z1203⟩,⟨(R u109 Z2313 109),(R Z6460 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3314 u120 120),(R Z7679 u88 88),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z291,(R (R Z5188 u56 56) u120 120),Z291,Z291⟩,⟨(R u93 Z1495 93),(R Z5767 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),(R Z6738 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3691⟩,⟨⟨(R (R (R Z693 u10 10) u16 16) u46 46),Z5341,(R (R (R Z693 u10 10) u16 16) u46 46),(R (R (R Z693 u10 10) u16 16) u46 46)⟩,⟨Z1755,(R Z6008 u4 4),Z1755,Z1755⟩,⟨(R u113 Z2719 113),(R (R Z7056 u11 11) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4204⟩,⟨⟨(R u28 Z991 28),Z5474,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1976 u104 104),(R Z6200 u10 10),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z3023 u60 60),(R Z7328 u11 11),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5097,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1350,Z5645,Z1350,Z1350⟩,⟨(R u109 Z2357 109),Z6536,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,(R Z7774 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z343,Z5233,Z343,Z343⟩,⟨(R u93 Z1529 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),(R (R Z6806 u4 4) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3795⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5375,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1812 u103 103),Z6046,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2781 u120 120),(R Z7129 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4278⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5512,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z6262 u11 11) u104 104),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u124 Z3079 124),Z7495,(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5119 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1404,(R Z5685 u103 103),Z1404,Z1404⟩,⟨(R u45 Z2396 45),Z6584,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3542⟩,⟨⟨Z502,(R (R Z5281 u56 56) u120 120),Z502,Z502⟩,⟨(R u29 Z1568 29),Z5852,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2587 49),(R (R Z6857 u4 4) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3855⟩,⟨⟨Z920,(R Z5396 u103 103),Z920,Z920⟩,⟨Z1847,Z6086,Z1847,Z1847⟩,⟨(R Z2839 u103 103),(R (R Z7207 u10 10) u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4330⟩,⟨⟨Z1127,(R Z5543 u103 103),Z1127,Z1127⟩,⟨Z2181,Z6368,Z2181,Z2181⟩,⟨Z3158,(R Z7531 u104 104),Z3158,Z3158⟩,Z4588⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5149 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5732,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2492 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3633⟩,⟨⟨Z558,Z5314,Z558,Z558⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5962 u4 4) u10 10),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2628,Z6956,Z2628,Z2628⟩,Z4126⟩,⟨⟨Z959,(R (R Z5427 u56 56) u120 120),Z959,Z959⟩,⟨Z1931,Z6136,Z1931,Z1931⟩,⟨Z2978,(R Z7259 u10 10),Z2978,Z2978⟩,(R Z4392 u103 103)⟩,⟨⟨Z1158,Z5575,Z1158,Z1158⟩,⟨(R Z2236 u108 108),Z6414,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3237,(R (R Z7577 u64 64) u88 88),Z3237,Z3237⟩,(R (R Z4658 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4692,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1187,Z5588,Z1187,Z1187⟩,⟨Z2241,Z6428,Z2241,Z2241⟩,⟨Z3260,(R Z7604 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z5161 u56 56) u120 120),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1484 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3642⟩,⟨⟨(R Z563 u76 76),Z5320,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5978 u4 4),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6979 u88 88),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z4140⟩,⟨⟨Z969,Z5444,Z969,Z969⟩,⟨(R Z1946 u46 46),Z6154,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u124 Z2986 124),(R Z7284 u10 10),(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5080 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5625 u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u109 Z2318 109),(R Z6474 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,Z7739,Z3339,Z3339⟩⟩,⟨⟨(R Z321 u8 8),Z5203,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1500,Z5777,Z1500,Z1500⟩,⟨(R u49 Z2523 49),(R (R (R Z6756 u4 4) u10 10) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3756⟩,⟨⟨Z722,Z5353,Z722,Z722⟩,⟨Z1761,(R Z6018 u4 4),Z1761,Z1761⟩,⟨Z2743,Z7085,Z2743,Z2743⟩,(R (R Z4238 u56 56) u120 120)⟩,⟨⟨(R u28 Z1000 28),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1996,(R Z6220 u10 10),Z1996,Z1996⟩,⟨(R u124 Z3031 124),(R (R Z7361 u11 11) u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,Z5104,Z88,Z88⟩,⟨(R Z1355 u92 92),Z5657,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2363 109),Z6550,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3493,(R Z7795 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5246,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),(R (R Z6817 u4 4) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3816⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5381,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1818,(R Z6056 u88 88),Z1818,Z1818⟩,⟨(R Z2786 u120 120),(R Z7146 u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4294⟩,⟨⟨(R u93 Z1077 93),(R Z5524 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),(R Z6280 u11 11),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7502 u88 88),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,Z4552⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5126,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1409 u92 92),(R (R Z5703 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2412 109),(R Z6598 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3550⟩,⟨⟨(R Z507 u76 76),Z5297,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2602 113),(R Z6903 u10 10),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3873⟩,⟨⟨Z927,Z5403,Z927,Z927⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6106 u11 11),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2927 113),(R (R Z7219 u10 10) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4340 u103 103)⟩,⟨⟨(R Z1142 u88 88),Z5552,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2186 u108 108),Z6382,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3195,(R Z7538 u64 64),Z3195,Z3195⟩,(R (R Z4606 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4714 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1195 u88 88),Z5602,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6436,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3293,(R Z7622 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u72 Z284 72),(R Z5171 u103 103),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1488 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),Z6680,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3651⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5326,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1733,(R Z5990 u4 4),Z1733,Z1733⟩,⟨(R u124 Z2669 124),(R Z7008 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,(R (R Z4174 u56 56) u120 120)⟩,⟨⟨Z979,Z5454,Z979,Z979⟩,⟨Z1968,(R (R Z6170 u10 10) u11 11),Z1968,Z1968⟩,⟨Z2990,(R Z7310 u11 11),Z2990,Z2990⟩,Z4442⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5086,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),(R Z5631 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2322 109),(R Z6482 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,(R Z7745 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z325 u8 8),Z5210,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1506 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),(R (R (R Z6771 u4 4) u11 11) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3763⟩,⟨⟨(R Z750 u11 11),(R (R Z5359 u56 56) u120 120),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1786,(R (R Z6026 u4 4) u64 64),Z1786,Z1786⟩,⟨Z2768,Z7091,Z2768,Z2768⟩,Z4256⟩,⟨⟨Z1018,Z5493,Z1018,Z1018⟩,⟨Z2031,(R Z6240 u11 11),Z2031,Z2031⟩,⟨(R u124 Z3035 124),(R (R Z7373 u11 11) u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩,Z4516⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5108,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1359 u92 92),Z5666,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2383 45),Z6564,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3500,(R Z7813 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z441 65),(R Z5260 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1553,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1553,Z1553⟩,⟨Z2574,(R (R (R Z6828 u4 4) u64 64) u88 88),Z2574,Z2574⟩,Z3824⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5385,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1823 44),Z6068,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2828,(R (R Z7178 u10 10) u11 11),Z2828,Z2828⟩,(R (R Z4300 u56 56) u120 120)⟩,⟨⟨Z1091,Z5533,Z1091,Z1091⟩,⟨Z2136,Z6350,Z2136,Z2136⟩,⟨Z3105,(R Z7507 u88 88),Z3105,Z3105⟩,Z4566⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5134 u56 56) u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u28 Z1414 28),(R (R Z5713 u56 56) u120 120),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2435,(R Z6610 u104 104),Z2435,Z2435⟩,Z3614⟩,⟨⟨(R Z511 u76 76),Z5302,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1593 93),(R (R Z5871 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2612 113),(R (R Z6931 u11 11) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3879⟩,⟨⟨Z932,Z5410,Z932,Z932⟩,⟨(R (R Z1870 u104 104) u108 108),Z6118,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2946,(R (R (R Z7237 u10 10) u64 64) u88 88),Z2946,Z2946⟩,Z4370⟩,⟨⟨Z1146,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1146,Z1146⟩,⟨(R u44 Z2197 44),Z6392,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3207,(R Z7543 u104 104),Z3207,Z3207⟩,(R Z4626 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5059,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u88 88),Z5612,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6454 u88 88),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u124 Z3302 124),(R (R Z7659 u64 64) u88 88),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z5179 u56 56) u120 120),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1492 93),(R Z5762 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),(R Z6700 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3684⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5332 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1749,(R (R Z5998 u4 4) u104 104),Z1749,Z1749⟩,⟨(R u113 Z2708 113),(R (R Z7052 u10 10) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4190⟩,⟨⟨Z988,(R Z5465 u103 103),Z988,Z988⟩,⟨(R Z1973 u104 104),(R (R Z6186 u10 10) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2999,(R (R Z7320 u11 11) u88 88),Z2999,Z2999⟩,(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5094 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,(R (R Z5639 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u109 Z2326 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,(R Z7770 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u72 Z332 72),Z5225,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1510 29),(R Z5794 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2531 49),(R Z6800 u4 4),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3774⟩,⟨⟨Z768,(R (R Z5369 u56 56) u120 120),Z768,Z768⟩,⟨Z1799,(R Z6034 u10 10),Z1799,Z1799⟩,⟨Z2778,(R Z7106 u64 64),Z2778,Z2778⟩,Z4266⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5504 u56 56) u120 120),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z2052 u8 8),(R (R Z6248 u11 11) u88 88),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3044,Z7491,Z3044,Z3044⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5114,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1400,(R (R Z5676 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u45 Z2393 45),Z6578,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3506⟩,⟨⟨Z491,Z5272,Z491,Z491⟩,⟨(R u29 Z1565 29),(R (R Z5843 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),(R (R Z6848 u4 4) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3847⟩,⟨⟨Z905,(R Z5392 u103 103),Z905,Z905⟩,⟨Z1830,Z6080,Z1830,Z1830⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7203 u10 10) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4318⟩,⟨⟨Z1111,(R (R Z5538 u56 56) u120 120),Z1111,Z1111⟩,⟨Z2172,Z6362,Z2172,Z2172⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7523 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5142,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z5726 u103 103),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6620 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3619⟩,⟨⟨Z555,(R (R Z5309 u56 56) u120 120),Z555,Z555⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5956 u4 4),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),Z6950,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3883⟩,⟨⟨Z953,Z5417,Z953,Z953⟩,⟨(R u109 Z1917 109),Z6130,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2973 124),(R Z7252 u10 10),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4386⟩,⟨⟨Z1153,(R (R Z5568 u56 56) u120 120),Z1153,Z1153⟩,⟨Z2233,(R Z6404 u88 88),Z2233,Z2233⟩,⟨(R Z3232 u64 64),Z7555,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4648 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5069 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1206,(R Z5617 u103 103),Z1206,Z1206⟩,⟨(R u109 Z2314 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,(R (R Z7684 u64 64) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z293,(R (R Z5189 u56 56) u120 120),Z293,Z293⟩,⟨(R u93 Z1496 93),Z5768,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z6748 u4 4) u10 10) u11 11),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3694⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u46 46),Z5342,(R (R (R Z694 u10 10) u16 16) u46 46),(R (R (R Z694 u10 10) u16 16) u46 46)⟩,⟨Z1756,(R Z6010 u4 4),Z1756,Z1756⟩,⟨(R u113 Z2720 113),(R Z7064 u11 11),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4210⟩,⟨⟨Z993,(R (R Z5477 u56 56) u120 120),Z993,Z993⟩,⟨Z1978,(R (R Z6204 u10 10) u104 104),Z1978,Z1978⟩,⟨(R u124 Z3026 124),(R (R Z7339 u11 11) u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5098 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1351,Z5646,Z1351,Z1351⟩,⟨(R u109 Z2358 109),(R Z6538 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3465,(R (R Z7775 u64 64) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z352 u103 103),Z5241,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1530 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),(R Z6808 u4 4),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3799⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5376,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1813 u103 103),Z6048,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2782 u120 120),Z7131,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4280⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5515,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u45 Z2084 45),(R (R Z6264 u11 11) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3080 124),Z7496,(R u124 Z3080 124),(R u124 Z3080 124)⟩,(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5120,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1405,(R Z5686 u103 103),Z1405,Z1405⟩,⟨(R u45 Z2397 45),Z6586,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3545⟩,⟨⟨Z503,(R Z5286 u103 103),Z503,Z503⟩,⟨(R u29 Z1569 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2588 49),(R (R (R Z6862 u4 4) u64 64) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3857⟩,⟨⟨Z921,Z5397,Z921,Z921⟩,⟨Z1848,Z6088,Z1848,Z1848⟩,⟨Z2893,(R Z7209 u10 10),Z2893,Z2893⟩,Z4332⟩,⟨⟨Z1128,Z5545,Z1128,Z1128⟩,⟨Z2182,(R Z6370 u104 104),Z2182,Z2182⟩,⟨(R (R Z3179 u46 46) u64 64),Z7533,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,(R Z4590 u103 103)⟩⟩,⟨⟨⟨Z244,Z5152,Z244,Z244⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5733,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u49 Z2495 49),Z6654,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3635⟩,⟨⟨(R Z559 u76 76),Z5315,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5966 u4 4) u11 11),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6957,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z4128⟩,⟨⟨Z960,Z5433,Z960,Z960⟩,⟨Z1936,(R Z6138 u104 104),Z1936,Z1936⟩,⟨Z2979,(R (R Z7264 u10 10) u64 64),Z2979,Z2979⟩,Z4398⟩,⟨⟨Z1167,(R (R Z5577 u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z2237 u108 108),Z6416,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3242,Z7588,Z3242,Z3242⟩,(R (R Z4660 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4694 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1191,Z5592,Z1191,Z1191⟩,⟨(R u44 Z2244 44),Z6430,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3261,(R Z7606 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u72 Z276 72),Z5164,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1485 93),Z5742,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),(R Z6672 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3644⟩,⟨⟨Z564,Z5321,Z564,Z564⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5980 u4 4),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2662 124),(R (R Z6981 u64 64) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z4146⟩,⟨⟨Z970,Z5448,Z970,Z970⟩,⟨Z1956,Z6156,Z1956,Z1956⟩,⟨(R u124 Z2987 124),(R (R Z7291 u10 10) u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4429⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5082,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1267 29),(R Z5626 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2319 109),(R Z6476 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R Z7740 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z5204 u56 56) u120 120),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u29 Z1502 29),Z5778,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z6763 u4 4) u10 10) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3758⟩,⟨⟨Z724,Z5354,Z724,Z724⟩,⟨Z1762,(R Z6020 u4 4),Z1762,Z1762⟩,⟨Z2754,Z7086,Z2754,Z2754⟩,(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z1002,(R Z5486 u103 103),Z1002,Z1002⟩,⟨Z1998,(R Z6224 u10 10),Z1998,Z1998⟩,⟨(R u124 Z3032 124),(R (R Z7362 u11 11) u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R (R Z4500 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5105,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1356 u92 92),Z5658,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2364 109),Z6552,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3495,(R Z7804 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z5250 u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1535 93),(R Z5821 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),(R (R Z6819 u4 4) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3818⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5382 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,Z6062,Z1819,Z1819⟩,⟨Z2787,(R Z7169 u64 64),Z2787,Z2787⟩,Z4296⟩,⟨⟨(R u93 Z1082 93),Z5525,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),(R Z6284 u11 11),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7503 u88 88),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,Z4556⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5127,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1410 u92 92),(R (R Z5704 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2420 109),(R Z6600 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3575⟩,⟨⟨(R Z508 u76 76),Z5298,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1590 93),(R (R Z5864 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),(R Z6907 u10 10),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3874⟩,⟨⟨Z929,(R (R Z5404 u56 56) u120 120),Z929,Z929⟩,⟨(R Z1867 u104 104),(R Z6108 u11 11),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2933 113),(R (R Z7228 u10 10) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5555 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2187,Z6384,Z2187,Z2187⟩,⟨Z3199,(R Z7540 u104 104),Z3199,Z3199⟩,(R (R Z4608 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4716 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1196 u88 88),(R (R Z5604 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6440,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3294,(R Z7629 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z5174 u56 56) u120 120),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1489 93),Z5752,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R Z6688 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3675⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5328,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1734,(R Z5992 u4 4),Z1734,Z1734⟩,⟨(R u124 Z2674 124),(R Z7011 u104 104),(R u124 Z2674 124),(R u124 Z2674 124)⟩,(R (R Z4176 u56 56) u120 120)⟩,⟨⟨Z980,Z5457,Z980,Z980⟩,⟨Z1969,(R (R Z6172 u10 10) u11 11),Z1969,Z1969⟩,⟨Z2991,(R Z7311 u11 11),Z2991,Z2991⟩,Z4446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5087,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2323 109),(R Z6484 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,(R Z7746 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u72 Z328 72),Z5216,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1507 29),(R (R Z5785 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z6778 u4 4) u11 11) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3764⟩,⟨⟨(R u80 Z755 80),Z5364,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1787,(R (R Z6028 u4 4) u64 64),Z1787,Z1787⟩,⟨Z2769,Z7092,Z2769,Z2769⟩,Z4258⟩,⟨⟨Z1019,(R (R Z5495 u56 56) u120 120),Z1019,Z1019⟩,⟨Z2032,(R Z6242 u11 11),Z2032,Z2032⟩,⟨Z3038,(R (R (R Z7376 u11 11) u64 64) u104 104),Z3038,Z3038⟩,Z4518⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5109,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,(R (R Z5668 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u45 Z2384 45),(R Z6568 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3501,(R (R Z7814 u64 64) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z446 65),Z5262,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1555 29),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R Z6839 u4 4),Z2575,Z2575⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5386 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,(R Z6070 u104 104),Z1824,Z1824⟩,⟨Z2831,(R (R (R Z7180 u10 10) u11 11) u104 104),Z2831,Z2831⟩,Z4306⟩,⟨⟨Z1095,(R Z5534 u103 103),Z1095,Z1095⟩,⟨(R u44 Z2150 44),Z6352,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7509 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4568⟩⟩,⟨⟨⟨Z194,Z5137,Z194,Z194⟩,⟨(R u28 Z1415 28),Z5716,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6612 u104 104),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3615⟩,⟨⟨Z550,(R (R Z5303 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1594 93),Z5935,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2613 113),Z6946,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3880⟩,⟨⟨Z933,Z5411,Z933,Z933⟩,⟨(R u45 Z1873 45),Z6120,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2953,(R Z7248 u10 10),Z2953,Z2953⟩,Z4374⟩,⟨⟨(R Z1147 u88 88),(R Z5564 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2229,Z6396,Z2229,Z2229⟩,⟨Z3208,(R Z7544 u104 104),Z3208,Z3208⟩,(R Z4628 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5063,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1200,(R (R Z5613 u56 56) u120 120),Z1200,Z1200⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6456 u88 88),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3303 124),(R (R Z7662 u88 88) u104 104),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u72 Z289 72),Z5181,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1493 93),(R Z5763 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z6704,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3689⟩,⟨⟨Z671,(R (R Z5336 u56 56) u120 120),Z671,Z671⟩,⟨Z1750,(R (R Z6000 u4 4) u104 104),Z1750,Z1750⟩,⟨(R u113 Z2713 113),(R Z7054 u11 11),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4196⟩,⟨⟨Z989,Z5472,Z989,Z989⟩,⟨(R Z1974 u104 104),(R (R Z6188 u10 10) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3015,(R Z7322 u11 11),Z3015,Z3015⟩,(R (R Z4456 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5095,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z1322 28),Z5642,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2328 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,(R Z7772 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u72 Z334 72),Z5228,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1527 93),(R Z5795 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),(R Z6801 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3793⟩,⟨⟨Z776,Z5373,Z776,Z776⟩,⟨Z1800,(R Z6036 u10 10),Z1800,Z1800⟩,⟨Z2779,(R (R Z7117 u64 64) u88 88),Z2779,Z2779⟩,Z4274⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5505 u56 56) u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6256 u11 11),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3045,Z7492,Z3045,Z3045⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5115,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,(R Z5681 u103 103),Z1401,Z1401⟩,⟨(R u45 Z2394 45),Z6580,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3531⟩,⟨⟨Z492,(R (R Z5273 u56 56) u120 120),Z492,Z492⟩,⟨(R u29 Z1566 29),(R (R Z5848 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2579 49),(R Z6850 u4 4),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3850⟩,⟨⟨Z906,(R (R (R Z5393 u56 56) u103 103) u120 120),Z906,Z906⟩,⟨(R u44 Z1832 44),Z6082,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7205 u10 10),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z4322⟩,⟨⟨Z1114,Z5540,Z1114,Z1114⟩,⟨Z2179,Z6364,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7525,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5144 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u49 Z2490 49),(R Z6624 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3620⟩,⟨⟨Z556,Z5312,Z556,Z556⟩,⟨(R u80 Z1642 80),(R Z5958 u4 4),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2617 113),(R Z6951 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3884⟩,⟨⟨Z957,Z5421,Z957,Z957⟩,⟨(R Z1920 u103 103),Z6132,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2975 124),(R (R Z7256 u10 10) u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4388⟩,⟨⟨Z1154,Z5571,Z1154,Z1154⟩,⟨Z2234,Z6410,Z2234,Z2234⟩,⟨(R Z3234 u64 64),(R Z7556 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5072,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1212,Z5620,Z1212,Z1212⟩,⟨(R u109 Z2315 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3328,(R Z7733 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z298,Z5192,Z298,Z298⟩,⟨(R u93 Z1497 93),Z5769,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z6752 u4 4) u10 10) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3729⟩,⟨⟨(R u80 Z708 80),Z5345,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1757,(R Z6012 u4 4),Z1757,Z1757⟩,⟨Z2731,(R (R Z7067 u11 11) u64 64),Z2731,Z2731⟩,Z4212⟩,⟨⟨(R u28 Z994 28),Z5479,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1983,(R Z6210 u10 10),Z1983,Z1983⟩,⟨(R u124 Z3028 124),(R (R Z7341 u11 11) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5100,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1352,(R (R Z5648 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u109 Z2360 109),(R Z6540 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,Z7783,Z3488,Z3488⟩⟩,⟨⟨(R u72 Z380 72),Z5242,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1531 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R (R Z6810 u4 4) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3800⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5377,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1814 u103 103),Z6050,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2783 u120 120),(R Z7137 u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4284 u103 103)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2110 109),(R Z6270 u11 11),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3083 124),Z7497,(R u124 Z3083 124),(R u124 Z3083 124)⟩,(R (R Z4540 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5121,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1406,(R (R Z5689 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2398 45),Z6588,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3546⟩,⟨⟨Z504,(R (R (R Z5288 u56 56) u103 103) u120 120),Z504,Z504⟩,⟨(R u93 Z1580 93),Z5855,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2589 49),(R (R Z6873 u4 4) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3861⟩,⟨⟨Z923,Z5398,Z923,Z923⟩,⟨Z1854,Z6092,Z1854,Z1854⟩,⟨(R u49 Z2895 49),(R Z7210 u10 10),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4334⟩,⟨⟨Z1138,(R (R Z5547 u56 56) u120 120),Z1138,Z1138⟩,⟨(R Z2183 u108 108),(R Z6372 u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3180 u64 64),Z7534,(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R Z4592 u103 103)⟩⟩,⟨⟨⟨Z247,(R (R Z5153 u56 56) u120 120),Z247,Z247⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z5734 u56 56) u120 120),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u49 Z2496 49),Z6656,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3637⟩,⟨⟨(R Z560 u76 76),Z5317,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5968 u4 4) u11 11),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2651 u56 56),(R Z6958 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4134⟩,⟨⟨Z962,Z5438,Z962,Z962⟩,⟨Z1937,Z6146,Z1937,Z1937⟩,⟨(R u124 Z2983 124),(R (R Z7266 u10 10) u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R (R Z4406 u56 56) u120 120)⟩,⟨⟨Z1170,(R (R Z5582 u56 56) u120 120),Z1170,Z1170⟩,⟨(R Z2238 u108 108),(R Z6418 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3246,(R Z7589 u104 104),Z3246,Z3246⟩,(R (R Z4678 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4696 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1192,(R (R Z5594 u56 56) u120 120),Z1192,Z1192⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6432,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3263,(R Z7608 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1486 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),Z6674,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3645⟩,⟨⟨Z618,Z5322,Z618,Z618⟩,⟨Z1712,(R (R Z5982 u4 4) u88 88),Z1712,Z1712⟩,⟨(R u124 Z2663 124),Z6995,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z4148⟩,⟨⟨Z971,(R (R Z5450 u56 56) u120 120),Z971,Z971⟩,⟨Z1957,Z6164,Z1957,Z1957⟩,⟨(R u124 Z2988 124),(R Z7307 u11 11),(R u124 Z2988 124),(R u124 Z2988 124)⟩,Z4432⟩⟩,⟨⟨⟨Z35,Z5083,Z35,Z35⟩,⟨(R u93 Z1281 93),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2320 109),(R Z6478 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,(R Z7742 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z323 u8 8),Z5206,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1503 29),Z5781,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),(R (R Z6769 u4 4) u11 11),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3759⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R Z5355 u103 103),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1763,(R Z6022 u4 4),Z1763,Z1763⟩,⟨(R Z2756 u56 56),(R Z7087 u104 104),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z4252⟩,⟨⟨(R u28 Z1004 28),(R (R Z5490 u56 56) u120 120),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2001,(R Z6228 u10 10),Z2001,Z2001⟩,⟨(R u124 Z3033 124),(R (R Z7369 u11 11) u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4510⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5106,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1357 u92 92),(R (R Z5659 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2365 109),Z6554,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3496,(R Z7809 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z434 65),Z5253,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1536 93),(R Z5822 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2557 113),(R (R Z6820 u4 4) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3821⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5383,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1820 44),Z6064,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2807,(R (R Z7175 u10 10) u11 11),Z2807,Z2807⟩,(R (R Z4297 u56 56) u120 120)⟩,⟨⟨(R u93 Z1083 93),Z5526,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),(R Z6288 u11 11),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z7504 u88 88) u104 104),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5130 u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1411 u92 92),(R Z5709 u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2421 109),(R Z6606 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3591⟩,⟨⟨(R Z509 u76 76),(R (R Z5299 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1591 93),(R (R Z5865 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2604 113),(R (R Z6916 u10 10) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3875⟩,⟨⟨Z930,Z5406,Z930,Z930⟩,⟨(R Z1868 u108 108),Z6114,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z7233 u10 10) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R Z1144 u88 88),(R Z5559 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2188 u108 108),Z6386,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3205,(R Z7541 u104 104),Z3205,Z3205⟩,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4718 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1197 u88 88),(R Z5609 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6444,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u124 Z3296 124),(R Z7647 u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u72 Z286 72),Z5176,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1490 93),(R Z5753 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),Z6692,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3680⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5330,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,(R Z5994 u4 4),Z1735,Z1735⟩,⟨(R Z2677 u120 120),(R (R Z7015 u64 64) u104 104),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z4182⟩,⟨⟨Z985,(R (R Z5460 u56 56) u120 120),Z985,Z985⟩,⟨(R Z1971 u104 104),(R Z6180 u10 10),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2992,(R (R Z7312 u11 11) u104 104),Z2992,Z2992⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5088,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1293 93),Z5637,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2324 109),(R Z6486 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,(R (R Z7747 u64 64) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5218 u56 56) u120 120),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1508 29),(R Z5789 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),(R (R Z6794 u4 4) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3765⟩,⟨⟨(R u80 Z756 80),Z5367,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1788,Z6030,Z1788,Z1788⟩,⟨Z2770,Z7093,Z2770,Z2770⟩,Z4260⟩,⟨⟨Z1025,(R (R Z5499 u56 56) u120 120),Z1025,Z1025⟩,⟨Z2035,(R Z6244 u11 11),Z2035,Z2035⟩,⟨Z3041,(R (R Z7387 u11 11) u64 64),Z3041,Z3041⟩,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5111 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1369 28),Z5670,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2385 45),(R Z6570 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3503,(R (R Z7816 u64 64) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5264 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1556 29),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),(R (R Z6840 u4 4) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5389,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1826 44),(R Z6072 u104 104),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7183 u10 10) u11 11),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z4314⟩,⟨⟨Z1107,Z5535,Z1107,Z1107⟩,⟨Z2170,(R Z6354 u88 88),Z2170,Z2170⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7511 u64 64) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4572⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5138,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5717 u103 103),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u80 Z2471 80),(R Z6614 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3617⟩,⟨⟨Z551,Z5305,Z551,Z551⟩,⟨(R u93 Z1595 93),Z5938,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2614 113),(R Z6947 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3881⟩,⟨⟨Z934,(R (R Z5413 u56 56) u120 120),Z934,Z934⟩,⟨(R u109 Z1905 109),(R Z6122 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2965,(R (R Z7249 u10 10) u104 104),Z2965,Z2965⟩,Z4382⟩,⟨⟨Z1148,(R Z5565 u103 103),Z1148,Z1148⟩,⟨Z2230,(R Z6400 u64 64),Z2230,Z2230⟩,⟨Z3209,(R (R Z7545 u64 64) u104 104),Z3209,Z3209⟩,(R (R (R Z4634 u56 56) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5067,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1202,Z5615,Z1202,Z1202⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6458 u88 88),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u124 Z3309 124),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z290,(R (R Z5183 u56 56) u120 120),Z290,Z290⟩,⟨(R u93 Z1494 93),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),(R Z6712 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3690⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z5340,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨Z1751,(R Z6006 u4 4),Z1751,Z1751⟩,⟨(R u113 Z2714 113),(R Z7055 u11 11),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4202⟩,⟨⟨Z990,(R Z5473 u103 103),Z990,Z990⟩,⟨Z1975,(R Z6196 u10 10),Z1975,Z1975⟩,⟨Z3018,(R (R Z7324 u11 11) u104 104),Z3018,Z3018⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5096,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,(R (R Z5643 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u109 Z2356 109),Z6534,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R Z7773 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z340,(R (R Z5231 u56 56) u120 120),Z340,Z340⟩,⟨(R u93 Z1528 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R (R Z6805 u4 4) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3794⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5374 u103 103),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1811,(R Z6040 u11 11),Z1811,Z1811⟩,⟨Z2780,Z7128,Z2780,Z2780⟩,Z4276⟩,⟨⟨(R Z1039 u92 92),Z5508,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6260 u11 11),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3051,(R Z7493 u104 104),Z3051,Z3051⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5117,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1403,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1403,Z1403⟩,⟨(R u45 Z2395 45),Z6582,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3536⟩,⟨⟨Z495,Z5276,Z495,Z495⟩,⟨(R u29 Z1567 29),(R (R Z5849 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),(R (R Z6855 u4 4) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3854⟩,⟨⟨Z907,(R Z5395 u103 103),Z907,Z907⟩,⟨(R u44 Z1835 44),Z6084,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7206 u10 10),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z4326⟩,⟨⟨Z1117,Z5541,Z1117,Z1117⟩,⟨Z2180,Z6366,Z2180,Z2180⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7529,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4586⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5147,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1424 28),(R Z5731 u103 103),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u49 Z2491 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3632⟩,⟨⟨Z557,Z5313,Z557,Z557⟩,⟨(R u80 Z1648 80),(R Z5960 u4 4),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2626,Z6953,Z2626,Z2626⟩,Z3885⟩,⟨⟨Z958,(R Z5423 u103 103),Z958,Z958⟩,⟨Z1924,Z6134,Z1924,Z1924⟩,⟨(R u124 Z2976 124),(R (R Z7257 u10 10) u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R Z4390 u103 103)⟩,⟨⟨Z1155,(R (R Z5573 u56 56) u120 120),Z1155,Z1155⟩,⟨Z2235,Z6412,Z2235,Z2235⟩,⟨(R Z3235 u64 64),(R Z7572 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5078,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1222 u8 8),(R (R Z5621 u56 56) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z2316 109),(R Z6470 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3335,Z7735,Z3335,Z3335⟩⟩,⟨⟨Z300,Z5196,Z300,Z300⟩,⟨(R u93 Z1498 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),(R (R Z6754 u4 4) u10 10),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3735⟩,⟨⟨(R u80 Z709 80),(R (R Z5348 u56 56) u120 120),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1759,(R Z6014 u4 4),Z1759,Z1759⟩,⟨Z2734,Z7082,Z2734,Z2734⟩,Z4216⟩,⟨⟨Z996,Z5480,Z996,Z996⟩,⟨Z1984,(R Z6212 u10 10),Z1984,Z1984⟩,⟨(R u124 Z3029 124),(R Z7353 u11 11),(R u124 Z3029 124),(R u124 Z3029 124)⟩,Z4476⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5102,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1353,(R (R Z5649 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2361 109),Z6546,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3489,(R Z7790 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5243 u56 56) u120 120),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1532 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),(R Z6812 u4 4),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3811⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5378 u56 56) u120 120),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1815,Z6052,Z1815,Z1815⟩,⟨(R Z2784 u120 120),Z7139,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4288⟩,⟨⟨(R u93 Z1070 93),Z5522,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2115 109),(R Z6272 u11 11),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3089 124),Z7498,(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4546⟩⟩,⟨⟨⟨Z139,Z5122,Z139,Z139⟩,⟨(R Z1407 u92 92),(R (R Z5694 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2409 109),Z6592,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3547⟩,⟨⟨Z505,(R Z5291 u103 103),Z505,Z505⟩,⟨(R u93 Z1581 93),Z5856,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2590 49),Z6887,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3866⟩,⟨⟨Z924,(R (R Z5399 u56 56) u120 120),Z924,Z924⟩,⟨Z1860,(R Z6100 u64 64),Z1860,Z1860⟩,⟨(R u49 Z2908 49),(R Z7213 u10 10),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z4336⟩,⟨⟨Z1139,Z5550,Z1139,Z1139⟩,⟨(R Z2184 u108 108),Z6378,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7535,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,Z4596⟩⟩,⟨⟨⟨Z267,Z5156,Z267,Z267⟩,⟨(R u29 Z1468 29),Z5737,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2499 49),Z6660,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3639⟩,⟨⟨(R Z561 u76 76),Z5318,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5974 u4 4),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2652 u60 60),(R Z6973 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4136⟩,⟨⟨Z967,(R (R Z5439 u56 56) u120 120),Z967,Z967⟩,⟨Z1940,Z6148,Z1940,Z1940⟩,⟨(R u124 Z2984 124),(R (R (R Z7271 u10 10) u64 64) u104 104),(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R (R Z4408 u56 56) u120 120)⟩,⟨⟨Z1172,(R (R Z5583 u56 56) u120 120),Z1172,Z1172⟩,⟨(R Z2239 u108 108),(R Z6420 u104 104),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3258,Z7591,Z3258,Z3258⟩,(R (R Z4680 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25558 ok25558)
